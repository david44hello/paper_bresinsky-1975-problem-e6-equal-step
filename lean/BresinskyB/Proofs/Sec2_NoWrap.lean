/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import BresinskyB.Proofs.Foundations
import all Bresinsky.GeneratorGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Section 2 (Part 1): Four-Sum Edge-Collapse, Universal No-Wrap, and Dual No-Wrap

Proves Lemma 2.1 (`lem:edge_collapse`), Theorem 2.2 (`thm:nowrap`) for arbitrary
`k ≥ 2`, and Corollary 2.3 (`cor:nowrap_x`) including at-most-one `X`-jump on
contiguous two-pair walks and unwrappedness of the three complements on `B_{123}`.
-/

@[expose] public section

namespace BresinskyB.Proofs

open Bresinsky BresinskyB

/-! ### Elementary `IntMem`, closure-extraction, and Rosales graph helpers -/

theorem intMem_natCast_iff {S : AddSubmonoid ℕ} {n : ℕ} :
    IntMem S (n : ℤ) ↔ n ∈ S := by
  constructor
  · rintro ⟨m, hm, hmn⟩
    have : m = n := by exact_mod_cast hmn
    rwa [← this]
  · intro hn
    exact ⟨n, hn, rfl⟩

theorem intMem_nonneg {S : AddSubmonoid ℕ} {z : ℤ} (hz : IntMem S z) : 0 ≤ z := by
  obtain ⟨n, _, rfl⟩ := hz
  exact Int.natCast_nonneg n

theorem intMem_sub_nat {S : AddSubmonoid ℕ} {a b : ℕ} :
    IntMem S ((a : ℤ) - (b : ℤ)) ↔ b ≤ a ∧ a - b ∈ S := by
  constructor
  · rintro ⟨n, hn, hne⟩
    have hle : b ≤ a := by omega
    have hsub : n = a - b := by omega
    exact ⟨hle, hsub ▸ hn⟩
  · rintro ⟨hle, hmem⟩
    exact ⟨a - b, hmem, by omega⟩

theorem mem_closure_range_decomp {e : ℕ} {g : Fin e → ℕ} {x : ℕ}
    (hx : x ∈ AddSubmonoid.closure (Set.range g)) (hpos : 0 < x) :
    ∃ i : Fin e, g i ≤ x ∧ x - g i ∈ AddSubmonoid.closure (Set.range g) := by
  obtain ⟨c, hc⟩ := (mem_closure_iff_weightedDegree g).mp hx
  have hex : ∃ i : Fin e, 0 < c i := by
    by_contra h0
    push Not at h0
    have hzero : weightedDegree g c = 0 := by
      unfold weightedDegree
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : c i = 0 := Nat.eq_zero_of_le_zero (h0 i)
      simp [hi]
    omega
  obtain ⟨i, hi⟩ := hex
  let c' : Fin e → ℕ := fun j => if j = i then c j - 1 else c j
  have hsum : weightedDegree g c = weightedDegree g c' + g i := by
    unfold weightedDegree
    have h1 : ∑ j : Fin e, c j * g j = c i * g i + ∑ j ∈ Finset.univ.erase i, c j * g j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have h2 : ∑ j : Fin e, c' j * g j = c' i * g i + ∑ j ∈ Finset.univ.erase i, c' j * g j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have her : ∑ j ∈ Finset.univ.erase i, c' j * g j = ∑ j ∈ Finset.univ.erase i, c j * g j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [c', hji]
    rw [h1, h2, her]
    simp only [c', ↓reduceIte]
    have : c i * g i = (c i - 1) * g i + g i := by
      have hci : c i = (c i - 1) + 1 := by omega
      conv_lhs => rw [hci, add_mul, one_mul]
    omega
  have hle : g i ≤ x := by omega
  have hmem : x - g i ∈ AddSubmonoid.closure (Set.range g) := by
    rw [mem_closure_iff_weightedDegree]
    exact ⟨c', by omega⟩
  exact ⟨i, hle, hmem⟩

/-- Any positive element of `closure (g '' {j | j ∉ S})` splits off some `g j` (`j ∉ S`)
leaving a remainder in `H`. -/
theorem exists_gen_of_mem_outside_closure {k : ℕ} {H : AddSubmonoid ℕ}
    {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) (p : Fin k) {w : ℕ}
    (hw : w ∈ AddSubmonoid.closure (g '' {j : Fin (2 * k) | j ∉ matchedPairK p}))
    (hpos : 0 < w) :
    ∃ j : Fin (2 * k), j ∉ matchedPairK p ∧ g j ≤ w ∧ w - g j ∈ H := by
  have hsub : AddSubmonoid.closure (g '' {j : Fin (2 * k) | j ∉ matchedPairK p}) ≤ H := by
    rw [← hS.generates]
    exact AddSubmonoid.closure_mono (by rintro _ ⟨j, _, rfl⟩; exact ⟨j, rfl⟩)
  induction hw using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨j, hj, rfl⟩ := hy
    exact ⟨j, hj, le_refl _, by simp [H.zero_mem]⟩
  | zero => omega
  | add a b ha hb iha ihb =>
    by_cases ha0 : 0 < a
    · obtain ⟨j, hj, hle, hm⟩ := iha ha0
      refine ⟨j, hj, by omega, ?_⟩
      have : a + b - g j = (a - g j) + b := by omega
      rw [this]; exact H.add_mem hm (hsub hb)
    · obtain ⟨j, hj, hle, hm⟩ := ihb (by omega)
      refine ⟨j, hj, by omega, ?_⟩
      have : a + b - g j = a + (b - g j) := by omega
      rw [this]; exact H.add_mem (hsub ha) hm

theorem pairSubmonoid_le_H {k : ℕ} {H : AddSubmonoid ℕ}
    {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) (p : Fin k) :
    pairSubmonoid g p ≤ H := by
  rw [← hS.generates]
  refine AddSubmonoid.closure_le.mpr ?_
  rintro y (rfl | rfl)
  · exact AddSubmonoid.subset_closure ⟨⟨2 * p.val, by omega⟩, rfl⟩
  · exact AddSubmonoid.subset_closure ⟨⟨2 * p.val + 1, by omega⟩, rfl⟩

theorem decomp_pair_outside {k : ℕ} {H : AddSubmonoid ℕ} {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) (p : Fin k) {x : ℕ} (hx : x ∈ H) :
    ∃ x_p x_rest : ℕ,
      x_p ∈ pairSubmonoid g p ∧
      x_rest ∈ AddSubmonoid.closure (g '' {j : Fin (2 * k) | j ∉ matchedPairK p}) ∧
      x = x_p + x_rest := by
  rw [← hS.generates] at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    by_cases hj : j ∈ matchedPairK p
    · refine ⟨g j, 0, ?_, AddSubmonoid.zero_mem _, by omega⟩
      simp only [matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact AddSubmonoid.subset_closure (Set.mem_insert _ _)
      · exact AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ rfl)
    · exact ⟨0, g j, AddSubmonoid.zero_mem _, AddSubmonoid.subset_closure ⟨j, hj, rfl⟩, by omega⟩
  | zero => exact ⟨0, 0, AddSubmonoid.zero_mem _, AddSubmonoid.zero_mem _, rfl⟩
  | add y z _ _ ihy ihz =>
    obtain ⟨yp, yr, hyp, hyr, rfl⟩ := ihy
    obtain ⟨zp, zr, hzp, hzr, rfl⟩ := ihz
    exact ⟨yp + zp, yr + zr, AddSubmonoid.add_mem _ hyp hzp, AddSubmonoid.add_mem _ hyr hzr, by omega⟩

/-- If `x ∈ H` excludes every outside generator `g j` (`j ∉ matchedPairK p`),
then `x ∈ pairSubmonoid g p`. -/
theorem mem_pairSubmonoid_of_excludes_outside {k : ℕ} {H : AddSubmonoid ℕ}
    {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) (p : Fin k) {x : ℕ} (hx : x ∈ H)
    (hno : ∀ j : Fin (2 * k), j ∉ matchedPairK p → ¬ IntMem H ((x : ℤ) - g j)) :
    x ∈ pairSubmonoid g p := by
  obtain ⟨xp, xr, hxp, hxr, rfl⟩ := decomp_pair_outside hS p hx
  have hxr0 : xr = 0 := by
    by_contra hne
    obtain ⟨j, hj, hle, hm⟩ := exists_gen_of_mem_outside_closure hS p hxr (by omega)
    apply hno j hj
    refine ⟨xp + (xr - g j), H.add_mem (pairSubmonoid_le_H hS p hxp) hm, ?_⟩
    omega
  simpa [hxr0] using hxp

theorem signedDivisorFace_singleton_iff {e : ℕ} (S : AddSubmonoid ℕ) (g : Fin e → ℕ)
    (h : ℕ) (i : Fin e) :
    SignedDivisorFace S g h {i} ↔ IntMem S ((h : ℤ) - (g i : ℤ)) := by
  simp [SignedDivisorFace]

theorem signedDivisorFace_pair_iff {e : ℕ} (S : AddSubmonoid ℕ) (g : Fin e → ℕ)
    (h : ℕ) {i j : Fin e} (hij : i ≠ j) :
    SignedDivisorFace S g h {i, j} ↔ IntMem S ((h : ℤ) - (g i : ℤ) - (g j : ℤ)) := by
  simp [SignedDivisorFace, Finset.sum_pair hij, sub_sub]

theorem mem_compVertices_of_reachable {e : ℕ} {g : Fin e → ℕ} {h : ℕ}
    {u v : GeneratorGraph.Vertex g h}
    (hr : (GeneratorGraph.graph g h).Reachable u v) :
    v.val ∈ compVertices g h ((GeneratorGraph.graph g h).connectedComponentMk u) := by
  classical
  simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨v.property, (SimpleGraph.ConnectedComponent.sound hr).symm⟩

theorem compVertices_mem_compPartition {e : ℕ} (g : Fin e → ℕ) (h : ℕ)
    (C : (GeneratorGraph.graph g h).ConnectedComponent) :
    compVertices g h C ∈ compPartition g h := by
  classical
  unfold compPartition
  let _ : Fintype (GeneratorGraph.graph g h).ConnectedComponent := Fintype.ofFinite _
  exact Finset.mem_image.mpr ⟨C, Finset.mem_univ C, rfl⟩

/-! ### Lemma 2.1: Four-Sum Edge-Collapse -/

theorem lemma_2_1_edge_collapse_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (_hh : h ∈ H)
    (hnot : ¬ IsSpecialFourSum g h) {i j : Fin 3} (hij : i ≠ j)
    (hedge : hasRosalesEdge g h ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩) :
    ∃ C ∈ compPartition g h,
      ⟨2 * i.val, by omega⟩ ∈ C ∧ ⟨2 * i.val + 1, by omega⟩ ∈ C ∧
      ⟨2 * j.val, by omega⟩ ∈ C ∧ ⟨2 * j.val + 1, by omega⟩ ∈ C := by
  let u0 : Fin 6 := ⟨2 * i.val, by omega⟩
  let u1 : Fin 6 := ⟨2 * i.val + 1, by omega⟩
  let v0 : Fin 6 := ⟨2 * j.val, by omega⟩
  let v1 : Fin 6 := ⟨2 * j.val + 1, by omega⟩
  have hstep_i : g u1 = g u0 + δ := hS.step i
  have hstep_j : g v1 = g v0 + δ := hS.step j
  have hfoursum : g u0 + g v1 = g u1 + g v0 := by omega
  have hne_u0_v1 : u0 ≠ v1 := hedge.1
  have hface : IntMem H ((h : ℤ) - g u0 - g v1) := by
    have hf := (signedDivisorFace_pair_iff _ g h hne_u0_v1).mp hedge.2
    rwa [hS.generates] at hf
  obtain ⟨hle_uv, hx_mem⟩ := intMem_sub_nat.mp
    (by simpa [sub_sub] using hface : IntMem H ((h : ℤ) - ((g u0 + g v1 : ℕ) : ℤ)))
  set x := h - (g u0 + g v1)
  have hx_pos : 0 < x := by
    by_contra h0
    have heq : h = g u0 + g v1 := by omega
    apply hnot
    unfold IsSpecialFourSum
    have h01 := hS.step 0; have h23 := hS.step 1; have h45 := hS.step 2
    fin_cases i <;> fin_cases j <;> simp_all [u0, v1] <;> omega
  have hx_cl : x ∈ AddSubmonoid.closure (Set.range g) := by rwa [hS.generates]
  obtain ⟨k, hgk_le, hxk_mem⟩ := mem_closure_range_decomp hx_cl hx_pos
  have hxk_H : x - g k ∈ H := by rwa [← hS.generates]
  have hmem_k : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {k} := by
    rw [signedDivisorFace_singleton_iff, hS.generates, intMem_sub_nat]
    refine ⟨by omega, ?_⟩
    have : h - g k = (x - g k) + (g u0 + g v1) := by omega
    rw [this]; exact H.add_mem hxk_H (H.add_mem (hS.gen_mem u0) (hS.gen_mem v1))
  have hmem_v : ∀ w : Fin 6, w = u0 ∨ w = u1 ∨ w = v0 ∨ w = v1 →
      SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {w} := by
    intro w hw
    rw [signedDivisorFace_singleton_iff, hS.generates, intMem_sub_nat]
    rcases hw with rfl | rfl | rfl | rfl
    · refine ⟨by omega, ?_⟩
      have : h - g u0 = x + g v1 := by omega
      rw [this]; exact H.add_mem hx_mem (hS.gen_mem v1)
    · refine ⟨by omega, ?_⟩
      have : h - g u1 = x + g v0 := by omega
      rw [this]; exact H.add_mem hx_mem (hS.gen_mem v0)
    · refine ⟨by omega, ?_⟩
      have : h - g v0 = x + g u1 := by omega
      rw [this]; exact H.add_mem hx_mem (hS.gen_mem u1)
    · refine ⟨by omega, ?_⟩
      have : h - g v1 = x + g u0 := by omega
      rw [this]; exact H.add_mem hx_mem (hS.gen_mem u0)
  let vk : GeneratorGraph.Vertex g h := ⟨k, hmem_k⟩
  let C := (GeneratorGraph.graph g h).connectedComponentMk vk
  refine ⟨compVertices g h C, compVertices_mem_compPartition g h C, ?_⟩
  have hreach : ∀ (w : Fin 6) (hw : w = u0 ∨ w = u1 ∨ w = v0 ∨ w = v1),
      w ∈ compVertices g h C := by
    intro w hw
    let vw : GeneratorGraph.Vertex g h := ⟨w, hmem_v w hw⟩
    apply mem_compVertices_of_reachable (u := vk) (v := vw)
    by_cases hwk : k = w
    · have : vk = vw := Subtype.ext hwk
      rw [this]
    · apply SimpleGraph.Adj.reachable
      show vk ≠ vw ∧ SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {vk.val, vw.val}
      refine ⟨fun heq => hwk (congrArg Subtype.val heq), ?_⟩
      change SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {k, w}
      rw [signedDivisorFace_pair_iff _ g h hwk, hS.generates]
      have hsub : IntMem H ((h : ℤ) - ((g k + g w : ℕ) : ℤ)) := by
        rw [intMem_sub_nat]
        rcases hw with rfl | rfl | rfl | rfl
        · refine ⟨by omega, ?_⟩
          have : h - (g k + g u0) = (x - g k) + g v1 := by omega
          rw [this]; exact H.add_mem hxk_H (hS.gen_mem v1)
        · refine ⟨by omega, ?_⟩
          have : h - (g k + g u1) = (x - g k) + g v0 := by omega
          rw [this]; exact H.add_mem hxk_H (hS.gen_mem v0)
        · refine ⟨by omega, ?_⟩
          have : h - (g k + g v0) = (x - g k) + g u1 := by omega
          rw [this]; exact H.add_mem hxk_H (hS.gen_mem u1)
        · refine ⟨by omega, ?_⟩
          have : h - (g k + g v1) = (x - g k) + g u0 := by omega
          rw [this]; exact H.add_mem hxk_H (hS.gen_mem u0)
      simpa [sub_sub] using hsub
  exact ⟨hreach u0 (by simp), hreach u1 (by simp), hreach v0 (by simp), hreach v1 (by simp)⟩

/-! ### Shared wrapped-element structural lemma for Theorem 2.2 and Corollary 2.3 -/

theorem wrapped_isolated_structure {k : ℕ} {H : AddSubmonoid ℕ}
    {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) (p : Fin k) {X u : ℕ}
    (hu : u ∈ pairSubmonoid g p)
    (hX : X = cLo g p * g ⟨2 * p.val, by omega⟩ + u)
    (hno_split : ∀ x_rest : ℕ,
      x_rest ∈ AddSubmonoid.closure (g '' {j : Fin (2 * k) | j ∉ matchedPairK p}) →
      x_rest ≠ 0 → x_rest ≠ X → ¬ IntMem (pairSubmonoid g p) ((X : ℤ) - (x_rest : ℤ))) :
    2 ≤ pairGcd g p ∧
    (∀ z : ℕ, pairGcd g p ∣ z → (z ∈ H ↔ z ∈ pairSubmonoid g p)) ∧
    ((pairGcd g p : ℤ) ∣ F) ∧
    (X : ℤ) = F + (g ⟨2 * p.val, by omega⟩ : ℤ) + (g ⟨2 * p.val + 1, by omega⟩ : ℤ) + (u : ℤ) := by
  let i0 : Fin (2 * k) := ⟨2 * p.val, by omega⟩
  let i1 : Fin (2 * k) := ⟨2 * p.val + 1, by omega⟩
  set Γ := pairGcd g p
  have hΓ_pos : 0 < Γ := pairGcd_pos hS p
  have hΓ_dvd_i0 : Γ ∣ g i0 := Nat.gcd_dvd_left _ _
  have hΓ_dvd_i1 : Γ ∣ g i1 := Nat.gcd_dvd_right _ _
  have hΓ_dvd_δ : Γ ∣ δ := by
    have h := pairGcd_eq_gcd_delta hS p
    change Γ = Nat.gcd (g i0) δ at h
    rw [h]; exact Nat.gcd_dvd_right _ _
  have hpair_sub_H : pairSubmonoid g p ≤ H := pairSubmonoid_le_H hS p
  have hpair_dvd : ∀ y ∈ pairSubmonoid g p, Γ ∣ y := by
    intro y hy
    obtain ⟨a, b, rfl⟩ := (mem_pairSubmonoid_iff g p).mp hy
    exact dvd_add (dvd_mul_of_dvd_right hΓ_dvd_i0 a) (dvd_mul_of_dvd_right hΓ_dvd_i1 b)
  have hi0_pair : g i0 ∈ pairSubmonoid g p :=
    AddSubmonoid.subset_closure (Set.mem_insert _ _)
  have hi1_pair : g i1 ∈ pairSubmonoid g p :=
    AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hX' : X = cLo g p * g i0 + u := hX
  have hX_mem_pair : X ∈ pairSubmonoid g p := by
    rw [hX']
    exact AddSubmonoid.add_mem _ (AddSubmonoid.nsmul_mem _ hi0_pair (cLo g p)) hu
  -- Step 1: H ∩ Γℤ = S_{2p, 2p+1}
  have hcap : ∀ z : ℕ, Γ ∣ z → (z ∈ H ↔ z ∈ pairSubmonoid g p) := by
    intro z hzΓ
    refine ⟨fun hzH => ?_, fun hzP => hpair_sub_H hzP⟩
    obtain ⟨xp, xr, hxp, hxr, rfl⟩ := decomp_pair_outside hS p hzH
    have hxrΓ : Γ ∣ xr := (Nat.dvd_add_right (hpair_dvd xp hxp)).mp hzΓ
    by_cases hxr0 : xr = 0
    · subst hxr0; simpa using hxp
    · by_cases hxrX : xr = X
      · subst hxrX; exact AddSubmonoid.add_mem _ hxp hX_mem_pair
      · have hnot : ¬ IntMem (pairSubmonoid g p) ((X : ℤ) - (xr : ℤ)) :=
          hno_split xr hxr hxr0 hxrX
        have hdvd_diff : (Γ : ℤ) ∣ ((X : ℤ) - (xr : ℤ)) :=
          dvd_sub (by exact_mod_cast hpair_dvd X hX_mem_pair) (by exact_mod_cast hxrΓ)
        have hsym := (sylvester_pair_symm hS p hdvd_diff).mp hnot
        obtain ⟨v, hv, hveq⟩ := hsym
        have hxr_eq : xr = g i0 + g i1 + u + v := by
          have hXZ : (X : ℤ) = (cLo g p * g i0 : ℕ) + u := by exact_mod_cast hX'
          change (v : ℤ) = (cLo g p * g i0 : ℕ) - (g i0 : ℤ) - (g i1 : ℤ) - ((X : ℤ) - (xr : ℤ)) at hveq
          omega
        have hxr_pair : xr ∈ pairSubmonoid g p := by
          rw [hxr_eq]
          exact AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ hi0_pair hi1_pair) hu) hv
        exact AddSubmonoid.add_mem _ hxp hxr_pair
  -- Γ ≥ 2 because k ≥ 2 gives a generator outside matchedPairK p
  have hΓ_ge2 : 2 ≤ Γ := by
    by_contra hlt
    have hΓpos : 0 < Γ := pairGcd_pos hS p
    have hΓ1 : Γ = 1 := by omega
    have hq : ∃ q : Fin k, q ≠ p := by
      have hk := hS.hk
      by_cases hp0 : p.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have h1 : (1 : ℕ) = p.val := congrArg Fin.val h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have h1 : (0 : ℕ) = p.val := congrArg Fin.val h; omega⟩
    obtain ⟨q, hqp⟩ := hq
    let j : Fin (2 * k) := ⟨2 * q.val, by omega⟩
    have hj_mem : g j ∈ pairSubmonoid g p :=
      (hcap (g j) (by change Γ ∣ g j; rw [hΓ1]; exact one_dvd _)).mp (hS.gen_mem j)
    obtain ⟨a, b, hab⟩ := (mem_pairSubmonoid_iff g p).mp hj_mem
    have hnot_other := hS.gen_not_mem_others j
    apply hnot_other
    rw [← hab]
    have hqp_val : q.val ≠ p.val := Fin.val_ne_of_ne hqp
    have hne0 : i0 ≠ j := fun h => hqp_val (by have h1 : (i0 : ℕ) = (j : ℕ) := congrArg Fin.val h; change 2 * p.val = 2 * q.val at h1; omega)
    have hne1 : i1 ≠ j := fun h => hqp_val (by have h1 : (i1 : ℕ) = (j : ℕ) := congrArg Fin.val h; change 2 * p.val + 1 = 2 * q.val at h1; omega)
    have hm0 : g i0 ∈ AddSubmonoid.closure (g '' {t : Fin (2 * k) | t ≠ j}) :=
      AddSubmonoid.subset_closure ⟨i0, hne0, rfl⟩
    have hm1 : g i1 ∈ AddSubmonoid.closure (g '' {t : Fin (2 * k) | t ≠ j}) :=
      AddSubmonoid.subset_closure ⟨i1, hne1, rfl⟩
    exact AddSubmonoid.add_mem _ (AddSubmonoid.nsmul_mem _ hm0 a) (AddSubmonoid.nsmul_mem _ hm1 b)
  -- Scaled Sylvester Frobenius number Ftilde = cLo * g i0 - g i0 - g i1
  let Ftilde : ℤ := (cLo g p * g i0 : ℕ) - (g i0 : ℤ) - (g i1 : ℤ)
  have hFtilde_dvd : (Γ : ℤ) ∣ Ftilde := by
    refine dvd_sub (dvd_sub ?_ (by exact_mod_cast hΓ_dvd_i0)) (by exact_mod_cast hΓ_dvd_i1)
    exact_mod_cast dvd_mul_of_dvd_right hΓ_dvd_i0 (cLo g p)
  have hFtilde_not_pair : ¬ IntMem (pairSubmonoid g p) Ftilde := by
    have h0 : IntMem (pairSubmonoid g p) 0 := ⟨0, AddSubmonoid.zero_mem _, rfl⟩
    exact (sylvester_pair_symm hS p hFtilde_dvd).mpr (by
      have heq : ((cLo g p * g i0 : ℕ) : ℤ) - (g i0 : ℤ) - (g i1 : ℤ) - Ftilde = 0 := by
        simp [Ftilde]
      rw [heq]; exact h0)
  have hFtilde_not_H : ¬ IntMem H Ftilde := by
    rintro ⟨n, hn, hne⟩
    have hnΓ : Γ ∣ n := by
      have : (Γ : ℤ) ∣ (n : ℤ) := hne ▸ hFtilde_dvd
      exact_mod_cast this
    exact hFtilde_not_pair ⟨n, (hcap n hnΓ).mp hn, hne⟩
  -- Step 2b: Γ ∣ F
  have hΓ_dvd_F : (Γ : ℤ) ∣ F := by
    by_contra hndvd
    have hcoset : ∀ z : ℤ, (Γ : ℤ) ∣ (F - z) →
        (IntMem H z ↔ IntMem (pairSubmonoid g p) (z - (F - Ftilde))) := by
      intro z hdz
      have hiff1 : IntMem H z ↔ ¬ IntMem H (F - z) := hS.symmetric z
      have hiff2 : IntMem H (F - z) ↔ IntMem (pairSubmonoid g p) (F - z) := by
        constructor
        · rintro ⟨m, hm, hme⟩
          have hmΓ : Γ ∣ m := by exact_mod_cast (hme ▸ hdz)
          exact ⟨m, (hcap m hmΓ).mp hm, hme⟩
        · rintro ⟨m, hm, hme⟩
          exact ⟨m, hpair_sub_H hm, hme⟩
      rw [hiff1, hiff2, sylvester_pair_symm hS p hdz]
      have heq : ((cLo g p * g i0 : ℕ) : ℤ) - (g i0 : ℤ) - (g i1 : ℤ) - (F - z) =
          z - (F - Ftilde) := by simp [Ftilde]; ring
      rw [heq]
    have hymin_dvd : (Γ : ℤ) ∣ (F - (F - Ftilde)) := by simpa using hFtilde_dvd
    have hymin_H : IntMem H (F - Ftilde) := by
      apply (hcoset (F - Ftilde) hymin_dvd).mpr
      rw [sub_self]
      exact ⟨0, AddSubmonoid.zero_mem _, rfl⟩
    obtain ⟨ymin, hymin_mem, hymin_eq⟩ := hymin_H
    have hymin_not_pair : ymin ∉ pairSubmonoid g p := by
      intro hp_mem
      have h1 : (Γ : ℤ) ∣ (ymin : ℤ) := by exact_mod_cast hpair_dvd ymin hp_mem
      have h2 : (Γ : ℤ) ∣ F := by
        have : F = (ymin : ℤ) + Ftilde := by linarith
        rw [this]; exact dvd_add h1 hFtilde_dvd
      exact hndvd h2
    obtain ⟨xp, xr, hxp, hxr, hy_decomp⟩ := decomp_pair_outside hS p hymin_mem
    have hxr_pos : 0 < xr := by
      by_contra h0
      have hz : xr = 0 := by omega
      rw [hz, add_zero] at hy_decomp
      exact hymin_not_pair (hy_decomp ▸ hxp)
    obtain ⟨j, _, hgj_le, hsub_xr⟩ := exists_gen_of_mem_outside_closure hS p hxr hxr_pos
    have hsub_H : ymin - g j ∈ H := by
      have : ymin - g j = xp + (xr - g j) := by omega
      rw [this]; exact H.add_mem (hpair_sub_H hxp) hsub_xr
    let q : Fin k := ⟨j.val / 2, by omega⟩
    let jq0 : Fin (2 * k) := ⟨2 * q.val, by omega⟩
    let jq1 : Fin (2 * k) := ⟨2 * q.val + 1, by omega⟩
    have hstep_q : g jq1 = g jq0 + δ := hS.step q
    by_cases hodd : j.val % 2 = 1
    · have hj_eq : j = jq1 := Fin.ext (by dsimp [q, jq1]; omega)
      have hgj_eq : g j = g jq0 + δ := by rw [congrArg g hj_eq, hstep_q]
      have hy_minus_δ : IntMem H ((ymin : ℤ) - (δ : ℤ)) := by
        rw [intMem_sub_nat]
        refine ⟨by omega, ?_⟩
        have heq : ymin - δ = (ymin - g j) + g jq0 := by omega
        rw [heq]; exact H.add_mem hsub_H (hS.gen_mem jq0)
      have hdvd_m : (Γ : ℤ) ∣ (F - ((ymin : ℤ) - (δ : ℤ))) := by
        have : F - ((ymin : ℤ) - (δ : ℤ)) = Ftilde + (δ : ℤ) := by linarith
        rw [this]; exact dvd_add hFtilde_dvd (by exact_mod_cast hΓ_dvd_δ)
      have hpair_m := (hcoset ((ymin : ℤ) - (δ : ℤ)) hdvd_m).mp hy_minus_δ
      have hneg := intMem_nonneg hpair_m
      have hδ := hS.hδ
      omega
    · have hj_eq : j = jq0 := Fin.ext (by dsimp [q, jq0]; omega)
      have hgj_eq : g jq1 = g j + δ := by rw [hstep_q, congrArg g hj_eq]
      have hy_plus_δ : IntMem H ((ymin : ℤ) + (δ : ℤ)) := by
        refine ⟨ymin + δ, ?_, by push_cast; ring⟩
        have heq : ymin + δ = (ymin - g j) + g jq1 := by omega
        rw [heq]; exact H.add_mem hsub_H (hS.gen_mem jq1)
      have hdvd_p : (Γ : ℤ) ∣ (F - ((ymin : ℤ) + (δ : ℤ))) := by
        have : F - ((ymin : ℤ) + (δ : ℤ)) = Ftilde - (δ : ℤ) := by linarith
        rw [this]; exact dvd_sub hFtilde_dvd (by exact_mod_cast hΓ_dvd_δ)
      have hpair_p := (hcoset ((ymin : ℤ) + (δ : ℤ)) hdvd_p).mp hy_plus_δ
      have hδ_pair : IntMem (pairSubmonoid g p) (δ : ℤ) := by
        have heq : ((ymin : ℤ) + (δ : ℤ)) - (F - Ftilde) = (δ : ℤ) := by linarith
        rwa [heq] at hpair_p
      exact hS.delta_not_mem (hpair_sub_H (intMem_natCast_iff.mp hδ_pair))
  have hF_eq : F = Ftilde := by
    have hle1 : Ftilde ≤ F := hS.symmetric.greatest_gap.2 hFtilde_not_H
    have hF_not_pair : ¬ IntMem (pairSubmonoid g p) F := fun hF =>
      hS.symmetric.greatest_gap.1 (by obtain ⟨m, hm, hme⟩ := hF; exact ⟨m, hpair_sub_H hm, hme⟩)
    have hdiff_mem := (sylvester_pair_symm hS p hΓ_dvd_F).mp hF_not_pair
    have hle2 : 0 ≤ Ftilde - F := by
      have := intMem_nonneg hdiff_mem
      simpa [Ftilde] using this
    omega
  have hXZ : (X : ℤ) = (cLo g p * g i0 : ℕ) + (u : ℤ) := by exact_mod_cast hX'
  exact ⟨hΓ_ge2, hcap, hΓ_dvd_F, by simp [Ftilde] at hF_eq; linarith⟩

/-! ### Theorem 2.2: Universal No-Wrap for Isolated Matched Pairs -/

theorem theorem_2_2_nowrap_proved {k : ℕ} {H : AddSubmonoid ℕ}
    {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) {h : ℕ} (_hh : h ∈ H)
    (hno_cross : ∀ u : Fin (2 * k), u.val < 2 → ∀ v : Fin (2 * k), 2 ≤ v.val →
      ¬ hasRosalesEdge g h u v)
    (hout : ∃ v : Fin (2 * k), 2 ≤ v.val ∧ IntMem H ((h : ℤ) - (g v : ℤ))) :
    (∀ a b : ℕ, a * g ⟨0, by have := hS.hk; omega⟩ + b * g ⟨1, by have := hS.hk; omega⟩ = h →
      a < cLo g ⟨0, by have := hS.hk; omega⟩ ∧ b < cHi g ⟨0, by have := hS.hk; omega⟩) ∧
    (∀ a₁ b₁ a₂ b₂ : ℕ,
      a₁ * g ⟨0, by have := hS.hk; omega⟩ + b₁ * g ⟨1, by have := hS.hk; omega⟩ = h →
      a₂ * g ⟨0, by have := hS.hk; omega⟩ + b₂ * g ⟨1, by have := hS.hk; omega⟩ = h →
      a₁ = a₂ ∧ b₁ = b₂) := by
  let p0 : Fin k := ⟨0, by have := hS.hk; omega⟩
  let i0 : Fin (2 * k) := ⟨0, by have := hS.hk; omega⟩
  let i1 : Fin (2 * k) := ⟨1, by have := hS.hk; omega⟩
  have hnowrap : ∀ a b : ℕ, a * g i0 + b * g i1 = h → a < cLo g p0 ∧ b < cHi g p0 := by
    intro a b hab
    by_contra hwrap
    have hwrapped : ∃ u ∈ pairSubmonoid g p0, h = cLo g p0 * g i0 + u := by
      by_cases ha : cLo g p0 ≤ a
      · refine ⟨(a - cLo g p0) * g i0 + b * g i1,
          (mem_pairSubmonoid_iff g p0).mpr ⟨a - cLo g p0, b, rfl⟩, ?_⟩
        have : a * g i0 = cLo g p0 * g i0 + (a - cLo g p0) * g i0 := by
          have h1 : a = cLo g p0 + (a - cLo g p0) := by omega
          conv_lhs => rw [h1, add_mul]
        omega
      · have hb : cHi g p0 ≤ b := by omega
        refine ⟨a * g i0 + (b - cHi g p0) * g i1,
          (mem_pairSubmonoid_iff g p0).mpr ⟨a, b - cHi g p0, rfl⟩, ?_⟩
        have hmul : cLo g p0 * g i0 = cHi g p0 * g i1 := cLo_mul_eq_cHi_mul g p0
        have : b * g i1 = cHi g p0 * g i1 + (b - cHi g p0) * g i1 := by
          have h1 : b = cHi g p0 + (b - cHi g p0) := by omega
          conv_lhs => rw [h1, add_mul]
        omega
    obtain ⟨u, hu, hX⟩ := hwrapped
    have hno_split : ∀ xr : ℕ,
        xr ∈ AddSubmonoid.closure (g '' {j : Fin (2 * k) | j ∉ matchedPairK p0}) →
        xr ≠ 0 → xr ≠ h → ¬ IntMem (pairSubmonoid g p0) ((h : ℤ) - (xr : ℤ)) := by
      intro xr hxr hxr0 hxrh hmem
      obtain ⟨y, hy_pair, hyeq⟩ := hmem
      have hy_pos : 0 < y := by omega
      obtain ⟨a', b', hab'⟩ := (mem_pairSubmonoid_iff g p0).mp hy_pair
      have hab'_eq : a' * g i0 + b' * g i1 = y := hab'
      have hu_ex : ∃ u_idx : Fin (2 * k), u_idx.val < 2 ∧ g u_idx ≤ y ∧ y - g u_idx ∈ H := by
        by_cases ha' : 0 < a'
        · have hle : g i0 ≤ y := by
            have h1 : 1 * g i0 ≤ a' * g i0 := Nat.mul_le_mul_right _ ha'
            omega
          refine ⟨i0, by simp [i0], hle, ?_⟩
          have : y - g i0 = (a' - 1) * g i0 + b' * g i1 := by
            have h1 : a' = (a' - 1) + 1 := by omega
            have h2 : a' * g i0 = (a' - 1) * g i0 + g i0 := by conv_lhs => rw [h1, add_mul, one_mul]
            omega
          rw [this]
          exact H.add_mem (H.nsmul_mem (hS.gen_mem i0) _) (H.nsmul_mem (hS.gen_mem i1) _)
        · have hb' : 0 < b' := by
            have h1 : a' = 0 := by omega
            have h2 : 0 < g i1 := hS.gen_pos i1
            nlinarith only [hab'_eq, hy_pos, h1, h2]
          have hle : g i1 ≤ y := by
            have h1 : 1 * g i1 ≤ b' * g i1 := Nat.mul_le_mul_right _ hb'
            omega
          refine ⟨i1, by simp [i1], hle, ?_⟩
          have : y - g i1 = a' * g i0 + (b' - 1) * g i1 := by
            have h1 : b' = (b' - 1) + 1 := by omega
            have h2 : b' * g i1 = (b' - 1) * g i1 + g i1 := by conv_lhs => rw [h1, add_mul, one_mul]
            omega
          rw [this]
          exact H.add_mem (H.nsmul_mem (hS.gen_mem i0) _) (H.nsmul_mem (hS.gen_mem i1) _)
      obtain ⟨v_idx, hv_out, hgv_le, hxv_H⟩ := exists_gen_of_mem_outside_closure hS p0 hxr (by omega)
      have hv_ge : 2 ≤ v_idx.val := by
        simp only [matchedPairK, p0, Finset.mem_insert, Finset.mem_singleton] at hv_out
        push Not at hv_out
        have h0 : v_idx.val ≠ 0 := fun heq => hv_out.1 (Fin.ext heq)
        have h1 : v_idx.val ≠ 1 := fun heq => hv_out.2 (Fin.ext heq)
        omega
      obtain ⟨u_idx, hu_lt, hgu_le, hyu_H⟩ := hu_ex
      apply hno_cross u_idx hu_lt v_idx hv_ge
      have hne : u_idx ≠ v_idx := fun heq => by have := congrArg Fin.val heq; omega
      refine ⟨hne, ?_⟩
      rw [signedDivisorFace_pair_iff _ g h hne, hS.generates]
      refine ⟨(y - g u_idx) + (xr - g v_idx), H.add_mem hyu_H hxv_H, ?_⟩
      omega
    obtain ⟨_, _, _, hF_eq⟩ := wrapped_isolated_structure hS p0 hu hX hno_split
    obtain ⟨j, hj_ge, _⟩ := hout
    have hno_edge : ¬ IntMem H ((h : ℤ) - g i0 - g j) := by
      intro hmem
      apply hno_cross i0 (by simp [i0]) j hj_ge
      have hne : i0 ≠ j := fun heq => by have := congrArg Fin.val heq; simp [i0] at this; omega
      refine ⟨hne, ?_⟩
      rw [signedDivisorFace_pair_iff _ g h hne, hS.generates]
      exact hmem
    have hcomp := hS.symmetric.complement_of_gap hno_edge
    obtain ⟨w, hw_H, hweq⟩ := hcomp
    have hF_eq' : (h : ℤ) = F + (g i0 : ℤ) + (g i1 : ℤ) + (u : ℤ) := hF_eq
    have hgj_eq : g j = g i1 + u + w := by omega
    have hu_H : u ∈ H := pairSubmonoid_le_H hS p0 hu
    have hat := hS.gen_atom j
    have hsplit := hat.2.2 (g i1) (hS.gen_mem i1) (u + w) (H.add_mem hu_H hw_H) (by omega)
    rcases hsplit with h0 | huw0
    · have := hS.gen_pos i1; omega
    · have heq : g j = g i1 := by omega
      have := congrArg Fin.val (hS.injective heq)
      simp [i1] at this
      omega
  refine ⟨hnowrap, fun a₁ b₁ a₂ b₂ h1 h2 => ?_⟩
  have r1 := hnowrap a₁ b₁ h1
  have r2 := hnowrap a₂ b₂ h2
  exact unwrapped_unique hS p0 ⟨r1.1, r1.2, h1⟩ ⟨r2.1, r2.2, h2⟩

/-! ### Helper: `compPartition` membership implies vertex/edge properties -/

theorem mem_rosales_of_mem_compPartition {e : ℕ} {g : Fin e → ℕ} {h : ℕ}
    {A : Finset (Fin e)} (hA : A ∈ compPartition g h) {i : Fin e} (hi : i ∈ A) :
    IntMem (AddSubmonoid.closure (Set.range g)) ((h : ℤ) - (g i : ℤ)) := by
  classical
  obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hA
  simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨hface, _⟩ := hi
  exact (signedDivisorFace_singleton_iff _ g h i).mp hface

theorem not_mem_rosales_of_not_in_compPartition {e : ℕ} {g : Fin e → ℕ} {h : ℕ} {i : Fin e}
    (hnot : ∀ A ∈ compPartition g h, i ∉ A) :
    ¬ IntMem (AddSubmonoid.closure (Set.range g)) ((h : ℤ) - (g i : ℤ)) := by
  intro hmem
  have hface : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {i} :=
    (signedDivisorFace_singleton_iff _ g h i).mpr hmem
  let v : GeneratorGraph.Vertex g h := ⟨i, hface⟩
  let C := (GeneratorGraph.graph g h).connectedComponentMk v
  apply hnot (compVertices g h C) (compVertices_mem_compPartition g h C)
  exact mem_compVertices_of_reachable (SimpleGraph.Reachable.rfl (u := v))

theorem no_edge_between_distinct_comps {e : ℕ} {g : Fin e → ℕ} {h : ℕ}
    {A B : Finset (Fin e)} (hA : A ∈ compPartition g h) (hB : B ∈ compPartition g h)
    (hAB : A ≠ B) {i j : Fin e} (hi : i ∈ A) (hj : j ∈ B) :
    ¬ hasRosalesEdge g h i j := by
  classical
  intro hedge
  obtain ⟨CA, _, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨CB, _, rfl⟩ := Finset.mem_image.mp hB
  simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  obtain ⟨hfi, hci⟩ := hi
  obtain ⟨hfj, hcj⟩ := hj
  let vi : GeneratorGraph.Vertex g h := ⟨i, hfi⟩
  let vj : GeneratorGraph.Vertex g h := ⟨j, hfj⟩
  have hadj : (GeneratorGraph.graph g h).Adj vi vj := by
    show vi ≠ vj ∧ SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {vi.val, vj.val}
    exact ⟨fun heq => hedge.1 (congrArg Subtype.val heq), hedge.2⟩
  have hceq : CA = CB := hci.symm.trans ((SimpleGraph.ConnectedComponent.sound hadj.reachable).trans hcj)
  exact hAB (congrArg (compVertices g h) hceq)

theorem mem_compPartition_iff {e : ℕ} {g : Fin e → ℕ} {h : ℕ} {A : Finset (Fin e)} :
    A ∈ compPartition g h ↔ ∃ C : (GeneratorGraph.graph g h).ConnectedComponent, compVertices g h C = A := by
  classical
  unfold compPartition
  let _ : Fintype (GeneratorGraph.graph g h).ConnectedComponent := Fintype.ofFinite _
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

/-- Generalization of Theorem 2.2 to any matched pair `p : Fin k`. -/
theorem nowrap_pair {k : ℕ} {H : AddSubmonoid ℕ}
    {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) (p : Fin k) {h : ℕ}
    (hno_cross : ∀ u ∈ matchedPairK p, ∀ v : Fin (2 * k), v ∉ matchedPairK p →
      ¬ hasRosalesEdge g h u v)
    (hout : ∃ v : Fin (2 * k), v ∉ matchedPairK p ∧ IntMem H ((h : ℤ) - (g v : ℤ))) :
    ∀ a b : ℕ, a * g ⟨2 * p.val, by omega⟩ + b * g ⟨2 * p.val + 1, by omega⟩ = h →
      a < cLo g p ∧ b < cHi g p := by
  let i0 : Fin (2 * k) := ⟨2 * p.val, by omega⟩
  let i1 : Fin (2 * k) := ⟨2 * p.val + 1, by omega⟩
  have hi0_mem : i0 ∈ matchedPairK p := Finset.mem_insert_self _ _
  have hi1_mem : i1 ∈ matchedPairK p := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  intro a b hab
  have hab' : a * g i0 + b * g i1 = h := hab
  by_contra hwrap
  have hwrapped : ∃ u ∈ pairSubmonoid g p, h = cLo g p * g i0 + u := by
    by_cases ha : cLo g p ≤ a
    · refine ⟨(a - cLo g p) * g i0 + b * g i1,
        (mem_pairSubmonoid_iff g p).mpr ⟨a - cLo g p, b, rfl⟩, ?_⟩
      have : a * g i0 = cLo g p * g i0 + (a - cLo g p) * g i0 := by
        have h1 : a = cLo g p + (a - cLo g p) := by omega
        conv_lhs => rw [h1, add_mul]
      omega
    · have hb : cHi g p ≤ b := by omega
      refine ⟨a * g i0 + (b - cHi g p) * g i1,
        (mem_pairSubmonoid_iff g p).mpr ⟨a, b - cHi g p, rfl⟩, ?_⟩
      have hmul : cLo g p * g i0 = cHi g p * g i1 := cLo_mul_eq_cHi_mul g p
      have : b * g i1 = cHi g p * g i1 + (b - cHi g p) * g i1 := by
        have h1 : b = cHi g p + (b - cHi g p) := by omega
        conv_lhs => rw [h1, add_mul]
      omega
  obtain ⟨u, hu, hX⟩ := hwrapped
  have hno_split : ∀ xr : ℕ,
      xr ∈ AddSubmonoid.closure (g '' {j : Fin (2 * k) | j ∉ matchedPairK p}) →
      xr ≠ 0 → xr ≠ h → ¬ IntMem (pairSubmonoid g p) ((h : ℤ) - (xr : ℤ)) := by
    intro xr hxr hxr0 hxrh ⟨y, hy_pair, hyeq⟩
    have hy_pos : 0 < y := by omega
    obtain ⟨a', b', hab'⟩ := (mem_pairSubmonoid_iff g p).mp hy_pair
    have hab'_eq : a' * g i0 + b' * g i1 = y := hab'
    have hu_ex : ∃ u_idx ∈ matchedPairK p, g u_idx ≤ y ∧ y - g u_idx ∈ H := by
      by_cases ha' : 0 < a'
      · have hle : g i0 ≤ y := by
          have : 1 * g i0 ≤ a' * g i0 := Nat.mul_le_mul_right _ ha'
          omega
        refine ⟨i0, hi0_mem, hle, ?_⟩
        have : y - g i0 = (a' - 1) * g i0 + b' * g i1 := by
          have h1 : a' = (a' - 1) + 1 := by omega
          have h2 : a' * g i0 = (a' - 1) * g i0 + g i0 := by conv_lhs => rw [h1, add_mul, one_mul]
          omega
        rw [this]; exact H.add_mem (H.nsmul_mem (hS.gen_mem i0) _) (H.nsmul_mem (hS.gen_mem i1) _)
      · have hb' : 0 < b' := by
          have h1 : a' = 0 := by omega
          have h2 : 0 < g i1 := hS.gen_pos i1
          nlinarith only [hab'_eq, hy_pos, h1, h2]
        have hle : g i1 ≤ y := by
          have : 1 * g i1 ≤ b' * g i1 := Nat.mul_le_mul_right _ hb'
          omega
        refine ⟨i1, hi1_mem, hle, ?_⟩
        have : y - g i1 = a' * g i0 + (b' - 1) * g i1 := by
          have h1 : b' = (b' - 1) + 1 := by omega
          have h2 : b' * g i1 = (b' - 1) * g i1 + g i1 := by conv_lhs => rw [h1, add_mul, one_mul]
          omega
        rw [this]; exact H.add_mem (H.nsmul_mem (hS.gen_mem i0) _) (H.nsmul_mem (hS.gen_mem i1) _)
    obtain ⟨v_idx, hv_out, hgv_le, hxv_H⟩ := exists_gen_of_mem_outside_closure hS p hxr (by omega)
    obtain ⟨u_idx, hu_in, hgu_le, hyu_H⟩ := hu_ex
    apply hno_cross u_idx hu_in v_idx hv_out
    have hne : u_idx ≠ v_idx := fun heq => hv_out (heq ▸ hu_in)
    refine ⟨hne, ?_⟩
    rw [signedDivisorFace_pair_iff _ g h hne, hS.generates]
    refine ⟨(y - g u_idx) + (xr - g v_idx), H.add_mem hyu_H hxv_H, ?_⟩
    omega
  obtain ⟨_, _, _, hF_eq⟩ := wrapped_isolated_structure hS p hu hX hno_split
  obtain ⟨j, hj_out, _⟩ := hout
  have hno_edge : ¬ IntMem H ((h : ℤ) - g i0 - g j) := by
    intro hmem
    apply hno_cross i0 hi0_mem j hj_out
    have hne : i0 ≠ j := fun heq => hj_out (heq ▸ hi0_mem)
    refine ⟨hne, ?_⟩
    rw [signedDivisorFace_pair_iff _ g h hne, hS.generates]
    exact hmem
  obtain ⟨w, hw_H, hweq⟩ := hS.symmetric.complement_of_gap hno_edge
  have hF_eq' : (h : ℤ) = F + (g i0 : ℤ) + (g i1 : ℤ) + (u : ℤ) := hF_eq
  have hgj_eq : g j = g i1 + u + w := by omega
  have hu_H : u ∈ H := pairSubmonoid_le_H hS p hu
  have hat := hS.gen_atom j
  rcases hat.2.2 (g i1) (hS.gen_mem i1) (u + w) (H.add_mem hu_H hw_H) (by omega) with h0 | huw0
  · have := hS.gen_pos i1; omega
  · have heq : g j = g i1 := by omega
    exact hj_out ((hS.injective heq) ▸ hi1_mem)

theorem pair_component_rep {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (p : Fin 3)
    (hp_comp : matchedPair p ∈ compPartition g h)
    (hother : ∃ B ∈ compPartition g h, B ≠ matchedPair p) :
    ∃! ab : ℕ × ℕ, IsUnwrappedRep6 g p h ab.1 ab.2 ∧ 1 ≤ ab.1 ∧ 1 ≤ ab.2 := by
  let i0 : Fin 6 := ⟨2 * p.val, by omega⟩
  let i1 : Fin 6 := ⟨2 * p.val + 1, by omega⟩
  have hi0_mem : i0 ∈ matchedPair p := Finset.mem_insert_self _ _
  have hi1_mem : i1 ∈ matchedPair p := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hh0 : IntMem H ((h : ℤ) - g i0) := by
    rw [← hS.generates]; exact mem_rosales_of_mem_compPartition hp_comp hi0_mem
  have hh1 : IntMem H ((h : ℤ) - g i1) := by
    rw [← hS.generates]; exact mem_rosales_of_mem_compPartition hp_comp hi1_mem
  have hno_cross : ∀ u ∈ matchedPair p, ∀ v : Fin 6, v ∉ matchedPair p → ¬ hasRosalesEdge g h u v := by
    intro u hu v hv hedge
    by_cases hv_in : ∃ B ∈ compPartition g h, v ∈ B
    · obtain ⟨B, hB, hvB⟩ := hv_in
      exact no_edge_between_distinct_comps hp_comp hB (fun heq => hv (heq ▸ hvB)) hu hvB hedge
    · push Not at hv_in
      apply not_mem_rosales_of_not_in_compPartition hv_in
      obtain ⟨m, hm, hme⟩ := (signedDivisorFace_pair_iff _ g h hedge.1).mp hedge.2
      refine ⟨m + g u, AddSubmonoid.add_mem _ hm (AddSubmonoid.subset_closure ⟨u, rfl⟩), ?_⟩
      push_cast; linarith
  obtain ⟨hle0, hh0_mem⟩ := intMem_sub_nat.mp hh0
  have hh0_pair : h - g i0 ∈ pairSubmonoid6 g p := by
    apply mem_pairSubmonoid_of_excludes_outside (k := 3) hS p hh0_mem
    intro v hv hmv
    apply hno_cross i0 hi0_mem v hv
    have hne : i0 ≠ v := fun heq => hv (heq ▸ hi0_mem)
    refine ⟨hne, ?_⟩
    rw [signedDivisorFace_pair_iff _ g h hne, hS.generates]
    have heq : (h : ℤ) - g i0 - g v = ((h - g i0 : ℕ) : ℤ) - g v := by omega
    rwa [heq]
  obtain ⟨a0, b0, hab0⟩ := (mem_pairSubmonoid_iff (k := 3) g p).mp hh0_pair
  have hrep0 : (a0 + 1) * g i0 + b0 * g i1 = h := by
    have : (a0 + 1) * g i0 = a0 * g i0 + g i0 := by ring
    change a0 * g i0 + b0 * g i1 = h - g i0 at hab0
    omega
  obtain ⟨hle1, hh1_mem⟩ := intMem_sub_nat.mp hh1
  have hh1_pair : h - g i1 ∈ pairSubmonoid6 g p := by
    apply mem_pairSubmonoid_of_excludes_outside (k := 3) hS p hh1_mem
    intro v hv hmv
    apply hno_cross i1 hi1_mem v hv
    have hne : i1 ≠ v := fun heq => hv (heq ▸ hi1_mem)
    refine ⟨hne, ?_⟩
    rw [signedDivisorFace_pair_iff _ g h hne, hS.generates]
    have heq : (h : ℤ) - g i1 - g v = ((h - g i1 : ℕ) : ℤ) - g v := by omega
    rwa [heq]
  obtain ⟨a1, b1, hab1⟩ := (mem_pairSubmonoid_iff (k := 3) g p).mp hh1_pair
  have hrep1 : a1 * g i0 + (b1 + 1) * g i1 = h := by
    have : (b1 + 1) * g i1 = b1 * g i1 + g i1 := by ring
    change a1 * g i0 + b1 * g i1 = h - g i1 at hab1
    omega
  have hout : ∃ v : Fin 6, v ∉ matchedPairK p ∧ IntMem H ((h : ℤ) - g v) := by
    obtain ⟨B, hB, hBne⟩ := hother
    obtain ⟨CB, hCB⟩ := mem_compPartition_iff.mp hB
    obtain ⟨CP, hCP⟩ := mem_compPartition_iff.mp hp_comp
    obtain ⟨v, hv_rep⟩ := CB.exists_rep
    have hvB : v.val ∈ B := by
      rw [← hCB, ← hv_rep]; exact mem_compVertices_of_reachable (SimpleGraph.Reachable.rfl (u := v))
    have hv_out : v.val ∉ matchedPairK p := by
      intro hvp
      have hv_cp : v.val ∈ compVertices g h CP := hCP.symm ▸ hvp
      classical
      simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv_cp
      obtain ⟨hvf, hmk⟩ := hv_cp
      have hv_eq : (⟨v.val, hvf⟩ : GeneratorGraph.Vertex g h) = v := Subtype.ext rfl
      rw [hv_eq] at hmk
      have hcb_eq : CB = CP := hv_rep.symm.trans hmk
      exact hBne (hCB.symm.trans ((congrArg (compVertices g h) hcb_eq).trans hCP))
    refine ⟨v.val, hv_out, ?_⟩
    rw [← hS.generates]
    exact mem_rosales_of_mem_compPartition hB hvB
  have hr0 := nowrap_pair (k := 3) hS p hno_cross hout (a0 + 1) b0 hrep0
  have hr1 := nowrap_pair (k := 3) hS p hno_cross hout a1 (b1 + 1) hrep1
  have heq01 := unwrapped_unique (k := 3) hS p ⟨hr0.1, hr0.2, hrep0⟩ ⟨hr1.1, hr1.2, hrep1⟩
  refine ⟨(a0 + 1, b0), ⟨⟨hr0.1, hr0.2, hrep0⟩, by omega, by omega⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨hrep', _, _⟩
  have huniq := unwrapped_unique (k := 3) hS p hrep' ⟨hr0.1, hr0.2, hrep0⟩
  exact Prod.ext huniq.1 huniq.2

/-! ### Corollary 2.3: Dual No-Wrap and At-Most-One `X`-Jump -/

private theorem mem_pairSubmonoid_unwrapped_or_wrapped {k : ℕ} (g : Fin (2 * k) → ℕ) (p : Fin k)
    {X : ℕ} (hX : X ∈ pairSubmonoid g p) :
    IsUnwrapped g p X ∨ IsWrapped g p X := by
  obtain ⟨a, b, hab⟩ := (mem_pairSubmonoid_iff g p).mp hX
  by_cases h1 : a < cLo g p ∧ b < cHi g p
  · exact Or.inl ⟨a, b, h1.1, h1.2, hab⟩
  · right
    by_cases ha : cLo g p ≤ a
    · refine ⟨(a - cLo g p) * g ⟨2 * p.val, by omega⟩ + b * g ⟨2 * p.val + 1, by omega⟩,
        (mem_pairSubmonoid_iff g p).mpr ⟨a - cLo g p, b, rfl⟩, ?_⟩
      have hmul : a * g ⟨2 * p.val, by omega⟩ =
          cLo g p * g ⟨2 * p.val, by omega⟩ + (a - cLo g p) * g ⟨2 * p.val, by omega⟩ := by
        have hsub : a = cLo g p + (a - cLo g p) := by omega
        conv_lhs => rw [hsub, add_mul]
      omega
    · have hb : cHi g p ≤ b := by omega
      refine ⟨a * g ⟨2 * p.val, by omega⟩ + (b - cHi g p) * g ⟨2 * p.val + 1, by omega⟩,
        (mem_pairSubmonoid_iff g p).mpr ⟨a, b - cHi g p, rfl⟩, ?_⟩
      have hmul1 : cLo g p * g ⟨2 * p.val, by omega⟩ = cHi g p * g ⟨2 * p.val + 1, by omega⟩ :=
        cLo_mul_eq_cHi_mul g p
      have hmul2 : b * g ⟨2 * p.val + 1, by omega⟩ =
          cHi g p * g ⟨2 * p.val + 1, by omega⟩ + (b - cHi g p) * g ⟨2 * p.val + 1, by omega⟩ := by
        have hsub : b = cHi g p + (b - cHi g p) := by omega
        conv_lhs => rw [hsub, add_mul]
      omega

private theorem wrapped_pair_crit {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (p : Fin 3) {X : ℕ}
    (_hX : X ∈ pairSubmonoid6 g p)
    (hno : ∀ j : Fin 6, j ∉ matchedPair p → ¬ IntMem H ((X : ℤ) - (g j : ℤ)))
    (hwr : IsWrapped6 g p X) :
    2 ≤ pairGcd6 g p ∧
    (∀ z : ℕ, pairGcd6 g p ∣ z → (z ∈ H ↔ z ∈ pairSubmonoid6 g p)) ∧
    ((pairGcd6 g p : ℤ) ∣ F) ∧
    ∃ u ∈ pairSubmonoid6 g p,
      (X : ℤ) = F + (g ⟨2 * p.val, by omega⟩ : ℤ) + (g ⟨2 * p.val + 1, by omega⟩ : ℤ) + u := by
  obtain ⟨u, hu, hXeq⟩ := hwr
  have hno_split : ∀ xr : ℕ,
      xr ∈ AddSubmonoid.closure (g '' {j : Fin 6 | j ∉ matchedPairK p}) →
      xr ≠ 0 → xr ≠ X → ¬ IntMem (pairSubmonoid6 g p) ((X : ℤ) - (xr : ℤ)) := by
    intro xr hxr hxr0 _ ⟨y, hy_pair, hyeq⟩
    obtain ⟨j, hj, hle, hm⟩ := exists_gen_of_mem_outside_closure (k := 3) hS p hxr (by omega)
    apply hno j hj
    refine ⟨y + (xr - g j), H.add_mem (pairSubmonoid_le_H (k := 3) hS p hy_pair) hm, ?_⟩
    omega
  obtain ⟨h1, h2, h3, h4⟩ := wrapped_isolated_structure (k := 3) hS p hu hXeq hno_split
  exact ⟨h1, h2, h3, u, hu, h4⟩

private theorem complement_unwrapped {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {p q r : Fin 3} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {h : ℕ} (hp_c : matchedPair p ∈ compPartition g h) (hq_c : matchedPair q ∈ compPartition g h) :
    ∃ x : ℕ, (x : ℤ) = F - (h : ℤ) + (g ⟨2 * p.val, by omega⟩ : ℤ) + (g ⟨2 * q.val + 1, by omega⟩ : ℤ) ∧
      IsUnwrapped6 g r x := by
  have hmp_ne : matchedPair p ≠ matchedPair q := by
    intro heq
    have hm : (⟨2 * p.val, by omega⟩ : Fin 6) ∈ matchedPair q :=
      heq ▸ (by simp [matchedPair, matchedPairK])
    simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm
    have := Fin.val_ne_of_ne hpq; omega
  let ip0 : Fin 6 := ⟨2 * p.val, by omega⟩
  let ip1 : Fin 6 := ⟨2 * p.val + 1, by omega⟩
  let iq0 : Fin 6 := ⟨2 * q.val, by omega⟩
  let iq1 : Fin 6 := ⟨2 * q.val + 1, by omega⟩
  have hno_pq : ¬ IntMem H ((h : ℤ) - g ip0 - g iq1) := by
    intro hmem
    have hne : ip0 ≠ iq1 := fun heq => by
      have h1 : (ip0 : ℕ) = (iq1 : ℕ) := congrArg Fin.val heq
      change 2 * p.val = 2 * q.val + 1 at h1; omega
    apply no_edge_between_distinct_comps hp_c hq_c hmp_ne
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    refine ⟨hne, ?_⟩
    rw [signedDivisorFace_pair_iff _ g h hne, hS.generates]; exact hmem
  have hW_H : IntMem H (F - (h : ℤ) + g ip0 + g iq1) := by
    have hc := hS.symmetric.complement_of_gap hno_pq
    have heq : F - ((h : ℤ) - g ip0 - g iq1) = F - (h : ℤ) + g ip0 + g iq1 := by ring
    rwa [heq] at hc
  obtain ⟨x, hxH, hxeq⟩ := hW_H
  have hno_out : ∀ j : Fin 6, j ∉ matchedPair r → ¬ IntMem H ((x : ℤ) - g j) := by
    intro j hj hmem
    have hj_pq : j = ip0 ∨ j = ip1 ∨ j = iq0 ∨ j = iq1 := by
      have hpq_v := Fin.val_ne_of_ne hpq
      have hpr_v := Fin.val_ne_of_ne hpr
      have hqr_v := Fin.val_ne_of_ne hqr
      have hjr : j.val ≠ 2 * r.val ∧ j.val ≠ 2 * r.val + 1 := by
        simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hj
        push Not at hj
        exact ⟨fun heq => hj.1 (Fin.ext heq), fun heq => hj.2 (Fin.ext heq)⟩
      have hj6 := j.isLt; have hp3 := p.isLt; have hq3 := q.isLt; have hr3 := r.isLt
      have hdiv : j.val / 2 = p.val ∨ j.val / 2 = q.val := by omega
      rcases hdiv with h1 | h2
      · by_cases hm : j.val % 2 = 0
        · left; exact Fin.ext (show j.val = 2 * p.val by omega)
        · right; left; exact Fin.ext (show j.val = 2 * p.val + 1 by omega)
      · by_cases hm : j.val % 2 = 0
        · right; right; left; exact Fin.ext (show j.val = 2 * q.val by omega)
        · right; right; right; exact Fin.ext (show j.val = 2 * q.val + 1 by omega)
    have hstep_p : g ip1 = g ip0 + δ := hS.step p
    have hstep_q : g iq1 = g iq0 + δ := hS.step q
    have hsym_j : ¬ IntMem H (F - ((x : ℤ) - g j)) := (hS.symmetric _).mp hmem
    apply hsym_j
    rcases hj_pq with rfl | rfl | rfl | rfl
    · have heq : F - ((x : ℤ) - g ip0) = (h : ℤ) - g iq1 := by omega
      rw [heq, ← hS.generates]
      exact mem_rosales_of_mem_compPartition hq_c (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · have heq : F - ((x : ℤ) - g ip1) = (h : ℤ) - g iq0 := by omega
      rw [heq, ← hS.generates]
      exact mem_rosales_of_mem_compPartition hq_c (Finset.mem_insert_self _ _)
    · have heq : F - ((x : ℤ) - g iq0) = (h : ℤ) - g ip1 := by omega
      rw [heq, ← hS.generates]
      exact mem_rosales_of_mem_compPartition hp_c (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · have heq : F - ((x : ℤ) - g iq1) = (h : ℤ) - g ip0 := by omega
      rw [heq, ← hS.generates]
      exact mem_rosales_of_mem_compPartition hp_c (Finset.mem_insert_self _ _)
  have hx_pair : x ∈ pairSubmonoid6 g r :=
    mem_pairSubmonoid_of_excludes_outside (k := 3) hS r hxH hno_out
  refine ⟨x, hxeq, ?_⟩
  rcases mem_pairSubmonoid_unwrapped_or_wrapped (k := 3) g r hx_pair with hunw | hwr
  · exact hunw
  · exfalso
    obtain ⟨_, _, _, u, hu, hXeq⟩ := wrapped_pair_crit hS r hx_pair hno_out hwr
    obtain ⟨⟨a, b⟩, ⟨⟨_, _, hab⟩, ha1, hb1⟩, _⟩ :=
      pair_component_rep hS p hp_c ⟨matchedPair q, hq_c, hmp_ne.symm⟩
    have hu_H : u ∈ H := pairSubmonoid_le_H (k := 3) hS r hu
    have hgiq1 : g iq1 = (a - 1) * g ip0 + b * g ip1 +
        g ⟨2 * r.val, by omega⟩ + g ⟨2 * r.val + 1, by omega⟩ + u := by
      have h1 : a * g ip0 = (a - 1) * g ip0 + g ip0 := by
        have ha' : a = (a - 1) + 1 := by omega
        conv_lhs => rw [ha', add_mul, one_mul]
      change a * g ip0 + b * g ip1 = h at hab
      omega
    have hat := hS.gen_atom iq1
    have hmemL : (a - 1) * g ip0 + b * g ip1 ∈ H :=
      H.add_mem (H.nsmul_mem (hS.gen_mem ip0) _) (H.nsmul_mem (hS.gen_mem ip1) _)
    have hmemR : g ⟨2 * r.val, by omega⟩ + g ⟨2 * r.val + 1, by omega⟩ + u ∈ H :=
      H.add_mem (H.add_mem (hS.gen_mem _) (hS.gen_mem _)) hu_H
    rcases hat.2.2 _ hmemL _ hmemR (by omega) with hL0 | hR0
    · have : 0 < b * g ip1 := Nat.mul_pos (by omega) (hS.gen_pos ip1); omega
    · have := hS.gen_pos ⟨2 * r.val, by omega⟩; omega

theorem corollary_2_3_nowrap_x_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
    (∀ X : ℕ, X ∈ pairSubmonoid6 g 1 →
      (∀ j : Fin 6, j ≠ 2 → j ≠ 3 → ¬ IntMem H ((X : ℤ) - (g j : ℤ))) →
      IsWrapped6 g 1 X →
      2 ≤ pairGcd6 g 1 ∧
      (∀ z : ℕ, pairGcd6 g 1 ∣ z → (z ∈ H ↔ z ∈ pairSubmonoid6 g 1)) ∧
      ((pairGcd6 g 1 : ℤ) ∣ F) ∧
      ∃ u ∈ pairSubmonoid6 g 1, (X : ℤ) = F + g 2 + g 3 + u) ∧
    (∀ h ∈ B0145 g,
      (∃! p : ℕ × ℕ, IsUnwrappedRep6 g 0 h p.1 p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2) ∧
      (∃! q : ℕ × ℕ, IsUnwrappedRep6 g 2 h q.1 q.2 ∧ 1 ≤ q.1 ∧ 1 ≤ q.2) ∧
      (∃ x : ℕ, (x : ℤ) = W05 g F h ∧ ∃! r : ℕ × ℕ, IsUnwrappedRep6 g 1 x r.1 r.2)) ∧
    (∀ h₁ K : ℕ, IsContiguousWalk (B0145 g) δ h₁ K →
      (∀ r₁ r₂ : ℕ, HasXJumpAt g F δ h₁ K r₁ → HasXJumpAt g F δ h₁ K r₂ → r₁ = r₂) ∧
      ∀ r : ℕ, 1 ≤ r → r < K → ¬ HasXJumpAt g F δ h₁ K r →
        ∀ γ₁ η₁ γ₂ η₂ x₁ x₂ : ℕ,
          (x₁ : ℤ) = W05 g F (h₁ + (r - 1) * δ) → IsUnwrappedRep6 g 1 x₁ γ₁ η₁ →
          (x₂ : ℤ) = W05 g F (h₁ + r * δ) → IsUnwrappedRep6 g 1 x₂ γ₂ η₂ →
          γ₂ = γ₁ + 1 ∧ η₁ = η₂ + 1) ∧
    (∀ h ∈ B123 g,
      (∃ x : ℕ, (x : ℤ) = W03 g F h ∧ IsUnwrapped6 g 2 x) ∧
      (∃ x : ℕ, (x : ℤ) = W05 g F h ∧ IsUnwrapped6 g 1 x) ∧
      (∃ x : ℕ, (x : ℤ) = W25 g F h ∧ IsUnwrapped6 g 0 x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX hno hwr
    have hno' : ∀ j : Fin 6, j ∉ matchedPair 1 → ¬ IntMem H ((X : ℤ) - g j) := by
      intro j hj
      apply hno j
      · intro h2; exact hj (by rw [h2]; simp [matchedPair, matchedPairK])
      · intro h3; exact hj (by rw [h3]; simp [matchedPair, matchedPairK])
    exact wrapped_pair_crit hS 1 hX hno' hwr
  · intro h hh
    have hp0 : matchedPair 0 ∈ compPartition g h := by rw [hh]; simp
    have hp2 : matchedPair 2 ∈ compPartition g h := by rw [hh]; simp
    have h02 : matchedPair 0 ≠ matchedPair 2 := by decide
    refine ⟨pair_component_rep hS 0 hp0 ⟨matchedPair 2, hp2, h02.symm⟩,
            pair_component_rep hS 2 hp2 ⟨matchedPair 0, hp0, h02⟩, ?_⟩
    obtain ⟨x, hx, γ, η, hrep⟩ := complement_unwrapped hS (p := 0) (q := 2) (r := 1)
      (by decide) (by decide) (by decide) hp0 hp2
    refine ⟨x, hx, (γ, η), hrep, fun ⟨γ', η'⟩ hrep' => ?_⟩
    have hu := unwrapped_unique (k := 3) hS 1 hrep' hrep
    exact Prod.ext hu.1 hu.2
  · intro h₁ K hwalk
    constructor
    · intro r₁ r₂ hj1 hj2
      have hW_eq : W05 g F (h₁ + (r₁ - 1) * δ) = W05 g F (h₁ + (r₂ - 1) * δ) :=
        hj1.2.2.1.trans hj2.2.2.1.symm
      simp only [W05] at hW_eq
      have hmul : (r₁ - 1) * δ = (r₂ - 1) * δ := by omega
      have hsub : r₁ - 1 = r₂ - 1 := Nat.eq_of_mul_eq_mul_right hS.hδ hmul
      have := hj1.1; have := hj2.1; omega
    · intro r hr1 hrK hnoj γ₁ η₁ γ₂ η₂ x₁ x₂ hx1 hrep1 hx2 hrep2
      have hstep1 : g 3 = g 2 + δ := hS.step 1
      have hdiff : (x₁ : ℤ) - (x₂ : ℤ) = (δ : ℤ) := by
        rw [hx1, hx2]; simp only [W05]
        have hr_eq : r * δ = (r - 1) * δ + δ := by
          have : r = (r - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
      by_cases hη1 : 1 ≤ η₁
      · have hrep_next : (γ₁ + 1) * g 2 + (η₁ - 1) * g 3 = x₂ := by
          have h1 : γ₁ * g 2 + η₁ * g 3 = x₁ := hrep1.2.2
          have h2 : η₁ * g 3 = (η₁ - 1) * g 3 + g 3 := by
            have : η₁ = (η₁ - 1) + 1 := by omega
            conv_lhs => rw [this, add_mul, one_mul]
          have h3 : (γ₁ + 1) * g 2 = γ₁ * g 2 + g 2 := by ring
          omega
        have hlt_γ : γ₁ + 1 < cLo6 g 1 := by
          by_contra hge
          have hγ1_lt : γ₁ < cLo6 g 1 := hrep1.1
          have heq_c : γ₁ + 1 = cLo6 g 1 := by omega
          have hmul_c : cLo6 g 1 * g 2 = cHi6 g 1 * g 3 := cLo_mul_eq_cHi_mul (k := 3) g 1
          have hx2_eq : x₂ = (cHi6 g 1 + (η₁ - 1)) * g 3 := by
            rw [← hrep_next, heq_c, hmul_c]; ring
          have hγ2_lt : γ₂ < cLo6 g 1 := hrep2.1
          have hη2_lt : η₂ < cHi6 g 1 := hrep2.2.1
          have h2 : γ₂ * g 2 + η₂ * g 3 = x₂ := hrep2.2.2
          have hΓ := pairGcd_pos hS 1
          have hm2 : cHi6 g 1 * pairGcd6 g 1 = g 2 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
          have hm3 : cLo6 g 1 * pairGcd6 g 1 = g 3 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
          have heq_cop : γ₂ * cHi6 g 1 + η₂ * cLo6 g 1 = (cHi6 g 1 + (η₁ - 1)) * cLo6 g 1 := by
            have : (γ₂ * cHi6 g 1 + η₂ * cLo6 g 1) * pairGcd6 g 1 =
                ((cHi6 g 1 + (η₁ - 1)) * cLo6 g 1) * pairGcd6 g 1 := by
              calc _ = γ₂ * (cHi6 g 1 * pairGcd6 g 1) + η₂ * (cLo6 g 1 * pairGcd6 g 1) := by ring
                _ = γ₂ * g 2 + η₂ * g 3 := by rw [hm2, hm3]
                _ = x₂ := h2
                _ = (cHi6 g 1 + (η₁ - 1)) * g 3 := hx2_eq
                _ = (cHi6 g 1 + (η₁ - 1)) * (cLo6 g 1 * pairGcd6 g 1) := by rw [hm3]
                _ = _ := by ring
            exact Nat.eq_of_mul_eq_mul_right hΓ this
          have hdvd_cLo : cLo6 g 1 ∣ γ₂ * cHi6 g 1 :=
            ⟨cHi6 g 1 + (η₁ - 1) - η₂, by
              have hadd : cHi6 g 1 + (η₁ - 1) = η₂ + (cHi6 g 1 + (η₁ - 1) - η₂) := by omega
              have : (cHi6 g 1 + (η₁ - 1)) * cLo6 g 1 =
                  η₂ * cLo6 g 1 + (cHi6 g 1 + (η₁ - 1) - η₂) * cLo6 g 1 := by
                conv_lhs => rw [hadd, add_mul]
              linarith⟩
          have hdvd_γ2 : cLo6 g 1 ∣ γ₂ := (cHi_coprime_cLo hS 1).symm.dvd_of_dvd_mul_right hdvd_cLo
          have hγ2_0 : γ₂ = 0 := by
            obtain ⟨t, ht⟩ := hdvd_γ2
            have ht0 : t = 0 := by nlinarith only [ht, hγ2_lt]
            simp [ht, ht0]
          have hcLo_pos : 0 < cLo6 g 1 := by have := cHi_pos hS 1; have := cHi_lt_cLo hS 1; omega
          rw [hγ2_0, zero_mul, zero_add] at heq_cop
          have : η₂ = cHi6 g 1 + (η₁ - 1) := Nat.eq_of_mul_eq_mul_right hcLo_pos heq_cop
          omega
        have hu := unwrapped_unique (k := 3) hS 1 hrep2 ⟨hlt_γ, by have := hrep1.2.1; omega, hrep_next⟩
        exact ⟨hu.1, by omega⟩
      · exfalso
        have hη1_0 : η₁ = 0 := by omega
        have h1 : γ₁ * g 2 = x₁ := by
          have := hrep1.2.2; rw [hη1_0, zero_mul, add_zero] at this; exact this
        have h2 : γ₂ * g 2 + η₂ * g 3 = x₂ := hrep2.2.2
        have hrel : (γ₁ + 1) * g 2 = γ₂ * g 2 + (η₂ + 1) * g 3 := by
          have : (γ₁ + 1) * g 2 = γ₁ * g 2 + g 2 := by ring
          have : (η₂ + 1) * g 3 = η₂ * g 3 + g 3 := by ring
          omega
        have hγ2_le : γ₂ ≤ γ₁ + 1 := by
          have hg2 := hS.gen_pos 2; have hg3 := hS.gen_pos 3; nlinarith only [hrel, hg2, hg3]
        have hΓ := pairGcd_pos hS 1
        have hm2 : cHi6 g 1 * pairGcd6 g 1 = g 2 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
        have hm3 : cLo6 g 1 * pairGcd6 g 1 = g 3 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
        have hcop_eq : (γ₁ + 1 - γ₂) * cHi6 g 1 = (η₂ + 1) * cLo6 g 1 := by
          have hsub : (γ₁ + 1 - γ₂) * g 2 = (η₂ + 1) * g 3 := by
            have hadd : γ₁ + 1 = γ₂ + (γ₁ + 1 - γ₂) := by omega
            have : (γ₁ + 1) * g 2 = γ₂ * g 2 + (γ₁ + 1 - γ₂) * g 2 := by
              conv_lhs => rw [hadd, add_mul]
            omega
          have hmul : ((γ₁ + 1 - γ₂) * cHi6 g 1) * pairGcd6 g 1 = ((η₂ + 1) * cLo6 g 1) * pairGcd6 g 1 := by
            calc _ = (γ₁ + 1 - γ₂) * (cHi6 g 1 * pairGcd6 g 1) := by ring
              _ = (γ₁ + 1 - γ₂) * g 2 := by rw [hm2]
              _ = (η₂ + 1) * g 3 := hsub
              _ = (η₂ + 1) * (cLo6 g 1 * pairGcd6 g 1) := by rw [hm3]
              _ = _ := by ring
          exact Nat.eq_of_mul_eq_mul_right hΓ hmul
        have hdvd1 : cHi6 g 1 ∣ η₂ + 1 :=
          (cHi_coprime_cLo hS 1).dvd_of_dvd_mul_right ⟨γ₁ + 1 - γ₂, by linarith only [hcop_eq]⟩
        have hη2_lt : η₂ < cHi6 g 1 := hrep2.2.1
        have hη2_eq : η₂ + 1 = cHi6 g 1 := le_antisymm (by omega) (Nat.le_of_dvd (by omega) hdvd1)
        have hcHi_pos : 0 < cHi6 g 1 := cHi_pos hS 1
        have hγ_diff : γ₁ + 1 - γ₂ = cLo6 g 1 :=
          Nat.eq_of_mul_eq_mul_right hcHi_pos (by rw [hcop_eq, hη2_eq, mul_comm])
        have hγ1_lt : γ₁ < cLo6 g 1 := hrep1.1
        have hγ1_eq : γ₁ = cLo6 g 1 - 1 := by omega
        have hγ2_eq : γ₂ = 0 := by omega
        apply hnoj
        refine ⟨hr1, hrK, ?_, ?_⟩
        · rw [← hx1, ← h1, hγ1_eq]
        · rw [← hx2, ← h2, hγ2_eq, zero_mul, zero_add]
          have : η₂ = cHi6 g 1 - 1 := by omega
          rw [this]
  · intro h hh
    have hp0 : matchedPair 0 ∈ compPartition g h := by rw [hh]; simp
    have hp1 : matchedPair 1 ∈ compPartition g h := by rw [hh]; simp
    have hp2 : matchedPair 2 ∈ compPartition g h := by rw [hh]; simp
    exact ⟨complement_unwrapped hS (p := 0) (q := 1) (r := 2) (by decide) (by decide) (by decide) hp0 hp1,
           complement_unwrapped hS (p := 0) (q := 2) (r := 1) (by decide) (by decide) (by decide) hp0 hp2,
           complement_unwrapped hS (p := 1) (q := 2) (r := 0) (by decide) (by decide) (by decide) hp1 hp2⟩

private theorem pair_cap_implies_F_eq_Ftilde {k : ℕ} {H : AddSubmonoid ℕ}
    {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) (p : Fin k)
    (hcap : ∀ z : ℕ, pairGcd g p ∣ z → (z ∈ H ↔ z ∈ pairSubmonoid g p)) :
    2 ≤ pairGcd g p ∧ ((pairGcd g p : ℤ) ∣ F) ∧
      F = (cLo g p * g ⟨2 * p.val, by omega⟩ : ℕ) -
          (g ⟨2 * p.val, by omega⟩ : ℤ) - (g ⟨2 * p.val + 1, by omega⟩ : ℤ) := by
  let i0 : Fin (2 * k) := ⟨2 * p.val, by omega⟩
  let i1 : Fin (2 * k) := ⟨2 * p.val + 1, by omega⟩
  let Γ := pairGcd g p
  have hΓ_dvd_i0 : Γ ∣ g i0 := Nat.gcd_dvd_left _ _
  have hΓ_dvd_i1 : Γ ∣ g i1 := Nat.gcd_dvd_right _ _
  have hΓ_dvd_δ : Γ ∣ δ := by
    have h := pairGcd_eq_gcd_delta hS p
    change Γ = Nat.gcd (g i0) δ at h
    rw [h]; exact Nat.gcd_dvd_right _ _
  have hpair_sub_H : pairSubmonoid g p ≤ H := pairSubmonoid_le_H hS p
  have hpair_dvd : ∀ y ∈ pairSubmonoid g p, Γ ∣ y := by
    intro y hy
    obtain ⟨a, b, rfl⟩ := (mem_pairSubmonoid_iff g p).mp hy
    exact dvd_add (dvd_mul_of_dvd_right hΓ_dvd_i0 a) (dvd_mul_of_dvd_right hΓ_dvd_i1 b)
  have hΓ_ge2 : 2 ≤ Γ := by
    by_contra hlt
    have hΓpos : 0 < Γ := pairGcd_pos hS p
    have hΓ1 : Γ = 1 := by omega
    have hq : ∃ q : Fin k, q ≠ p := by
      have hk := hS.hk
      by_cases hp0 : p.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have h1 : (1 : ℕ) = p.val := congrArg Fin.val h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have h1 : (0 : ℕ) = p.val := congrArg Fin.val h; omega⟩
    obtain ⟨q, hqp⟩ := hq
    let j : Fin (2 * k) := ⟨2 * q.val, by omega⟩
    have hj_mem : g j ∈ pairSubmonoid g p :=
      (hcap (g j) (by change Γ ∣ g j; rw [hΓ1]; exact one_dvd _)).mp (hS.gen_mem j)
    obtain ⟨a, b, hab⟩ := (mem_pairSubmonoid_iff g p).mp hj_mem
    have hnot_other := hS.gen_not_mem_others j
    apply hnot_other
    rw [← hab]
    have hqp_val : q.val ≠ p.val := Fin.val_ne_of_ne hqp
    have hne0 : i0 ≠ j := fun h => hqp_val (by have h1 : (i0 : ℕ) = (j : ℕ) := congrArg Fin.val h; change 2 * p.val = 2 * q.val at h1; omega)
    have hne1 : i1 ≠ j := fun h => hqp_val (by have h1 : (i1 : ℕ) = (j : ℕ) := congrArg Fin.val h; change 2 * p.val + 1 = 2 * q.val at h1; omega)
    have hm0 : g i0 ∈ AddSubmonoid.closure (g '' {t : Fin (2 * k) | t ≠ j}) :=
      AddSubmonoid.subset_closure ⟨i0, hne0, rfl⟩
    have hm1 : g i1 ∈ AddSubmonoid.closure (g '' {t : Fin (2 * k) | t ≠ j}) :=
      AddSubmonoid.subset_closure ⟨i1, hne1, rfl⟩
    exact AddSubmonoid.add_mem _ (AddSubmonoid.nsmul_mem _ hm0 a) (AddSubmonoid.nsmul_mem _ hm1 b)
  let Ftilde : ℤ := (cLo g p * g i0 : ℕ) - (g i0 : ℤ) - (g i1 : ℤ)
  have hFtilde_dvd : (Γ : ℤ) ∣ Ftilde := by
    refine dvd_sub (dvd_sub ?_ (by exact_mod_cast hΓ_dvd_i0)) (by exact_mod_cast hΓ_dvd_i1)
    exact_mod_cast dvd_mul_of_dvd_right hΓ_dvd_i0 (cLo g p)
  have hFtilde_not_pair : ¬ IntMem (pairSubmonoid g p) Ftilde := by
    have h0 : IntMem (pairSubmonoid g p) 0 := ⟨0, AddSubmonoid.zero_mem _, rfl⟩
    exact (sylvester_pair_symm hS p hFtilde_dvd).mpr (by
      have heq : ((cLo g p * g i0 : ℕ) : ℤ) - (g i0 : ℤ) - (g i1 : ℤ) - Ftilde = 0 := by
        simp [Ftilde]
      rw [heq]; exact h0)
  have hFtilde_not_H : ¬ IntMem H Ftilde := by
    rintro ⟨n, hn, hne⟩
    have hnΓ : Γ ∣ n := by
      have : (Γ : ℤ) ∣ (n : ℤ) := hne ▸ hFtilde_dvd
      exact_mod_cast this
    exact hFtilde_not_pair ⟨n, (hcap n hnΓ).mp hn, hne⟩
  have hΓ_dvd_F : (Γ : ℤ) ∣ F := by
    by_contra hndvd
    have hcoset : ∀ z : ℤ, (Γ : ℤ) ∣ (F - z) →
        (IntMem H z ↔ IntMem (pairSubmonoid g p) (z - (F - Ftilde))) := by
      intro z hdz
      have hiff1 : IntMem H z ↔ ¬ IntMem H (F - z) := hS.symmetric z
      have hiff2 : IntMem H (F - z) ↔ IntMem (pairSubmonoid g p) (F - z) := by
        constructor
        · rintro ⟨m, hm, hme⟩
          have hmΓ : Γ ∣ m := by exact_mod_cast (hme ▸ hdz)
          exact ⟨m, (hcap m hmΓ).mp hm, hme⟩
        · rintro ⟨m, hm, hme⟩
          exact ⟨m, hpair_sub_H hm, hme⟩
      rw [hiff1, hiff2, sylvester_pair_symm hS p hdz]
      have heq : ((cLo g p * g i0 : ℕ) : ℤ) - (g i0 : ℤ) - (g i1 : ℤ) - (F - z) =
          z - (F - Ftilde) := by simp [Ftilde]; ring
      rw [heq]
    have hymin_dvd : (Γ : ℤ) ∣ (F - (F - Ftilde)) := by simpa using hFtilde_dvd
    have hymin_H : IntMem H (F - Ftilde) := by
      apply (hcoset (F - Ftilde) hymin_dvd).mpr
      rw [sub_self]
      exact ⟨0, AddSubmonoid.zero_mem _, rfl⟩
    obtain ⟨ymin, hymin_mem, hymin_eq⟩ := hymin_H
    have hymin_not_pair : ymin ∉ pairSubmonoid g p := by
      intro hp_mem
      have h1 : (Γ : ℤ) ∣ (ymin : ℤ) := by exact_mod_cast hpair_dvd ymin hp_mem
      have h2 : (Γ : ℤ) ∣ F := by
        have : F = (ymin : ℤ) + Ftilde := by linarith
        rw [this]; exact dvd_add h1 hFtilde_dvd
      exact hndvd h2
    obtain ⟨xp, xr, hxp, hxr, hy_decomp⟩ := decomp_pair_outside hS p hymin_mem
    have hxr_pos : 0 < xr := by
      by_contra h0
      have hz : xr = 0 := by omega
      rw [hz, add_zero] at hy_decomp
      exact hymin_not_pair (hy_decomp ▸ hxp)
    obtain ⟨j, _, hgj_le, hsub_xr⟩ := exists_gen_of_mem_outside_closure hS p hxr hxr_pos
    have hsub_H : ymin - g j ∈ H := by
      have : ymin - g j = xp + (xr - g j) := by omega
      rw [this]; exact H.add_mem (hpair_sub_H hxp) hsub_xr
    let q : Fin k := ⟨j.val / 2, by omega⟩
    let jq0 : Fin (2 * k) := ⟨2 * q.val, by omega⟩
    let jq1 : Fin (2 * k) := ⟨2 * q.val + 1, by omega⟩
    have hstep_q : g jq1 = g jq0 + δ := hS.step q
    by_cases hodd : j.val % 2 = 1
    · have hj_eq : j = jq1 := Fin.ext (by dsimp [q, jq1]; omega)
      have hgj_eq : g j = g jq0 + δ := by rw [congrArg g hj_eq, hstep_q]
      have hy_minus_δ : IntMem H ((ymin : ℤ) - (δ : ℤ)) := by
        rw [intMem_sub_nat]
        refine ⟨by omega, ?_⟩
        have heq : ymin - δ = (ymin - g j) + g jq0 := by omega
        rw [heq]; exact H.add_mem hsub_H (hS.gen_mem jq0)
      have hdvd_m : (Γ : ℤ) ∣ (F - ((ymin : ℤ) - (δ : ℤ))) := by
        have : F - ((ymin : ℤ) - (δ : ℤ)) = Ftilde + (δ : ℤ) := by linarith
        rw [this]; exact dvd_add hFtilde_dvd (by exact_mod_cast hΓ_dvd_δ)
      have hpair_m := (hcoset ((ymin : ℤ) - (δ : ℤ)) hdvd_m).mp hy_minus_δ
      have hneg := intMem_nonneg hpair_m
      have hδ := hS.hδ
      omega
    · have hj_eq : j = jq0 := Fin.ext (by dsimp [q, jq0]; omega)
      have hgj_eq : g jq1 = g j + δ := by rw [hstep_q, congrArg g hj_eq]
      have hy_plus_δ : IntMem H ((ymin : ℤ) + (δ : ℤ)) := by
        refine ⟨ymin + δ, ?_, by push_cast; ring⟩
        have heq : ymin + δ = (ymin - g j) + g jq1 := by omega
        rw [heq]; exact H.add_mem hsub_H (hS.gen_mem jq1)
      have hdvd_p : (Γ : ℤ) ∣ (F - ((ymin : ℤ) + (δ : ℤ))) := by
        have : F - ((ymin : ℤ) + (δ : ℤ)) = Ftilde - (δ : ℤ) := by linarith
        rw [this]; exact dvd_sub hFtilde_dvd (by exact_mod_cast hΓ_dvd_δ)
      have hpair_p := (hcoset ((ymin : ℤ) + (δ : ℤ)) hdvd_p).mp hy_plus_δ
      have hδ_pair : IntMem (pairSubmonoid g p) (δ : ℤ) := by
        have heq : ((ymin : ℤ) + (δ : ℤ)) - (F - Ftilde) = (δ : ℤ) := by linarith
        rwa [heq] at hpair_p
      exact hS.delta_not_mem (hpair_sub_H (intMem_natCast_iff.mp hδ_pair))
  have hF_eq : F = Ftilde := by
    have hle1 : Ftilde ≤ F := hS.symmetric.greatest_gap.2 hFtilde_not_H
    have hF_not_pair : ¬ IntMem (pairSubmonoid g p) F := fun hF =>
      hS.symmetric.greatest_gap.1 (by obtain ⟨m, hm, hme⟩ := hF; exact ⟨m, hpair_sub_H hm, hme⟩)
    have hdiff_mem := (sylvester_pair_symm hS p hΓ_dvd_F).mp hF_not_pair
    have hle2 : 0 ≤ Ftilde - F := by
      have := intMem_nonneg hdiff_mem
      simpa [Ftilde] using this
    omega
  exact ⟨hΓ_ge2, hΓ_dvd_F, hF_eq⟩

/-- Full Corollary 2.3 (dual no-wrap and jump-free `X`-shift). -/
theorem corollary_2_3_nowrap_x_full_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
    (∀ X : ℕ, X ∈ pairSubmonoid6 g 1 →
      (∀ j : Fin 6, j ≠ 2 → j ≠ 3 → ¬ IntMem H ((X : ℤ) - (g j : ℤ))) →
      ∀ m ∈ pairSubmonoid6 g 1, m ≠ 0 →
        (X : ℤ) = (cLo6 g 1 * g 2 : ℤ) - (g 2 : ℤ) - (g 3 : ℤ) + (m : ℤ) →
        2 ≤ pairGcd6 g 1 ∧
        (∀ z : ℕ, pairGcd6 g 1 ∣ z → (z ∈ H ↔ z ∈ pairSubmonoid6 g 1)) ∧
        ((pairGcd6 g 1 : ℤ) ∣ F) ∧
        (X : ℤ) = F + (m : ℤ)) ∧
    (∀ h ∈ B0145 g,
      (∃! p : ℕ × ℕ, IsUnwrappedRep6 g 0 h p.1 p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2) ∧
      (∃! q : ℕ × ℕ, IsUnwrappedRep6 g 2 h q.1 q.2 ∧ 1 ≤ q.1 ∧ 1 ≤ q.2) ∧
      (∃ x : ℕ, (x : ℤ) = W05 g F h ∧
        (∃! r : ℕ × ℕ, IsUnwrappedRep6 g 1 x r.1 r.2) ∧
        (∀ γ η : ℕ, IsUnwrappedRep6 g 1 x γ η → γ + 2 ≤ cLo6 g 1 ∧ η + 2 ≤ cHi6 g 1))) ∧
    (∀ h₁ K : ℕ, IsContiguousWalk (B0145 g) δ h₁ K →
      IsJumpFree g F δ h₁ K ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ K →
        ∀ x₁ γ₁ η₁ xr γr ηr : ℕ,
          (x₁ : ℤ) = W05 g F h₁ → IsUnwrappedRep6 g 1 x₁ γ₁ η₁ →
          (xr : ℤ) = W05 g F (h₁ + (r - 1) * δ) → IsUnwrappedRep6 g 1 xr γr ηr →
          γr = γ₁ + (r - 1) ∧ ηr + (r - 1) = η₁) ∧
    (∀ h ∈ B123 g,
      (∃ x : ℕ, (x : ℤ) = W03 g F h ∧ IsUnwrapped6 g 2 x) ∧
      (∃ x : ℕ, (x : ℤ) = W05 g F h ∧ IsUnwrapped6 g 1 x) ∧
      (∃ x : ℕ, (x : ℤ) = W25 g F h ∧ IsUnwrapped6 g 0 x)) := by
  have hbase : ∀ X : ℕ, X ∈ pairSubmonoid6 g 1 →
      (∀ j : Fin 6, j ≠ 2 → j ≠ 3 → ¬ IntMem H ((X : ℤ) - (g j : ℤ))) →
      ∀ m ∈ pairSubmonoid6 g 1, m ≠ 0 →
        (X : ℤ) = (cLo6 g 1 * g 2 : ℤ) - (g 2 : ℤ) - (g 3 : ℤ) + (m : ℤ) →
        2 ≤ pairGcd6 g 1 ∧
        (∀ z : ℕ, pairGcd6 g 1 ∣ z → (z ∈ H ↔ z ∈ pairSubmonoid6 g 1)) ∧
        ((pairGcd6 g 1 : ℤ) ∣ F) ∧
        (X : ℤ) = F + (m : ℤ) := by
    intro X _ hno m hm _ hXeq
    have hcap : ∀ z : ℕ, pairGcd6 g 1 ∣ z → (z ∈ H ↔ z ∈ pairSubmonoid6 g 1) := by
      intro z hzΓ
      refine ⟨fun hzH => ?_, fun hzP => pairSubmonoid_le_H (k := 3) hS 1 hzP⟩
      by_contra hznot
      have hsym := (sylvester_pair_symm (k := 3) hS 1 (by exact_mod_cast hzΓ : (pairGcd6 g 1 : ℤ) ∣ (z : ℤ))).mp
        (fun h => hznot (intMem_natCast_iff.mp h))
      obtain ⟨v, hv, hveq⟩ := hsym
      obtain ⟨xp, xr, hxp, hxr, hz_dec⟩ := decomp_pair_outside (k := 3) hS 1 hzH
      have hxr_pos : 0 < xr := by
        by_contra h0
        have : xr = 0 := by omega
        rw [this, add_zero] at hz_dec
        exact hznot (hz_dec ▸ hxp)
      obtain ⟨j, hj_out, hgj_le, hsub_xr⟩ := exists_gen_of_mem_outside_closure (k := 3) hS 1 hxr hxr_pos
      have hj2 : j ≠ 2 := fun h => hj_out (by rw [h]; simp [matchedPairK])
      have hj3 : j ≠ 3 := fun h => hj_out (by rw [h]; simp [matchedPairK])
      apply hno j hj2 hj3
      refine ⟨xp + (xr - g j) + v + m,
        H.add_mem (H.add_mem (H.add_mem (pairSubmonoid_le_H (k := 3) hS 1 hxp) hsub_xr)
          (pairSubmonoid_le_H (k := 3) hS 1 hv)) (pairSubmonoid_le_H (k := 3) hS 1 hm), ?_⟩
      change (v : ℤ) = (cLo6 g 1 * g 2 : ℕ) - (g 2 : ℤ) - (g 3 : ℤ) - (z : ℤ) at hveq
      push_cast at hXeq hveq ⊢
      omega
    obtain ⟨hΓ2, hΓF, hFeq⟩ := pair_cap_implies_F_eq_Ftilde (k := 3) hS 1 hcap
    refine ⟨hΓ2, hcap, hΓF, ?_⟩
    change F = (cLo6 g 1 * g 2 : ℕ) - (g 2 : ℤ) - (g 3 : ℤ) at hFeq
    push_cast at hFeq hXeq ⊢
    linarith
  have hcor := corollary_2_3_nowrap_x_proved hS
  have hstrict : ∀ h ∈ B0145 g, ∀ x γ η : ℕ,
      (x : ℤ) = W05 g F h → IsUnwrappedRep6 g 1 x γ η →
      γ + 2 ≤ cLo6 g 1 ∧ η + 2 ≤ cHi6 g 1 := by
    intro h hh x γ η hx hrep
    have hp0 : matchedPair 0 ∈ compPartition g h := by rw [hh]; simp
    have hp2 : matchedPair 2 ∈ compPartition g h := by rw [hh]; simp
    have hno_out : ∀ j : Fin 6, j ≠ 2 → j ≠ 3 → ¬ IntMem H ((x : ℤ) - (g j : ℤ)) := by
      intro j hj2 hj3 hmem
      have hsym_j : ¬ IntMem H (F - ((x : ℤ) - g j)) := (hS.symmetric _).mp hmem
      apply hsym_j
      have hstep0 : g 1 = g 0 + δ := hS.step 0
      have hstep2 : g 5 = g 4 + δ := hS.step 2
      fin_cases j
      · change IntMem H (F - ((x : ℤ) - g 0))
        have : F - ((x : ℤ) - g 0) = (h : ℤ) - g 5 := by simp only [W05] at hx; omega
        rw [this, ← hS.generates]; exact mem_rosales_of_mem_compPartition hp2 (by decide)
      · change IntMem H (F - ((x : ℤ) - g 1))
        have : F - ((x : ℤ) - g 1) = (h : ℤ) - g 4 := by simp only [W05] at hx; omega
        rw [this, ← hS.generates]; exact mem_rosales_of_mem_compPartition hp2 (by decide)
      · exact absurd rfl hj2
      · exact absurd rfl hj3
      · change IntMem H (F - ((x : ℤ) - g 4))
        have : F - ((x : ℤ) - g 4) = (h : ℤ) - g 1 := by simp only [W05] at hx; omega
        rw [this, ← hS.generates]; exact mem_rosales_of_mem_compPartition hp0 (by decide)
      · change IntMem H (F - ((x : ℤ) - g 5))
        have : F - ((x : ℤ) - g 5) = (h : ℤ) - g 0 := by simp only [W05] at hx; omega
        rw [this, ← hS.generates]; exact mem_rosales_of_mem_compPartition hp0 (by decide)
    have hx_pair : x ∈ pairSubmonoid6 g 1 := (mem_pairSubmonoid_iff (k := 3) g 1).mpr ⟨γ, η, hrep.2.2⟩
    have hno_m : ∀ m ∈ pairSubmonoid6 g 1, m ≠ 0 →
        (x : ℤ) ≠ (cLo6 g 1 * g 2 : ℤ) - (g 2 : ℤ) - (g 3 : ℤ) + (m : ℤ) := by
      intro m hm hm0 hxeq
      obtain ⟨_, _, _, hFm⟩ := hbase x hx_pair hno_out m hm hm0 hxeq
      have hh5 : IntMem H ((h : ℤ) - g 5) :=
        hS.generates ▸ mem_rosales_of_mem_compPartition hp2 (by decide)
      obtain ⟨r, hrH, hreq⟩ := hh5
      have hrpos : 0 < r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        have hh_g5 : h = g 5 := by omega
        have hh0 : IntMem H ((h : ℤ) - g 0) := hS.generates ▸ mem_rosales_of_mem_compPartition hp0 (by decide)
        obtain ⟨t, htH, hteq⟩ := hh0
        rcases (hS.gen_atom 5).2.2 (g 0) (hS.gen_mem 0) t htH (by omega) with h00 | ht0
        · have := hS.gen_pos 0; omega
        · have : g 5 = g 0 := by omega
          exact absurd (hS.injective this) (by decide)
      have hg0_eq : g 0 = r + m := by simp only [W05] at hx; omega
      rcases (hS.gen_atom 0).2.2 r hrH m (pairSubmonoid_le_H (k := 3) hS 1 hm) hg0_eq with h00 | hm0'
      · omega
      · exact hm0 hm0'
    have hγ_lt : γ < cLo6 g 1 := hrep.1
    have hη_lt : η < cHi6 g 1 := hrep.2.1
    have hmul : cLo6 g 1 * g 2 = cHi6 g 1 * g 3 := cLo_mul_eq_cHi_mul (k := 3) g 1
    have hγ_ne : γ ≠ cLo6 g 1 - 1 := by
      intro hEq
      have hm_mem : (η + 1) * g 3 ∈ pairSubmonoid6 g 1 :=
        (mem_pairSubmonoid_iff (k := 3) g 1).mpr ⟨0, η + 1, by simp⟩
      have hm_ne : (η + 1) * g 3 ≠ 0 := Nat.mul_ne_zero (by omega) (Nat.ne_of_gt (hS.gen_pos 3))
      apply hno_m _ hm_mem hm_ne
      have h1 : (cLo6 g 1 - 1) * g 2 + η * g 3 = x := by rw [← hEq]; exact hrep.2.2
      have h2 : (cLo6 g 1 - 1) * g 2 + g 2 = cLo6 g 1 * g 2 := by
        have hc := cHi_lt_cLo (k := 3) hS 1
        have : cLo6 g 1 = (cLo6 g 1 - 1) + 1 := by omega
        conv_rhs => rw [this, add_mul, one_mul]
      have h3 : (η + 1) * g 3 = η * g 3 + g 3 := by ring
      have h1z : (((cLo6 g 1 - 1) * g 2 : ℕ) : ℤ) + ((η * g 3 : ℕ) : ℤ) = (x : ℤ) := by exact_mod_cast h1
      have h2z : (((cLo6 g 1 - 1) * g 2 : ℕ) : ℤ) + (g 2 : ℤ) = ((cLo6 g 1 * g 2 : ℕ) : ℤ) := by exact_mod_cast h2
      have h3z : (((η + 1) * g 3 : ℕ) : ℤ) = ((η * g 3 : ℕ) : ℤ) + (g 3 : ℤ) := by exact_mod_cast h3
      push_cast at h1z h2z h3z ⊢
      linarith only [h1z, h2z, h3z]
    have hη_ne : η ≠ cHi6 g 1 - 1 := by
      intro hEq
      have hm_mem : (γ + 1) * g 2 ∈ pairSubmonoid6 g 1 :=
        (mem_pairSubmonoid_iff (k := 3) g 1).mpr ⟨γ + 1, 0, by simp⟩
      have hm_ne : (γ + 1) * g 2 ≠ 0 := Nat.mul_ne_zero (by omega) (Nat.ne_of_gt (hS.gen_pos 2))
      apply hno_m _ hm_mem hm_ne
      have h1 : γ * g 2 + (cHi6 g 1 - 1) * g 3 = x := by rw [← hEq]; exact hrep.2.2
      have h2 : (cHi6 g 1 - 1) * g 3 + g 3 = cHi6 g 1 * g 3 := by
        have hc := cHi_pos (k := 3) hS 1
        have : cHi6 g 1 = (cHi6 g 1 - 1) + 1 := by omega
        conv_rhs => rw [this, add_mul, one_mul]
      have h3 : (γ + 1) * g 2 = γ * g 2 + g 2 := by ring
      have h1z : ((γ * g 2 : ℕ) : ℤ) + (((cHi6 g 1 - 1) * g 3 : ℕ) : ℤ) = (x : ℤ) := by exact_mod_cast h1
      have h2z : (((cHi6 g 1 - 1) * g 3 : ℕ) : ℤ) + (g 3 : ℤ) = ((cHi6 g 1 * g 3 : ℕ) : ℤ) := by exact_mod_cast h2
      have h3z : (((γ + 1) * g 2 : ℕ) : ℤ) = ((γ * g 2 : ℕ) : ℤ) + (g 2 : ℤ) := by exact_mod_cast h3
      have hmz : ((cLo6 g 1 * g 2 : ℕ) : ℤ) = ((cHi6 g 1 * g 3 : ℕ) : ℤ) := by exact_mod_cast hmul
      push_cast at h1z h2z h3z hmz ⊢
      linarith only [h1z, h2z, h3z, hmz]
    omega
  refine ⟨hbase, ?_, ?_, hcor.2.2.2⟩
  · intro h hh
    obtain ⟨hp0, hp2, x, hx, huniq⟩ := hcor.2.1 h hh
    exact ⟨hp0, hp2, x, hx, huniq, fun γ η hrep => hstrict h hh x γ η hx hrep⟩
  · intro h₁ K hwalk
    have hjf : IsJumpFree g F δ h₁ K := by
      rintro ⟨r, hj⟩
      have hmem : h₁ + (r - 1) * δ ∈ B0145 g := hwalk.2 (r - 1) (by have := hj.1; have := hj.2.1; omega)
      have hc : cHi6 g 1 < cLo6 g 1 := cHi_lt_cLo (k := 3) hS 1
      have hc0 : 0 < cHi6 g 1 := cHi_pos (k := 3) hS 1
      have hrep : IsUnwrappedRep6 g 1 ((cLo6 g 1 - 1) * g 2) (cLo6 g 1 - 1) 0 :=
        ⟨by change cLo6 g 1 - 1 < cLo6 g 1; omega, hc0, by simp⟩
      have hs := hstrict _ hmem _ _ _ hj.2.2.1.symm hrep
      omega
    refine ⟨hjf, fun r hr1 hrK => ?_⟩
    induction r with
    | zero => omega
    | succ k ih =>
      intro x₁ γ₁ η₁ xr γr ηr hx1 hrep1 hxr hrepr
      by_cases hk0 : k = 0
      · subst hk0
        simp only [zero_add, Nat.sub_self, zero_mul, add_zero] at hxr
        have hx_eq : xr = x₁ := by exact_mod_cast hxr.trans hx1.symm
        subst hx_eq
        have hu := unwrapped_unique (k := 3) hS 1 hrepr hrep1
        omega
      · have hk1 : 1 ≤ k := by omega
        have hkK : k < K := by omega
        have hmem_k : h₁ + (k - 1) * δ ∈ B0145 g := hwalk.2 (k - 1) (by omega)
        obtain ⟨_, _, xk, hxk, ⟨γk, ηk⟩, hrepk, _⟩ := hcor.2.1 _ hmem_k
        have hprev := ih hk1 (by omega) x₁ γ₁ η₁ xk γk ηk hx1 hrep1 hxk hrepk
        have hstep := (hcor.2.2.1 h₁ K hwalk).2 k hk1 hkK (fun hj => hjf ⟨k, hj⟩) γk ηk γr ηr xk xr hxk hrepk
          (by simpa using hxr) hrepr
        omega

end BresinskyB.Proofs
