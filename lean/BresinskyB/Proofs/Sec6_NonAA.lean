/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import BresinskyB.Proofs.Sec2_BoxDual
import all Bresinsky.GeneratorGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Section 6: Walk Rigidity and Non-AA Walk Closure (`C`, `BA`/`AB`, `BB`)

Proves Lemma 6.1 (`lem:6axis`), Proposition 6.2 (`prop:c_kill`), Lemma 6.3
(`lem:bot_compare`), the universal upper bound of Proposition 6.4
(`prop:ba_sharp`, `K ≤ 3`), and the universal upper bound of Proposition 6.5
(`prop:bb_sharp`, `K ≤ 2`).
-/

@[expose] public section

namespace BresinskyB.Proofs.Sec6

open Bresinsky BresinskyB BresinskyB.Proofs

/-! ### Shared helpers for `B0145` walks, `{0,1} ↔ {4,5}` symmetry, and `X` complements -/

private theorem g_step0 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) : g 1 = g 0 + δ := hS.step 0

private theorem g_step1 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) : g 3 = g 2 + δ := hS.step 1

private theorem g_step2 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) : g 5 = g 4 + δ := hS.step 2

private theorem linComb_mem {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (x0 x1 x2 x3 x4 x5 : ℕ) :
    x0 * g 0 + x1 * g 1 + x2 * g 2 + x3 * g 3 + x4 * g 4 + x5 * g 5 ∈ H :=
  H.add_mem (H.add_mem (H.add_mem (H.add_mem (H.add_mem
    (H.nsmul_mem (hS.gen_mem 0) x0) (H.nsmul_mem (hS.gen_mem 1) x1))
    (H.nsmul_mem (hS.gen_mem 2) x2)) (H.nsmul_mem (hS.gen_mem 3) x3))
    (H.nsmul_mem (hS.gen_mem 4) x4)) (H.nsmul_mem (hS.gen_mem 5) x5)

private theorem pair_lin_mem {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (u v : Fin 6) (a b : ℕ) :
    a * g u + b * g v ∈ H :=
  H.add_mem (H.nsmul_mem (hS.gen_mem u) a) (H.nsmul_mem (hS.gen_mem v) b)

private theorem weightedDegree_fin6 (g : Fin 6 → ℕ) (x : Fin 6 → ℕ) :
    weightedDegree g x =
      x 0 * g 0 + x 1 * g 1 + x 2 * g 2 + x 3 * g 3 + x 4 * g 4 + x 5 * g 5 := by
  unfold weightedDegree
  rw [Fin.sum_univ_six]

private theorem mem_H_weightedDegree {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {m : ℕ} (hm : m ∈ H) :
    ∃ x : Fin 6 → ℕ, weightedDegree g x = m := by
  rw [← hS.generates] at hm
  exact (mem_closure_iff_weightedDegree g).mp hm

private theorem cLo_cHi_dvd_of_mul_eq {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (i : Fin 3) {p q : ℤ}
    (hEq : p * (g ⟨2 * i.val, by omega⟩ : ℤ) = q * (g ⟨2 * i.val + 1, by omega⟩ : ℤ)) :
    ∃ t : ℤ, p = t * (cLo6 g i : ℤ) ∧ q = t * (cHi6 g i : ℤ) := by
  have hgcd_pos : 0 < pairGcd6 g i := pairGcd_pos (k := 3) hS i
  have h0 : g ⟨2 * i.val, by omega⟩ = pairGcd6 g i * cHi6 g i := by
    have hdiv : pairGcd6 g i ∣ g ⟨2 * i.val, by omega⟩ := Nat.gcd_dvd_left _ _
    exact (Nat.mul_div_cancel' hdiv).symm
  have h1 : g ⟨2 * i.val + 1, by omega⟩ = pairGcd6 g i * cLo6 g i := by
    have hdiv : pairGcd6 g i ∣ g ⟨2 * i.val + 1, by omega⟩ := Nat.gcd_dvd_right _ _
    exact (Nat.mul_div_cancel' hdiv).symm
  have hred : p * (cHi6 g i : ℤ) = q * (cLo6 g i : ℤ) := by
    have hEq' : (pairGcd6 g i : ℤ) * (p * (cHi6 g i : ℤ)) =
        (pairGcd6 g i : ℤ) * (q * (cLo6 g i : ℤ)) := by
      have h0z : (g ⟨2 * i.val, by omega⟩ : ℤ) = (pairGcd6 g i : ℤ) * (cHi6 g i : ℤ) := by
        exact_mod_cast h0
      have h1z : (g ⟨2 * i.val + 1, by omega⟩ : ℤ) = (pairGcd6 g i : ℤ) * (cLo6 g i : ℤ) := by
        exact_mod_cast h1
      rw [h0z, h1z] at hEq; linarith only [hEq]
    exact mul_left_cancel₀ (by positivity) hEq'
  have hcop : IsCoprime (cLo6 g i : ℤ) (cHi6 g i : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr (cHi_coprime_cLo (k := 3) hS i)).symm
  have hdvd : (cLo6 g i : ℤ) ∣ p := by
    apply hcop.dvd_of_dvd_mul_right
    exact ⟨q, by linarith only [hred]⟩
  obtain ⟨t, ht⟩ := hdvd
  refine ⟨t, by linarith only [ht], ?_⟩
  have hclo_pos : (0 : ℤ) < (cLo6 g i : ℤ) := by
    have h1 := cHi_pos (k := 3) hS i
    have h2 := cHi_lt_cLo (k := 3) hS i
    change (0 : ℤ) < (cLo g i : ℤ); omega
  have hq : (cLo6 g i : ℤ) * q = (cLo6 g i : ℤ) * (t * (cHi6 g i : ℤ)) := by
    rw [ht] at hred; linarith only [hred]
  exact mul_left_cancel₀ (ne_of_gt hclo_pos) hq

private theorem nowrap_pair_int {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (p : Fin 3) {h : ℕ}
    (hno_cross : ∀ u ∈ matchedPairK (k := 3) p, ∀ v : Fin 6, v ∉ matchedPairK (k := 3) p →
      ¬ IntMem H ((h : ℤ) - g u - g v))
    (hout : ∃ v : Fin 6, v ∉ matchedPairK (k := 3) p ∧ IntMem H ((h : ℤ) - g v))
    (a b : ℕ) (hab : a * g ⟨2 * p.val, by omega⟩ + b * g ⟨2 * p.val + 1, by omega⟩ = h) :
    a < cLo6 g p ∧ b < cHi6 g p :=
  nowrap_pair (k := 3) hS p (fun u hu v hv ⟨hne, hf⟩ =>
    hno_cross u hu v hv (by rwa [signedDivisorFace_pair_iff _ g h hne, hS.generates] at hf))
    hout a b hab

/-- Structural consequences of `h ∈ B0145 g`. -/
private theorem B0145_spec {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hh : h ∈ B0145 g) :
    h ∈ H ∧
    IntMem H ((h : ℤ) - g 0) ∧ IntMem H ((h : ℤ) - g 1) ∧
    IntMem H ((h : ℤ) - g 4) ∧ IntMem H ((h : ℤ) - g 5) ∧
    ¬ IntMem H ((h : ℤ) - g 2) ∧ ¬ IntMem H ((h : ℤ) - g 3) ∧
    (∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair 2, ¬ IntMem H ((h : ℤ) - g u - g v)) := by
  have hp0 : matchedPair 0 ∈ compPartition g h := by rw [hh]; simp
  have hp2 : matchedPair 2 ∈ compPartition g h := by rw [hh]; simp
  have hv0 : IntMem H ((h : ℤ) - g 0) := by
    rw [← hS.generates]; exact mem_rosales_of_mem_compPartition hp0 (by decide)
  have hv1 : IntMem H ((h : ℤ) - g 1) := by
    rw [← hS.generates]; exact mem_rosales_of_mem_compPartition hp0 (by decide)
  have hv4 : IntMem H ((h : ℤ) - g 4) := by
    rw [← hS.generates]; exact mem_rosales_of_mem_compPartition hp2 (by decide)
  have hv5 : IntMem H ((h : ℤ) - g 5) := by
    rw [← hS.generates]; exact mem_rosales_of_mem_compPartition hp2 (by decide)
  have hh_mem : h ∈ H := by
    obtain ⟨m, hm, hmeq⟩ := hv0
    have : h = m + g 0 := by omega
    rw [this]; exact H.add_mem hm (hS.gen_mem 0)
  have hno2 : ¬ IntMem H ((h : ℤ) - g 2) := by
    rw [← hS.generates]
    apply not_mem_rosales_of_not_in_compPartition
    intro A hA
    rw [show compPartition g h = {matchedPair 0, matchedPair 2} from hh] at hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl <;> decide
  have hno3 : ¬ IntMem H ((h : ℤ) - g 3) := by
    rw [← hS.generates]
    apply not_mem_rosales_of_not_in_compPartition
    intro A hA
    rw [show compPartition g h = {matchedPair 0, matchedPair 2} from hh] at hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl <;> decide
  have hnc : ∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair 2, ¬ IntMem H ((h : ℤ) - g u - g v) := by
    intro u hu v hv hm
    have hne : u ≠ v := by
      simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
    apply no_edge_between_distinct_comps hp0 hp2 (by decide) hu hv
    refine ⟨hne, ?_⟩
    rw [signedDivisorFace_pair_iff _ g h hne, hS.generates]
    exact hm
  exact ⟨hh_mem, hv0, hv1, hv4, hv5, hno2, hno3, hnc⟩

/-- Unwrapped representations on pairs `0` and `2` (both `≥ 1`) and complement `W05` on pair `1`. -/
private theorem B0145_reps {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hh : h ∈ B0145 g) :
    (∃ a b : ℕ, IsUnwrappedRep6 g 0 h a b ∧ 1 ≤ a ∧ 1 ≤ b) ∧
    (∃ c d : ℕ, IsUnwrappedRep6 g 2 h c d ∧ 1 ≤ c ∧ 1 ≤ d) ∧
    (∃ x γ η : ℕ, (x : ℤ) = W05 g F h ∧ IsUnwrappedRep6 g 1 x γ η) := by
  obtain ⟨⟨⟨a, b⟩, hab, _⟩, ⟨⟨c, d⟩, hcd, _⟩, ⟨x, hx, ⟨γ, η⟩, hγη, _⟩⟩ :=
    (corollary_2_3_nowrap_x_proved hS).2.1 h hh
  exact ⟨⟨a, b, hab⟩, ⟨c, d, hcd⟩, ⟨x, γ, η, hx, hγη⟩⟩

/-- Every unwrapped representation of `h ∈ B0145 g` on pair `0` or `2` has both coefficients `≥ 1`. -/
private theorem B0145_rep_pos {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hh : h ∈ B0145 g) :
    (∀ a b, IsUnwrappedRep6 g 0 h a b → 1 ≤ a ∧ 1 ≤ b) ∧
    (∀ c d, IsUnwrappedRep6 g 2 h c d → 1 ≤ c ∧ 1 ≤ d) := by
  obtain ⟨⟨a₀, b₀, hr0, ha0, hb0⟩, ⟨c₀, d₀, hr2, hc0, hd0⟩, _⟩ := B0145_reps hS hh
  refine ⟨fun a b hr => ?_, fun c d hr => ?_⟩
  · have hu := unwrapped_unique (k := 3) hS 0 hr hr0; omega
  · have hu := unwrapped_unique (k := 3) hS 2 hr hr2; omega

/-- Every `X(h) = W05(h)` for `h ∈ B0145 g` excludes generators `g 0, g 1, g 4, g 5`. -/
private theorem X_excludes_outside {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h x : ℕ} (hh : h ∈ B0145 g)
    (hx : (x : ℤ) = W05 g F h) :
    ¬ IntMem H ((x : ℤ) - g 0) ∧ ¬ IntMem H ((x : ℤ) - g 1) ∧
    ¬ IntMem H ((x : ℤ) - g 4) ∧ ¬ IntMem H ((x : ℤ) - g 5) := by
  obtain ⟨_, hv0, hv1, hv4, hv5, _, _, _⟩ := B0145_spec hS hh
  have hs0 : (g 1 : ℤ) = (g 0 : ℤ) + δ := by exact_mod_cast g_step0 hS
  have hs2 : (g 5 : ℤ) = (g 4 : ℤ) + δ := by exact_mod_cast g_step2 hS
  refine ⟨fun hm => (hS.symmetric _).mp hm ?_, fun hm => (hS.symmetric _).mp hm ?_,
          fun hm => (hS.symmetric _).mp hm ?_, fun hm => (hS.symmetric _).mp hm ?_⟩
  · convert hv5 using 1; rw [hx]; unfold W05; ring
  · convert hv4 using 1; rw [hx]; unfold W05; linarith only [hs0, hs2]
  · convert hv1 using 1; rw [hx]; unfold W05; linarith only [hs0, hs2]
  · convert hv0 using 1; rw [hx]; unfold W05; ring

/-- Linear shift along a contiguous walk in `B0145 g` on both pair `0` and pair `2`. -/
private theorem walk_linear_shift {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h₁ K : ℕ}
    (hwalk : IsContiguousWalk (B0145 g) δ h₁ K)
    {a₁ b₁ c₁ d₁ : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁)
    (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁) :
    ∀ r < K, ∀ ar br cr dr : ℕ,
      IsUnwrappedRep6 g 0 (h₁ + r * δ) ar br →
      IsUnwrappedRep6 g 2 (h₁ + r * δ) cr dr →
      ar + r = a₁ ∧ br = b₁ + r ∧ cr + r = c₁ ∧ dr = d₁ + r := by
  intro r hr
  induction r with
  | zero =>
    intro ar br cr dr hr0 hr2
    simp only [zero_mul, add_zero] at hr0 hr2
    have u0 := unwrapped_unique (k := 3) hS 0 hr0 hrep1_0
    have u2 := unwrapped_unique (k := 3) hS 2 hr2 hrep1_2
    omega
  | succ r ih =>
    intro ar1 br1 cr1 dr1 hr0' hr2'
    have hprev := hwalk.2 r (by omega)
    have hcurr := hwalk.2 (r + 1) hr
    obtain ⟨ar, br, hr0, har1, hbr1⟩ := (B0145_reps hS hprev).1
    obtain ⟨cr, dr, hr2, hcr1, hdr1⟩ := (B0145_reps hS hprev).2.1
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega) ar br cr dr hr0 hr2
    have hs0 := g_step0 hS
    have hs2 := g_step2 hS
    obtain ⟨_, hv0, hv1, hv4, hv5, hno2, hno3, hnc⟩ := B0145_spec hS hcurr
    -- Pair 0: `(ar - 1) g 0 + (br + 1) g 1 = h₁ + (r + 1) * δ`
    have hstep0 : (ar - 1) * g 0 + (br + 1) * g 1 = h₁ + (r + 1) * δ := by
      have e0 : ar * g 0 + br * g 1 = h₁ + r * δ := hr0.2.2
      have hsub : ar * g 0 = (ar - 1) * g 0 + g 0 := by
        have : ar = (ar - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      linarith only [e0, hsub, hs0]
    have hnc0 : ∀ u ∈ matchedPairK (k := 3) 0, ∀ v : Fin 6, v ∉ matchedPairK (k := 3) 0 →
        ¬ IntMem H (((h₁ + (r + 1) * δ : ℕ) : ℤ) - g u - g v) := by
      intro u hu v hv hm
      have hv_cases : v = 2 ∨ v = 3 ∨ v ∈ matchedPair 2 := by
        fin_cases v <;> simp [matchedPair, matchedPairK] at hv ⊢
      rcases hv_cases with rfl | rfl | hv2
      · apply hno2; obtain ⟨m, hmH, hmeq⟩ := hm
        exact ⟨m + g u, H.add_mem hmH (hS.gen_mem u), by omega⟩
      · apply hno3; obtain ⟨m, hmH, hmeq⟩ := hm
        exact ⟨m + g u, H.add_mem hmH (hS.gen_mem u), by omega⟩
      · exact hnc u hu v hv2 hm
    have hnw0 := nowrap_pair_int hS 0 hnc0 ⟨4, by decide, hv4⟩ (ar - 1) (br + 1) hstep0
    have u0 := unwrapped_unique (k := 3) hS 0 hr0' ⟨hnw0.1, hnw0.2, hstep0⟩
    -- Pair 2: `(cr - 1) g 4 + (dr + 1) g 5 = h₁ + (r + 1) * δ`
    have hstep2 : (cr - 1) * g 4 + (dr + 1) * g 5 = h₁ + (r + 1) * δ := by
      have e2 : cr * g 4 + dr * g 5 = h₁ + r * δ := hr2.2.2
      have hsub : cr * g 4 = (cr - 1) * g 4 + g 4 := by
        have : cr = (cr - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      linarith only [e2, hsub, hs2]
    have hnc2 : ∀ u ∈ matchedPairK (k := 3) 2, ∀ v : Fin 6, v ∉ matchedPairK (k := 3) 2 →
        ¬ IntMem H (((h₁ + (r + 1) * δ : ℕ) : ℤ) - g u - g v) := by
      intro u hu v hv hm
      have hv_cases : v = 2 ∨ v = 3 ∨ v ∈ matchedPair 0 := by
        fin_cases v <;> simp [matchedPair, matchedPairK] at hv ⊢
      rcases hv_cases with rfl | rfl | hv0'
      · apply hno2; obtain ⟨m, hmH, hmeq⟩ := hm
        exact ⟨m + g u, H.add_mem hmH (hS.gen_mem u), by omega⟩
      · apply hno3; obtain ⟨m, hmH, hmeq⟩ := hm
        exact ⟨m + g u, H.add_mem hmH (hS.gen_mem u), by omega⟩
      · apply hnc v hv0' u hu; convert hm using 1; ring
    have hnw2 := nowrap_pair_int hS 2 hnc2 ⟨0, by decide, hv0⟩ (cr - 1) (dr + 1) hstep2
    have u2 := unwrapped_unique (k := 3) hS 2 hr2' ⟨hnw2.1, hnw2.2, hstep2⟩
    omega

/-- Linear shift of `X_r = γ_r g 2 + η_r g 3` along a jump-free segment `[r₁, r₂]`. -/
private theorem X_segment_linear {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h₁ K : ℕ}
    (hwalk : IsContiguousWalk (B0145 g) δ h₁ K)
    {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (hr₂ : r₂ < K)
    (hnoj : ∀ r₀, r₁ < r₀ → r₀ ≤ r₂ → ¬ HasXJumpAt g F δ h₁ K r₀)
    {xr1 γr1 ηr1 xr2 γr2 ηr2 : ℕ}
    (hxr1 : (xr1 : ℤ) = W05 g F (h₁ + r₁ * δ)) (hrep1 : IsUnwrappedRep6 g 1 xr1 γr1 ηr1)
    (hxr2 : (xr2 : ℤ) = W05 g F (h₁ + r₂ * δ)) (hrep2 : IsUnwrappedRep6 g 1 xr2 γr2 ηr2) :
    γr2 = γr1 + (r₂ - r₁) ∧ ηr1 = ηr2 + (r₂ - r₁) := by
  induction r₂ generalizing xr2 γr2 ηr2 with
  | zero =>
    have hr10 : r₁ = 0 := by omega
    subst hr10
    have hxe : xr2 = xr1 := by omega
    subst hxe
    have hu := unwrapped_unique (k := 3) hS 1 hrep2 hrep1
    omega
  | succ r ih =>
    by_cases heq : r₁ = r + 1
    · subst heq
      have hxe : xr2 = xr1 := by omega
      subst hxe
      have hu := unwrapped_unique (k := 3) hS 1 hrep2 hrep1
      omega
    · have hprev := hwalk.2 r (by omega)
      obtain ⟨xr, γr, ηr, hxr, hrepr⟩ := (B0145_reps hS hprev).2.2
      have hih := ih (by omega) (by omega) (fun r0 h1 h2 => hnoj r0 h1 (by omega)) hxr hrepr
      have hstep := ((corollary_2_3_nowrap_x_proved hS).2.2.1 h₁ K hwalk).2 (r + 1)
        (by omega) hr₂ (hnoj (r + 1) (by omega) le_rfl) γr ηr γr2 ηr2 xr xr2 hxr hrepr hxr2 hrep2
      omega

/-- Basics at `h₀ = h₁ - δ` for a walk in `B0145 g`. -/
private theorem B0145_h0_basics {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h₁ a₁ b₁ c₁ d₁ : ℕ}
    (hh1 : h₁ ∈ B0145 g)
    (hrep0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hrep2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁) :
    δ ≤ h₁ ∧
    (a₁ + 1) * g 0 + (b₁ - 1) * g 1 = h₁ - δ ∧
    (c₁ + 1) * g 4 + (d₁ - 1) * g 5 = h₁ - δ ∧
    h₁ - δ ∈ H ∧
    ¬ IntMem H ((h₁ : ℤ) - δ - g 2) ∧
    ¬ IntMem H ((h₁ : ℤ) - δ - g 0 - g 5) ∧
    ¬ IntMem H ((h₁ : ℤ) - δ - g 1 - g 4) := by
  obtain ⟨ha1, hb1⟩ := (B0145_rep_pos hS hh1).1 a₁ b₁ hrep0
  obtain ⟨hc1, hd1⟩ := (B0145_rep_pos hS hh1).2 c₁ d₁ hrep2
  obtain ⟨_, _, _, _, _, _, hno3, hnc⟩ := B0145_spec hS hh1
  have hs0 := g_step0 hS; have hs1 := g_step1 hS; have hs2 := g_step2 hS
  have he0 : a₁ * g 0 + b₁ * g 1 = h₁ := hrep0.2.2
  have he2 : c₁ * g 4 + d₁ * g 5 = h₁ := hrep2.2.2
  have hδle : δ ≤ h₁ := by
    have : g 1 ≤ b₁ * g 1 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h0_eq0 : (a₁ + 1) * g 0 + (b₁ - 1) * g 1 = h₁ - δ := by
    have hb : b₁ * g 1 = (b₁ - 1) * g 1 + g 1 := by
      have : b₁ = (b₁ - 1) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    have hexp : (a₁ + 1) * g 0 = a₁ * g 0 + g 0 := by ring
    omega
  have h0_eq2 : (c₁ + 1) * g 4 + (d₁ - 1) * g 5 = h₁ - δ := by
    have hd : d₁ * g 5 = (d₁ - 1) * g 5 + g 5 := by
      have : d₁ = (d₁ - 1) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    have hexp : (c₁ + 1) * g 4 = c₁ * g 4 + g 4 := by ring
    omega
  refine ⟨hδle, h0_eq0, h0_eq2, ?_, ?_, ?_, ?_⟩
  · rw [← h0_eq0]; exact pair_lin_mem hS 0 1 _ _
  · intro hm; apply hno3; convert hm using 1; omega
  · intro hm; apply hnc 1 (by decide) 5 (by decide); convert hm using 1; omega
  · intro hm; apply hnc 1 (by decide) 5 (by decide); convert hm using 1; omega

/-- Basics at `h_{K+1} = h₁ + K * δ` for a walk in `B0145 g`. -/
private theorem B0145_hK1_basics {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h₁ K aK bK cK dK : ℕ} (hK1 : 1 ≤ K)
    (hhK : h₁ + (K - 1) * δ ∈ B0145 g)
    (hrep0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrep2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK) :
    (aK - 1) * g 0 + (bK + 1) * g 1 = h₁ + K * δ ∧
    (cK - 1) * g 4 + (dK + 1) * g 5 = h₁ + K * δ ∧
    h₁ + K * δ ∈ H ∧
    ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 3) ∧
    ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 0 - g 5) ∧
    ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 1 - g 4) := by
  obtain ⟨haK, hbK⟩ := (B0145_rep_pos hS hhK).1 aK bK hrep0
  obtain ⟨hcK, hdK⟩ := (B0145_rep_pos hS hhK).2 cK dK hrep2
  obtain ⟨_, _, _, _, _, hno2, _, hnc⟩ := B0145_spec hS hhK
  have hs0 := g_step0 hS; have hs1 := g_step1 hS; have hs2 := g_step2 hS
  have he0 : aK * g 0 + bK * g 1 = h₁ + (K - 1) * δ := hrep0.2.2
  have he2 : cK * g 4 + dK * g 5 = h₁ + (K - 1) * δ := hrep2.2.2
  have hKstep : (K - 1) * δ + δ = K * δ := by
    have : K = (K - 1) + 1 := by omega
    conv_rhs => rw [this, add_mul, one_mul]
  have hK1_eq0 : (aK - 1) * g 0 + (bK + 1) * g 1 = h₁ + K * δ := by
    have ha : aK * g 0 = (aK - 1) * g 0 + g 0 := by
      have : aK = (aK - 1) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    linarith only [he0, ha, hs0, hKstep]
  have hK1_eq2 : (cK - 1) * g 4 + (dK + 1) * g 5 = h₁ + K * δ := by
    have hc : cK * g 4 = (cK - 1) * g 4 + g 4 := by
      have : cK = (cK - 1) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    linarith only [he2, hc, hs2, hKstep]
  refine ⟨hK1_eq0, hK1_eq2, ?_, ?_, ?_, ?_⟩
  · rw [← hK1_eq0]; exact pair_lin_mem hS 0 1 _ _
  · intro hm; apply hno2; convert hm using 1; push_cast; omega
  · intro hm; apply hnc 0 (by decide) 4 (by decide); convert hm using 1; push_cast; omega
  · intro hm; apply hnc 0 (by decide) 4 (by decide); convert hm using 1; push_cast; omega

/-- Helper: decomposing `h ∈ H` excludes `g j` iff `j` never appears in any factorization,
and for `m ∈ H` with a factorization `weightedDegree g x = m`, removing `g j` when `x j ≥ 1`. -/
private theorem sub_gen_of_weightedDegree_pos {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {m : ℕ} {x : Fin 6 → ℕ} (hx : weightedDegree g x = m)
    {j : Fin 6} (hj : 1 ≤ x j) : IntMem H ((m : ℤ) - g j) := by
  let y : Fin 6 → ℕ := fun t => if t = j then x t - 1 else x t
  have hy : weightedDegree g y + g j = m := by
    rw [← hx]
    have e1 : weightedDegree g x = ∑ t ∈ Finset.univ.erase j, x t * g t + x j * g j := by
      rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_comm]
    have e2 : weightedDegree g y = ∑ t ∈ Finset.univ.erase j, x t * g t + (x j - 1) * g j := by
      rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_comm]
      congr 1
      · apply Finset.sum_congr rfl; intro t ht; simp [y, Finset.ne_of_mem_erase ht]
      · simp [y]
    rw [e1, e2]
    have hsub : (x j - 1) * g j + g j = x j * g j := by
      have : x j = (x j - 1) + 1 := by omega
      conv_rhs => rw [this, add_mul, one_mul]
    omega
  refine ⟨weightedDegree g y, ?_, by omega⟩
  rw [← hS.generates]; exact (mem_closure_iff_weightedDegree g).mpr ⟨y, rfl⟩

/-! ### Lemma 6.1: Six-Axis Membership and Herzog Barriers -/

set_option maxHeartbeats 600000 in
/-- Lemma 6.1 (`lem:6axis`): Six-Axis Membership and Herzog Barriers for any
contiguous two-pair walk `h₁, ..., h_K` (`K ≥ 2`) in `B0145 g`. -/
theorem lemma_6_1_6axis_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h₁ K : ℕ} (hK : 2 ≤ K)
    (hwalk : IsContiguousWalk (B0145 g) δ h₁ K)
    {a₁ b₁ c₁ d₁ aK bK cK dK x₁ γ₁ η₁ xK γK ηK : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁)
    (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK)
    (hx1 : (x₁ : ℤ) = W05 g F h₁) (hrepX1 : IsUnwrappedRep6 g 1 x₁ γ₁ η₁)
    (hxK : (xK : ℤ) = W05 g F (h₁ + (K - 1) * δ)) (hrepXK : IsUnwrappedRep6 g 1 xK γK ηK) :
    (K + 1 ≤ cHi6 g 0 ∧ K + 1 ≤ cHi6 g 1 ∧ K + 1 ≤ cHi6 g 2) ∧
    (bK + 1 ≤ minMult3 (gUp g) 0 ∧ dK + 1 ≤ minMult3 (gUp g) 2 ∧
     a₁ + 1 ≤ minMult3 (gDn g) 0 ∧ c₁ + 1 ≤ minMult3 (gDn g) 2 ∧
     η₁ + 1 ≤ minMult3 (gUp g) 1 ∧
     (∀ r : Fin 3 → ℕ, IsHerzogRel3 (gUp g) 1 r →
       η₁ + min γ₁ (r 0 + r 2) + 1 ≤ minMult3 (gUp g) 1) ∧
     (∀ r' : Fin 3 → ℕ, IsHerzogRel3 (gDn g) 1 r' →
       γK + min ηK (r' 0 + r' 2) + 1 ≤ minMult3 (gDn g) 1)) ∧
    ((![bK - 1, 0, 0] ∈ D_UP g F δ ∧ ![0, 0, dK - 1] ∈ D_UP g F δ ∧
      ![a₁ - 1, 0, 0] ∈ D_DN g F δ ∧ ![0, 0, c₁ - 1] ∈ D_DN g F δ) ∧
     (∀ r₁ r₂ : ℕ, r₁ < r₂ → r₂ < K →
       (∀ r₀, r₁ < r₀ → r₀ ≤ r₂ → ¬ HasXJumpAt g F δ h₁ K r₀) →
       ∀ xr1 γr1 ηr1 xr2 γr2 ηr2 : ℕ,
         (xr1 : ℤ) = W05 g F (h₁ + r₁ * δ) → IsUnwrappedRep6 g 1 xr1 γr1 ηr1 →
         (xr2 : ℤ) = W05 g F (h₁ + r₂ * δ) → IsUnwrappedRep6 g 1 xr2 γr2 ηr2 →
         ![0, ηr1 - 1, 0] ∈ D_UP g F δ ∧ ![0, γr2 - 1, 0] ∈ D_DN g F δ)) ∧
    (∀ r : ℕ, r < K →
      ∀ cr dr xr γr ηr A B C : ℕ,
        IsUnwrappedRep6 g 2 (h₁ + r * δ) cr dr →
        (xr : ℤ) = W05 g F (h₁ + r * δ) → IsUnwrappedRep6 g 1 xr γr ηr →
        1 ≤ A → A * g 1 = B * g 3 + C * g 5 →
        ¬ (B ≤ ηr ∧ C ≤ dr) ∧ ¬ (B = ηr + 1 ∧ C + 1 ≤ dr ∧ 1 ≤ γr)) := by
  have hh1 : h₁ ∈ B0145 g := by simpa using hwalk.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hwalk.2 (K - 1) (by omega)
  obtain ⟨ha1_pos, hb1_pos⟩ := (B0145_rep_pos hS hh1).1 a₁ b₁ hrep1_0
  obtain ⟨hc1_pos, hd1_pos⟩ := (B0145_rep_pos hS hh1).2 c₁ d₁ hrep1_2
  obtain ⟨haK_pos, hbK_pos⟩ := (B0145_rep_pos hS hhK).1 aK bK hrepK_0
  obtain ⟨hcK_pos, hdK_pos⟩ := (B0145_rep_pos hS hhK).2 cK dK hrepK_2
  obtain ⟨hshift_a, hshift_b, hshift_c, hshift_d⟩ :=
    walk_linear_shift hS hwalk hrep1_0 hrep1_2 (K - 1) (by omega) aK bK cK dK hrepK_0 hrepK_2
  have hs0 := g_step0 hS; have hs1 := g_step1 hS; have hs2 := g_step2 hS
  have hgUp_pos : ∀ i : Fin 3, 0 < gUp g i := fun i => by fin_cases i <;> exact hS.gen_pos _
  have hgDn_pos : ∀ i : Fin 3, 0 < gDn g i := fun i => by fin_cases i <;> exact hS.gen_pos _
  obtain ⟨_, hv1_0, hv1_1, hv1_4, hv1_5, h1_no2, h1_no3, h1_nc⟩ := B0145_spec hS hh1
  obtain ⟨_, hvK_0, hvK_1, hvK_4, hvK_5, hK_no2, hK_no3, hK_nc⟩ := B0145_spec hS hhK
  obtain ⟨hX1_no0, hX1_no1, hX1_no4, hX1_no5⟩ := X_excludes_outside hS hh1 hx1
  obtain ⟨hXK_no0, hXK_no1, hXK_no4, hXK_no5⟩ := X_excludes_outside hS hhK hxK
  -- Part (1): `K + 1 ≤ min(c₁₀, c₃₂, c₅₄)`
  have hpart1 : K + 1 ≤ cHi6 g 0 ∧ K + 1 ≤ cHi6 g 1 ∧ K + 1 ≤ cHi6 g 2 := by
    have hc0 : K + 1 ≤ cHi6 g 0 := by have : bK < cHi6 g 0 := hrepK_0.2.1; omega
    have hc2 : K + 1 ≤ cHi6 g 2 := by have : dK < cHi6 g 2 := hrepK_2.2.1; omega
    have hc1 : K + 1 ≤ cHi6 g 1 := by
      by_contra hlt
      have hc1_pos' : 0 < cHi6 g 1 := cHi_pos (k := 3) hS 1
      have hc1_lt : cHi6 g 1 < cLo6 g 1 := cHi_lt_cLo (k := 3) hS 1
      have hr : cHi6 g 1 - 1 < K := by omega
      have hhr := hwalk.2 (cHi6 g 1 - 1) hr
      have hno2 := (B0145_spec hS hhr).2.2.2.2.2.1
      obtain ⟨hδle, _, _, hh0_mem, _, _, _⟩ := B0145_h0_basics hS hh1 hrep1_0 hrep1_2
      have hcmul : cLo6 g 1 * g 2 = cHi6 g 1 * g 3 := cLo_mul_eq_cHi_mul (k := 3) g 1
      have hcdelta : cHi6 g 1 * δ = (cLo6 g 1 - cHi6 g 1) * g 2 := by
        have h1 : cLo6 g 1 * g 2 = (cLo6 g 1 - cHi6 g 1) * g 2 + cHi6 g 1 * g 2 := by
          have : cLo6 g 1 = (cLo6 g 1 - cHi6 g 1) + cHi6 g 1 := by omega
          conv_lhs => rw [this, add_mul]
        have h2 : cHi6 g 1 * g 3 = cHi6 g 1 * g 2 + cHi6 g 1 * δ := by
          rw [hs1, mul_add]
        omega
      apply hno2
      refine ⟨(h₁ - δ) + (cLo6 g 1 - cHi6 g 1 - 1) * g 2,
        H.add_mem hh0_mem (H.nsmul_mem (hS.gen_mem 2) _), ?_⟩
      have hsub1 : (cHi6 g 1 - 1) * δ + δ = cHi6 g 1 * δ := by
        have : cHi6 g 1 = (cHi6 g 1 - 1) + 1 := by omega
        conv_rhs => rw [this, add_mul, one_mul]
      have hsub2 : (cLo6 g 1 - cHi6 g 1 - 1) * g 2 + g 2 = (cLo6 g 1 - cHi6 g 1) * g 2 := by
        have : cLo6 g 1 - cHi6 g 1 = (cLo6 g 1 - cHi6 g 1 - 1) + 1 := by omega
        conv_rhs => rw [this, add_mul, one_mul]
      omega
    exact ⟨hc0, hc1, hc2⟩
  -- Part (2): 6-axis Herzog barriers
  have hpart2 :
      bK + 1 ≤ minMult3 (gUp g) 0 ∧ dK + 1 ≤ minMult3 (gUp g) 2 ∧
      a₁ + 1 ≤ minMult3 (gDn g) 0 ∧ c₁ + 1 ≤ minMult3 (gDn g) 2 ∧
      η₁ + 1 ≤ minMult3 (gUp g) 1 ∧
      (∀ r : Fin 3 → ℕ, IsHerzogRel3 (gUp g) 1 r →
        η₁ + min γ₁ (r 0 + r 2) + 1 ≤ minMult3 (gUp g) 1) ∧
      (∀ r' : Fin 3 → ℕ, IsHerzogRel3 (gDn g) 1 r' →
        γK + min ηK (r' 0 + r' 2) + 1 ≤ minMult3 (gDn g) 1) := by
    have hm1 : bK + 1 ≤ minMult3 (gUp g) 0 := by
      obtain ⟨hm_pos, r, hr0, hrel⟩ := minMult3_spec (gUp g) hgUp_pos 0
      change minMult3 (gUp g) 0 * g 1 = r 0 * g 1 + r 1 * g 3 + r 2 * g 5 at hrel
      rw [hr0, zero_mul, zero_add] at hrel
      by_contra hlt
      have hle : minMult3 (gUp g) 0 ≤ bK := by omega
      have hne0 : 1 ≤ r 1 + r 2 := by
        have := Nat.mul_pos hm_pos (hS.gen_pos 1); by_contra hz; push Not at hz
        have hr1 : r 1 = 0 := by omega
        have hr2 : r 2 = 0 := by omega
        rw [hr1, hr2] at hrel; simp only [zero_mul, add_zero] at hrel; omega
      have hKeq : aK * g 0 + bK * g 1 = h₁ + (K - 1) * δ := hrepK_0.2.2
      have hsub : bK * g 1 = (bK - minMult3 (gUp g) 0) * g 1 + minMult3 (gUp g) 0 * g 1 := by
        have : bK = (bK - minMult3 (gUp g) 0) + minMult3 (gUp g) 0 := by omega
        conv_lhs => rw [this, add_mul]
      by_cases hr1 : 1 ≤ r 1
      · apply hK_no3
        refine ⟨aK * g 0 + (bK - minMult3 (gUp g) 0) * g 1 + (r 1 - 1) * g 3 + r 2 * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using
            linComb_mem hS aK (bK - minMult3 (gUp g) 0) 0 (r 1 - 1) 0 (r 2), ?_⟩
        have hr1' : r 1 * g 3 = (r 1 - 1) * g 3 + g 3 := by
          have : r 1 = (r 1 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hnat : aK * g 0 + (bK - minMult3 (gUp g) 0) * g 1 + (r 1 - 1) * g 3 + r 2 * g 5 + g 3 =
            h₁ + (K - 1) * δ := by linarith only [hKeq, hsub, hrel, hr1']
        omega
      · have hr2 : 1 ≤ r 2 := by omega
        apply hK_nc 0 (by decide) 5 (by decide)
        refine ⟨(aK - 1) * g 0 + (bK - minMult3 (gUp g) 0) * g 1 + r 1 * g 3 + (r 2 - 1) * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using
            linComb_mem hS (aK - 1) (bK - minMult3 (gUp g) 0) 0 (r 1) 0 (r 2 - 1), ?_⟩
        have ha' : aK * g 0 = (aK - 1) * g 0 + g 0 := by
          have : aK = (aK - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hr2' : r 2 * g 5 = (r 2 - 1) * g 5 + g 5 := by
          have : r 2 = (r 2 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hnat : (aK - 1) * g 0 + (bK - minMult3 (gUp g) 0) * g 1 + r 1 * g 3 + (r 2 - 1) * g 5 + g 0 + g 5 =
            h₁ + (K - 1) * δ := by linarith only [hKeq, hsub, hrel, ha', hr2']
        omega
    have hm5 : dK + 1 ≤ minMult3 (gUp g) 2 := by
      obtain ⟨hm_pos, r, hr2, hrel⟩ := minMult3_spec (gUp g) hgUp_pos 2
      change minMult3 (gUp g) 2 * g 5 = r 0 * g 1 + r 1 * g 3 + r 2 * g 5 at hrel
      rw [hr2, zero_mul, add_zero] at hrel
      by_contra hlt
      have hle : minMult3 (gUp g) 2 ≤ dK := by omega
      have hne0 : 1 ≤ r 0 + r 1 := by
        have := Nat.mul_pos hm_pos (hS.gen_pos 5); by_contra hz; push Not at hz
        have h0 : r 0 = 0 := by omega
        have h1 : r 1 = 0 := by omega
        rw [h0, h1] at hrel; simp only [zero_mul, add_zero] at hrel; omega
      have hKeq : cK * g 4 + dK * g 5 = h₁ + (K - 1) * δ := hrepK_2.2.2
      have hsub : dK * g 5 = (dK - minMult3 (gUp g) 2) * g 5 + minMult3 (gUp g) 2 * g 5 := by
        have : dK = (dK - minMult3 (gUp g) 2) + minMult3 (gUp g) 2 := by omega
        conv_lhs => rw [this, add_mul]
      by_cases hr1 : 1 ≤ r 1
      · apply hK_no3
        refine ⟨r 0 * g 1 + (r 1 - 1) * g 3 + cK * g 4 + (dK - minMult3 (gUp g) 2) * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using
            linComb_mem hS 0 (r 0) 0 (r 1 - 1) cK (dK - minMult3 (gUp g) 2), ?_⟩
        have hr1' : r 1 * g 3 = (r 1 - 1) * g 3 + g 3 := by
          have : r 1 = (r 1 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hnat : r 0 * g 1 + (r 1 - 1) * g 3 + cK * g 4 + (dK - minMult3 (gUp g) 2) * g 5 + g 3 =
            h₁ + (K - 1) * δ := by linarith only [hKeq, hsub, hrel, hr1']
        omega
      · have hr0 : 1 ≤ r 0 := by omega
        apply hK_nc 1 (by decide) 4 (by decide)
        refine ⟨(r 0 - 1) * g 1 + r 1 * g 3 + (cK - 1) * g 4 + (dK - minMult3 (gUp g) 2) * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using
            linComb_mem hS 0 (r 0 - 1) 0 (r 1) (cK - 1) (dK - minMult3 (gUp g) 2), ?_⟩
        have hc' : cK * g 4 = (cK - 1) * g 4 + g 4 := by
          have : cK = (cK - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hr0' : r 0 * g 1 = (r 0 - 1) * g 1 + g 1 := by
          have : r 0 = (r 0 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hnat : (r 0 - 1) * g 1 + r 1 * g 3 + (cK - 1) * g 4 + (dK - minMult3 (gUp g) 2) * g 5 + g 1 + g 4 =
            h₁ + (K - 1) * δ := by linarith only [hKeq, hsub, hrel, hc', hr0']
        omega
    have hm0' : a₁ + 1 ≤ minMult3 (gDn g) 0 := by
      obtain ⟨hm_pos, r, hr0, hrel⟩ := minMult3_spec (gDn g) hgDn_pos 0
      change minMult3 (gDn g) 0 * g 0 = r 0 * g 0 + r 1 * g 2 + r 2 * g 4 at hrel
      rw [hr0, zero_mul, zero_add] at hrel
      by_contra hlt
      have hle : minMult3 (gDn g) 0 ≤ a₁ := by omega
      have hne0 : 1 ≤ r 1 + r 2 := by
        have := Nat.mul_pos hm_pos (hS.gen_pos 0); by_contra hz; push Not at hz
        have h1 : r 1 = 0 := by omega
        have h2 : r 2 = 0 := by omega
        rw [h1, h2] at hrel; simp only [zero_mul, add_zero] at hrel; omega
      have h1eq : a₁ * g 0 + b₁ * g 1 = h₁ := hrep1_0.2.2
      have hsub : a₁ * g 0 = (a₁ - minMult3 (gDn g) 0) * g 0 + minMult3 (gDn g) 0 * g 0 := by
        have : a₁ = (a₁ - minMult3 (gDn g) 0) + minMult3 (gDn g) 0 := by omega
        conv_lhs => rw [this, add_mul]
      by_cases hr1 : 1 ≤ r 1
      · apply h1_no2
        refine ⟨(a₁ - minMult3 (gDn g) 0) * g 0 + b₁ * g 1 + (r 1 - 1) * g 2 + r 2 * g 4,
          by simpa only [zero_mul, add_zero, zero_add] using
            linComb_mem hS (a₁ - minMult3 (gDn g) 0) b₁ (r 1 - 1) 0 (r 2) 0, ?_⟩
        have hr1' : r 1 * g 2 = (r 1 - 1) * g 2 + g 2 := by
          have : r 1 = (r 1 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hnat : (a₁ - minMult3 (gDn g) 0) * g 0 + b₁ * g 1 + (r 1 - 1) * g 2 + r 2 * g 4 + g 2 =
            h₁ := by linarith only [h1eq, hsub, hrel, hr1']
        omega
      · have hr2 : 1 ≤ r 2 := by omega
        apply h1_nc 1 (by decide) 4 (by decide)
        refine ⟨(a₁ - minMult3 (gDn g) 0) * g 0 + (b₁ - 1) * g 1 + r 1 * g 2 + (r 2 - 1) * g 4,
          by simpa only [zero_mul, add_zero, zero_add] using
            linComb_mem hS (a₁ - minMult3 (gDn g) 0) (b₁ - 1) (r 1) 0 (r 2 - 1) 0, ?_⟩
        have hb' : b₁ * g 1 = (b₁ - 1) * g 1 + g 1 := by
          have : b₁ = (b₁ - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hr2' : r 2 * g 4 = (r 2 - 1) * g 4 + g 4 := by
          have : r 2 = (r 2 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hnat : (a₁ - minMult3 (gDn g) 0) * g 0 + (b₁ - 1) * g 1 + r 1 * g 2 + (r 2 - 1) * g 4 + g 1 + g 4 =
            h₁ := by linarith only [h1eq, hsub, hrel, hb', hr2']
        omega
    have hm4' : c₁ + 1 ≤ minMult3 (gDn g) 2 := by
      obtain ⟨hm_pos, r, hr2, hrel⟩ := minMult3_spec (gDn g) hgDn_pos 2
      change minMult3 (gDn g) 2 * g 4 = r 0 * g 0 + r 1 * g 2 + r 2 * g 4 at hrel
      rw [hr2, zero_mul, add_zero] at hrel
      by_contra hlt
      have hle : minMult3 (gDn g) 2 ≤ c₁ := by omega
      have hne0 : 1 ≤ r 0 + r 1 := by
        have := Nat.mul_pos hm_pos (hS.gen_pos 4); by_contra hz; push Not at hz
        have h0 : r 0 = 0 := by omega
        have h1 : r 1 = 0 := by omega
        rw [h0, h1] at hrel; simp only [zero_mul, add_zero] at hrel; omega
      have h1eq : c₁ * g 4 + d₁ * g 5 = h₁ := hrep1_2.2.2
      have hsub : c₁ * g 4 = (c₁ - minMult3 (gDn g) 2) * g 4 + minMult3 (gDn g) 2 * g 4 := by
        have : c₁ = (c₁ - minMult3 (gDn g) 2) + minMult3 (gDn g) 2 := by omega
        conv_lhs => rw [this, add_mul]
      by_cases hr1 : 1 ≤ r 1
      · apply h1_no2
        refine ⟨r 0 * g 0 + (r 1 - 1) * g 2 + (c₁ - minMult3 (gDn g) 2) * g 4 + d₁ * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using
            linComb_mem hS (r 0) 0 (r 1 - 1) 0 (c₁ - minMult3 (gDn g) 2) d₁, ?_⟩
        have hr1' : r 1 * g 2 = (r 1 - 1) * g 2 + g 2 := by
          have : r 1 = (r 1 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hnat : r 0 * g 0 + (r 1 - 1) * g 2 + (c₁ - minMult3 (gDn g) 2) * g 4 + d₁ * g 5 + g 2 =
            h₁ := by linarith only [h1eq, hsub, hrel, hr1']
        omega
      · have hr0 : 1 ≤ r 0 := by omega
        apply h1_nc 0 (by decide) 5 (by decide)
        refine ⟨(r 0 - 1) * g 0 + r 1 * g 2 + (c₁ - minMult3 (gDn g) 2) * g 4 + (d₁ - 1) * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using
            linComb_mem hS (r 0 - 1) 0 (r 1) 0 (c₁ - minMult3 (gDn g) 2) (d₁ - 1), ?_⟩
        have hd' : d₁ * g 5 = (d₁ - 1) * g 5 + g 5 := by
          have : d₁ = (d₁ - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hr0' : r 0 * g 0 = (r 0 - 1) * g 0 + g 0 := by
          have : r 0 = (r 0 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hnat : (r 0 - 1) * g 0 + r 1 * g 2 + (c₁ - minMult3 (gDn g) 2) * g 4 + (d₁ - 1) * g 5 + g 0 + g 5 =
            h₁ := by linarith only [h1eq, hsub, hrel, hd', hr0']
        omega
    have hm3_rel : ∀ r : Fin 3 → ℕ, IsHerzogRel3 (gUp g) 1 r →
        η₁ + min γ₁ (r 0 + r 2) + 1 ≤ minMult3 (gUp g) 1 := by
      intro r ⟨hr1, hrel⟩
      have hm3_pos : 1 ≤ minMult3 (gUp g) 1 := (minMult3_spec (gUp g) hgUp_pos 1).1
      change minMult3 (gUp g) 1 * g 3 = r 0 * g 1 + r 1 * g 3 + r 2 * g 5 at hrel
      rw [hr1, zero_mul, add_zero] at hrel
      have hrsum_pos : 1 ≤ r 0 + r 2 := by
        have := Nat.mul_pos hm3_pos (hS.gen_pos 3); by_contra hz; push Not at hz
        have h0 : r 0 = 0 := by omega
        have h2 : r 2 = 0 := by omega
        rw [h0, h2] at hrel; simp only [zero_mul, add_zero] at hrel; omega
      by_contra hlt
      set m3 := minMult3 (gUp g) 1
      set t := min (min γ₁ (r 0 + r 2)) m3
      have ht_le_γ : t ≤ γ₁ := by omega
      have ht_le_r : t ≤ r 0 + r 2 := by omega
      have ht_le_m3 : t ≤ m3 := by omega
      have hm3_sub_le : m3 - t ≤ η₁ := by omega
      set t1 := min t (r 0)
      set t5 := t - t1
      have ht1_le : t1 ≤ r 0 := by omega
      have ht5_le : t5 ≤ r 2 := by omega
      have ht_sum : t1 + t5 = t := by omega
      have hX1eq : γ₁ * g 2 + η₁ * g 3 = x₁ := hrepX1.2.2
      have hsub_rel : t * g 2 + (m3 - t) * g 3 =
          t1 * g 0 + (r 0 - t1) * g 1 + t5 * g 4 + (r 2 - t5) * g 5 := by
        have hZ : ((t * g 2 + (m3 - t) * g 3 : ℕ) : ℤ) =
            ((t1 * g 0 + (r 0 - t1) * g 1 + t5 * g 4 + (r 2 - t5) * g 5 : ℕ) : ℤ) := by
          have _c0 : ((m3 - t : ℕ) : ℤ) = (m3 : ℤ) - t := by omega
          have _c1 : ((r 0 - t1 : ℕ) : ℤ) = (r 0 : ℤ) - t1 := by omega
          have _c2 : ((r 2 - t5 : ℕ) : ℤ) = (r 2 : ℤ) - t5 := by omega
          have hrel_z : (m3 : ℤ) * g 3 = (r 0 : ℤ) * g 1 + (r 2 : ℤ) * g 5 := by exact_mod_cast hrel
          have hs0z : (g 1 : ℤ) = (g 0 : ℤ) + δ := by exact_mod_cast hs0
          have hs1z : (g 3 : ℤ) = (g 2 : ℤ) + δ := by exact_mod_cast hs1
          have hs2z : (g 5 : ℤ) = (g 4 : ℤ) + δ := by exact_mod_cast hs2
          have htsum_z : (t5 : ℤ) = (t : ℤ) - t1 := by omega
          push_cast; simp only [_c0, _c1, _c2, htsum_z, hs0z, hs1z, hs2z] at hrel_z ⊢
          ring_nf at hrel_z ⊢; linarith only [hrel_z]
        exact_mod_cast hZ
      have hx1_new : (γ₁ - t) * g 2 + (η₁ - (m3 - t)) * g 3 +
          (t1 * g 0 + (r 0 - t1) * g 1 + t5 * g 4 + (r 2 - t5) * g 5) = x₁ := by
        have hγ : γ₁ * g 2 = (γ₁ - t) * g 2 + t * g 2 := by
          have : γ₁ = (γ₁ - t) + t := by omega
          conv_lhs => rw [this, add_mul]
        have hη : η₁ * g 3 = (η₁ - (m3 - t)) * g 3 + (m3 - t) * g 3 := by
          have : η₁ = (η₁ - (m3 - t)) + (m3 - t) := by omega
          conv_lhs => rw [this, add_mul]
        omega
      have hpos_any : 1 ≤ t1 ∨ 1 ≤ r 0 - t1 ∨ 1 ≤ t5 ∨ 1 ≤ r 2 - t5 := by omega
      rcases hpos_any with h | h | h | h
      · apply hX1_no0
        refine ⟨(t1 - 1) * g 0 + (r 0 - t1) * g 1 + (γ₁ - t) * g 2 + (η₁ - (m3 - t)) * g 3 +
            t5 * g 4 + (r 2 - t5) * g 5, linComb_mem hS _ _ _ _ _ _, ?_⟩
        have h1 : t1 * g 0 = (t1 - 1) * g 0 + g 0 := by
          have : t1 = (t1 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
      · apply hX1_no1
        refine ⟨t1 * g 0 + (r 0 - t1 - 1) * g 1 + (γ₁ - t) * g 2 + (η₁ - (m3 - t)) * g 3 +
            t5 * g 4 + (r 2 - t5) * g 5, linComb_mem hS _ _ _ _ _ _, ?_⟩
        have h1 : (r 0 - t1) * g 1 = (r 0 - t1 - 1) * g 1 + g 1 := by
          have : r 0 - t1 = (r 0 - t1 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
      · apply hX1_no4
        refine ⟨t1 * g 0 + (r 0 - t1) * g 1 + (γ₁ - t) * g 2 + (η₁ - (m3 - t)) * g 3 +
            (t5 - 1) * g 4 + (r 2 - t5) * g 5, linComb_mem hS _ _ _ _ _ _, ?_⟩
        have h1 : t5 * g 4 = (t5 - 1) * g 4 + g 4 := by
          have : t5 = (t5 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
      · apply hX1_no5
        refine ⟨t1 * g 0 + (r 0 - t1) * g 1 + (γ₁ - t) * g 2 + (η₁ - (m3 - t)) * g 3 +
            t5 * g 4 + (r 2 - t5 - 1) * g 5, linComb_mem hS _ _ _ _ _ _, ?_⟩
        have h1 : (r 2 - t5) * g 5 = (r 2 - t5 - 1) * g 5 + g 5 := by
          have : r 2 - t5 = (r 2 - t5 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
    have hm3_base : η₁ + 1 ≤ minMult3 (gUp g) 1 := by
      obtain ⟨_, r, hr1, hrel⟩ := minMult3_spec (gUp g) hgUp_pos 1
      have := hm3_rel r ⟨hr1, hrel⟩; omega
    have hm2'_rel : ∀ r' : Fin 3 → ℕ, IsHerzogRel3 (gDn g) 1 r' →
        γK + min ηK (r' 0 + r' 2) + 1 ≤ minMult3 (gDn g) 1 := by
      intro r' ⟨hr1, hrel⟩
      have hm2_pos : 1 ≤ minMult3 (gDn g) 1 := (minMult3_spec (gDn g) hgDn_pos 1).1
      change minMult3 (gDn g) 1 * g 2 = r' 0 * g 0 + r' 1 * g 2 + r' 2 * g 4 at hrel
      rw [hr1, zero_mul, add_zero] at hrel
      have hrsum_pos : 1 ≤ r' 0 + r' 2 := by
        have := Nat.mul_pos hm2_pos (hS.gen_pos 2); by_contra hz; push Not at hz
        have h0 : r' 0 = 0 := by omega
        have h2 : r' 2 = 0 := by omega
        rw [h0, h2] at hrel; simp only [zero_mul, add_zero] at hrel; omega
      by_contra hlt
      set m2 := minMult3 (gDn g) 1
      set t := min (min ηK (r' 0 + r' 2)) m2
      have ht_le_η : t ≤ ηK := by omega
      have ht_le_r : t ≤ r' 0 + r' 2 := by omega
      have ht_le_m2 : t ≤ m2 := by omega
      have hm2_sub_le : m2 - t ≤ γK := by omega
      set t0 := min t (r' 0)
      set t4 := t - t0
      have ht0_le : t0 ≤ r' 0 := by omega
      have ht4_le : t4 ≤ r' 2 := by omega
      have ht_sum : t0 + t4 = t := by omega
      have hXKeq : γK * g 2 + ηK * g 3 = xK := hrepXK.2.2
      have hsub_rel : (m2 - t) * g 2 + t * g 3 =
          (r' 0 - t0) * g 0 + t0 * g 1 + (r' 2 - t4) * g 4 + t4 * g 5 := by
        have hZ : (((m2 - t) * g 2 + t * g 3 : ℕ) : ℤ) =
            (((r' 0 - t0) * g 0 + t0 * g 1 + (r' 2 - t4) * g 4 + t4 * g 5 : ℕ) : ℤ) := by
          have _c0 : ((m2 - t : ℕ) : ℤ) = (m2 : ℤ) - t := by omega
          have _c1 : ((r' 0 - t0 : ℕ) : ℤ) = (r' 0 : ℤ) - t0 := by omega
          have _c2 : ((r' 2 - t4 : ℕ) : ℤ) = (r' 2 : ℤ) - t4 := by omega
          have hrel_z : (m2 : ℤ) * g 2 = (r' 0 : ℤ) * g 0 + (r' 2 : ℤ) * g 4 := by exact_mod_cast hrel
          have hs0z : (g 1 : ℤ) = (g 0 : ℤ) + δ := by exact_mod_cast hs0
          have hs1z : (g 3 : ℤ) = (g 2 : ℤ) + δ := by exact_mod_cast hs1
          have hs2z : (g 5 : ℤ) = (g 4 : ℤ) + δ := by exact_mod_cast hs2
          have htsum_z : (t4 : ℤ) = (t : ℤ) - t0 := by omega
          push_cast; simp only [_c0, _c1, _c2, htsum_z, hs0z, hs1z, hs2z] at hrel_z ⊢
          ring_nf at hrel_z ⊢; linarith only [hrel_z]
        exact_mod_cast hZ
      have hxK_new : (γK - (m2 - t)) * g 2 + (ηK - t) * g 3 +
          ((r' 0 - t0) * g 0 + t0 * g 1 + (r' 2 - t4) * g 4 + t4 * g 5) = xK := by
        have hγ : γK * g 2 = (γK - (m2 - t)) * g 2 + (m2 - t) * g 2 := by
          have : γK = (γK - (m2 - t)) + (m2 - t) := by omega
          conv_lhs => rw [this, add_mul]
        have hη : ηK * g 3 = (ηK - t) * g 3 + t * g 3 := by
          have : ηK = (ηK - t) + t := by omega
          conv_lhs => rw [this, add_mul]
        omega
      have hpos_any : 1 ≤ r' 0 - t0 ∨ 1 ≤ t0 ∨ 1 ≤ r' 2 - t4 ∨ 1 ≤ t4 := by omega
      rcases hpos_any with h | h | h | h
      · apply hXK_no0
        refine ⟨(r' 0 - t0 - 1) * g 0 + t0 * g 1 + (γK - (m2 - t)) * g 2 + (ηK - t) * g 3 +
            (r' 2 - t4) * g 4 + t4 * g 5, linComb_mem hS _ _ _ _ _ _, ?_⟩
        have h1 : (r' 0 - t0) * g 0 = (r' 0 - t0 - 1) * g 0 + g 0 := by
          have : r' 0 - t0 = (r' 0 - t0 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
      · apply hXK_no1
        refine ⟨(r' 0 - t0) * g 0 + (t0 - 1) * g 1 + (γK - (m2 - t)) * g 2 + (ηK - t) * g 3 +
            (r' 2 - t4) * g 4 + t4 * g 5, linComb_mem hS _ _ _ _ _ _, ?_⟩
        have h1 : t0 * g 1 = (t0 - 1) * g 1 + g 1 := by
          have : t0 = (t0 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
      · apply hXK_no4
        refine ⟨(r' 0 - t0) * g 0 + t0 * g 1 + (γK - (m2 - t)) * g 2 + (ηK - t) * g 3 +
            (r' 2 - t4 - 1) * g 4 + t4 * g 5, linComb_mem hS _ _ _ _ _ _, ?_⟩
        have h1 : (r' 2 - t4) * g 4 = (r' 2 - t4 - 1) * g 4 + g 4 := by
          have : r' 2 - t4 = (r' 2 - t4 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
      · apply hXK_no5
        refine ⟨(r' 0 - t0) * g 0 + t0 * g 1 + (γK - (m2 - t)) * g 2 + (ηK - t) * g 3 +
            (r' 2 - t4) * g 4 + (t4 - 1) * g 5, linComb_mem hS _ _ _ _ _ _, ?_⟩
        have h1 : t4 * g 5 = (t4 - 1) * g 5 + g 5 := by
          have : t4 = (t4 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
    exact ⟨hm1, hm5, hm0', hm4', hm3_base, hm3_rel, hm2'_rel⟩
  -- Part (3): `D_UP` / `D_DN` membership
  have hpart3 :
      (![bK - 1, 0, 0] ∈ D_UP g F δ ∧ ![0, 0, dK - 1] ∈ D_UP g F δ ∧
       ![a₁ - 1, 0, 0] ∈ D_DN g F δ ∧ ![0, 0, c₁ - 1] ∈ D_DN g F δ) ∧
      (∀ r₁ r₂ : ℕ, r₁ < r₂ → r₂ < K →
        (∀ r₀, r₁ < r₀ → r₀ ≤ r₂ → ¬ HasXJumpAt g F δ h₁ K r₀) →
        ∀ xr1 γr1 ηr1 xr2 γr2 ηr2 : ℕ,
          (xr1 : ℤ) = W05 g F (h₁ + r₁ * δ) → IsUnwrappedRep6 g 1 xr1 γr1 ηr1 →
          (xr2 : ℤ) = W05 g F (h₁ + r₂ * δ) → IsUnwrappedRep6 g 1 xr2 γr2 ηr2 →
          ![0, ηr1 - 1, 0] ∈ D_UP g F δ ∧ ![0, γr2 - 1, 0] ∈ D_DN g F δ) := by
    have hdual_up := (proposition_2_4_z3dual_proved hS).1.1
    have hdual_dn := (proposition_2_4_z3dual_proved hS).1.2
    have hD_bK : ![bK - 1, 0, 0] ∈ D_UP g F δ := by
      by_contra hnot
      obtain ⟨m, hmH, hmeq⟩ := (hdual_up ![bK - 1, 0, 0]).mpr hnot
      simp only [W_UP, dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero] at hmeq
      have hK_eq : (aK + 1) * g 0 + m = h₁ + (K - 1) * δ := by
        have e0 : aK * g 0 + bK * g 1 = h₁ + (K - 1) * δ := hrepK_0.2.2
        have hb : bK * g 1 = (bK - 1) * g 1 + g 1 := by
          have : bK = (bK - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have ha : (aK + 1) * g 0 = aK * g 0 + g 0 := by ring
        omega
      have hm_no : ∀ j : Fin 6, j ∉ matchedPairK (k := 3) 0 → ¬ IntMem H ((m : ℤ) - g j) := by
        intro j hj ⟨w, hwH, hweq⟩
        have hjc : j = 2 ∨ j = 3 ∨ j ∈ matchedPair 2 := by
          fin_cases j <;> simp [matchedPair, matchedPairK] at hj ⊢
        rcases hjc with rfl | rfl | hj2
        · apply hK_no2; exact ⟨(aK + 1) * g 0 + w, H.add_mem (H.nsmul_mem (hS.gen_mem 0) _) hwH, by omega⟩
        · apply hK_no3; exact ⟨(aK + 1) * g 0 + w, H.add_mem (H.nsmul_mem (hS.gen_mem 0) _) hwH, by omega⟩
        · apply hK_nc 0 (by decide) j hj2
          have ha : (aK + 1) * g 0 = aK * g 0 + g 0 := by ring
          exact ⟨aK * g 0 + w, H.add_mem (H.nsmul_mem (hS.gen_mem 0) _) hwH, by omega⟩
      obtain ⟨u, v, huv⟩ := (mem_pairSubmonoid_iff (k := 3) g 0).mp
        (mem_pairSubmonoid_of_excludes_outside (k := 3) hS 0 hmH hm_no)
      have hrep_alt : (aK + 1 + u) * g 0 + v * g 1 = h₁ + (K - 1) * δ := by
        change u * g 0 + v * g 1 = m at huv; linarith only [hK_eq, huv]
      have hmul : (((aK + 1 + u : ℕ) : ℤ) - (aK : ℤ)) * g 0 = ((bK : ℤ) - (v : ℤ)) * g 1 := by
        have e0 : aK * g 0 + bK * g 1 = h₁ + (K - 1) * δ := hrepK_0.2.2
        have : (((aK + 1 + u) * g 0 + v * g 1 : ℕ) : ℤ) = ((aK * g 0 + bK * g 1 : ℕ) : ℤ) := by
          exact_mod_cast hrep_alt.trans e0.symm
        push_cast at this ⊢; linarith only [this]
      obtain ⟨t, ht1, ht2⟩ := cLo_cHi_dvd_of_mul_eq hS 0 hmul
      have ht_pos : 1 ≤ t := by
        have h1 : (0 : ℤ) < t * (cLo6 g 0 : ℤ) := by omega
        have h2 : (0 : ℤ) < (cLo6 g 0 : ℤ) := by
          have : 0 < cHi6 g 0 := cHi_pos (k := 3) hS 0; have : cHi6 g 0 < cLo6 g 0 := cHi_lt_cLo (k := 3) hS 0; omega
        nlinarith only [h1, h2]
      have hbK_lt : (bK : ℤ) < (cHi6 g 0 : ℤ) := by exact_mod_cast hrepK_0.2.1
      nlinarith only [ht2, ht_pos, hbK_lt]
    have hD_dK : ![0, 0, dK - 1] ∈ D_UP g F δ := by
      by_contra hnot
      obtain ⟨m, hmH, hmeq⟩ := (hdual_up ![0, 0, dK - 1]).mpr hnot
      simp only [W_UP, dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, zero_mul, zero_add] at hmeq
      have hK_eq : (cK + 1) * g 4 + m = h₁ + (K - 1) * δ := by
        have e2 : cK * g 4 + dK * g 5 = h₁ + (K - 1) * δ := hrepK_2.2.2
        have hd : dK * g 5 = (dK - 1) * g 5 + g 5 := by
          have : dK = (dK - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hc : (cK + 1) * g 4 = cK * g 4 + g 4 := by ring
        omega
      have hm_no : ∀ j : Fin 6, j ∉ matchedPairK (k := 3) 2 → ¬ IntMem H ((m : ℤ) - g j) := by
        intro j hj ⟨w, hwH, hweq⟩
        have hjc : j = 2 ∨ j = 3 ∨ j ∈ matchedPair 0 := by
          fin_cases j <;> simp [matchedPair, matchedPairK] at hj ⊢
        rcases hjc with rfl | rfl | hj0
        · apply hK_no2; exact ⟨(cK + 1) * g 4 + w, H.add_mem (H.nsmul_mem (hS.gen_mem 4) _) hwH, by omega⟩
        · apply hK_no3; exact ⟨(cK + 1) * g 4 + w, H.add_mem (H.nsmul_mem (hS.gen_mem 4) _) hwH, by omega⟩
        · apply hK_nc j hj0 4 (by decide)
          have hc : (cK + 1) * g 4 = cK * g 4 + g 4 := by ring
          exact ⟨cK * g 4 + w, H.add_mem (H.nsmul_mem (hS.gen_mem 4) _) hwH, by omega⟩
      obtain ⟨u, v, huv⟩ := (mem_pairSubmonoid_iff (k := 3) g 2).mp
        (mem_pairSubmonoid_of_excludes_outside (k := 3) hS 2 hmH hm_no)
      have hrep_alt : (cK + 1 + u) * g 4 + v * g 5 = h₁ + (K - 1) * δ := by
        change u * g 4 + v * g 5 = m at huv; linarith only [hK_eq, huv]
      have hmul : (((cK + 1 + u : ℕ) : ℤ) - (cK : ℤ)) * g 4 = ((dK : ℤ) - (v : ℤ)) * g 5 := by
        have e2 : cK * g 4 + dK * g 5 = h₁ + (K - 1) * δ := hrepK_2.2.2
        have : (((cK + 1 + u) * g 4 + v * g 5 : ℕ) : ℤ) = ((cK * g 4 + dK * g 5 : ℕ) : ℤ) := by
          exact_mod_cast hrep_alt.trans e2.symm
        push_cast at this ⊢; linarith only [this]
      obtain ⟨t, ht1, ht2⟩ := cLo_cHi_dvd_of_mul_eq hS 2 hmul
      have ht_pos : 1 ≤ t := by
        have h1 : (0 : ℤ) < t * (cLo6 g 2 : ℤ) := by omega
        have h2 : (0 : ℤ) < (cLo6 g 2 : ℤ) := by
          have : 0 < cHi6 g 2 := cHi_pos (k := 3) hS 2; have : cHi6 g 2 < cLo6 g 2 := cHi_lt_cLo (k := 3) hS 2; omega
        nlinarith only [h1, h2]
      have hdK_lt : (dK : ℤ) < (cHi6 g 2 : ℤ) := by exact_mod_cast hrepK_2.2.1
      nlinarith only [ht2, ht_pos, hdK_lt]
    have hD_a1 : ![a₁ - 1, 0, 0] ∈ D_DN g F δ := by
      by_contra hnot
      obtain ⟨m, hmH, hmeq⟩ := (hdual_dn ![a₁ - 1, 0, 0]).mpr hnot
      simp only [W_DN, dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero] at hmeq
      have h1_eq : m + (b₁ + 1) * g 1 = h₁ := by
        have e0 : a₁ * g 0 + b₁ * g 1 = h₁ := hrep1_0.2.2
        have ha : a₁ * g 0 = (a₁ - 1) * g 0 + g 0 := by
          have : a₁ = (a₁ - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hb : (b₁ + 1) * g 1 = b₁ * g 1 + g 1 := by ring
        omega
      have hm_no : ∀ j : Fin 6, j ∉ matchedPairK (k := 3) 0 → ¬ IntMem H ((m : ℤ) - g j) := by
        intro j hj ⟨w, hwH, hweq⟩
        have hjc : j = 2 ∨ j = 3 ∨ j ∈ matchedPair 2 := by
          fin_cases j <;> simp [matchedPair, matchedPairK] at hj ⊢
        rcases hjc with rfl | rfl | hj2
        · apply h1_no2; exact ⟨w + (b₁ + 1) * g 1, H.add_mem hwH (H.nsmul_mem (hS.gen_mem 1) _), by omega⟩
        · apply h1_no3; exact ⟨w + (b₁ + 1) * g 1, H.add_mem hwH (H.nsmul_mem (hS.gen_mem 1) _), by omega⟩
        · apply h1_nc 1 (by decide) j hj2
          have hb : (b₁ + 1) * g 1 = b₁ * g 1 + g 1 := by ring
          exact ⟨w + b₁ * g 1, H.add_mem hwH (H.nsmul_mem (hS.gen_mem 1) _), by omega⟩
      obtain ⟨u, v, huv⟩ := (mem_pairSubmonoid_iff (k := 3) g 0).mp
        (mem_pairSubmonoid_of_excludes_outside (k := 3) hS 0 hmH hm_no)
      have hrep_alt : u * g 0 + (b₁ + 1 + v) * g 1 = h₁ := by
        change u * g 0 + v * g 1 = m at huv; linarith only [h1_eq, huv]
      have hmul : ((a₁ : ℤ) - (u : ℤ)) * g 0 = (((b₁ + 1 + v : ℕ) : ℤ) - (b₁ : ℤ)) * g 1 := by
        have e0 : a₁ * g 0 + b₁ * g 1 = h₁ := hrep1_0.2.2
        have : ((u * g 0 + (b₁ + 1 + v) * g 1 : ℕ) : ℤ) = ((a₁ * g 0 + b₁ * g 1 : ℕ) : ℤ) := by
          exact_mod_cast hrep_alt.trans e0.symm
        push_cast at this ⊢; linarith only [this]
      obtain ⟨t, ht1, ht2⟩ := cLo_cHi_dvd_of_mul_eq hS 0 hmul
      have ht_pos : 1 ≤ t := by
        have h1 : (0 : ℤ) < t * (cHi6 g 0 : ℤ) := by omega
        have h2 : (0 : ℤ) < (cHi6 g 0 : ℤ) := by exact_mod_cast cHi_pos (k := 3) hS 0
        nlinarith only [h1, h2]
      have ha1_lt : (a₁ : ℤ) < (cLo6 g 0 : ℤ) := by exact_mod_cast hrep1_0.1
      nlinarith only [ht1, ht_pos, ha1_lt]
    have hD_c1 : ![0, 0, c₁ - 1] ∈ D_DN g F δ := by
      by_contra hnot
      obtain ⟨m, hmH, hmeq⟩ := (hdual_dn ![0, 0, c₁ - 1]).mpr hnot
      simp only [W_DN, dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, zero_mul, zero_add] at hmeq
      have h1_eq : m + (d₁ + 1) * g 5 = h₁ := by
        have e2 : c₁ * g 4 + d₁ * g 5 = h₁ := hrep1_2.2.2
        have hc : c₁ * g 4 = (c₁ - 1) * g 4 + g 4 := by
          have : c₁ = (c₁ - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hd : (d₁ + 1) * g 5 = d₁ * g 5 + g 5 := by ring
        omega
      have hm_no : ∀ j : Fin 6, j ∉ matchedPairK (k := 3) 2 → ¬ IntMem H ((m : ℤ) - g j) := by
        intro j hj ⟨w, hwH, hweq⟩
        have hjc : j = 2 ∨ j = 3 ∨ j ∈ matchedPair 0 := by
          fin_cases j <;> simp [matchedPair, matchedPairK] at hj ⊢
        rcases hjc with rfl | rfl | hj0
        · apply h1_no2; exact ⟨w + (d₁ + 1) * g 5, H.add_mem hwH (H.nsmul_mem (hS.gen_mem 5) _), by omega⟩
        · apply h1_no3; exact ⟨w + (d₁ + 1) * g 5, H.add_mem hwH (H.nsmul_mem (hS.gen_mem 5) _), by omega⟩
        · apply h1_nc j hj0 5 (by decide)
          have hd : (d₁ + 1) * g 5 = d₁ * g 5 + g 5 := by ring
          exact ⟨w + d₁ * g 5, H.add_mem hwH (H.nsmul_mem (hS.gen_mem 5) _), by omega⟩
      obtain ⟨u, v, huv⟩ := (mem_pairSubmonoid_iff (k := 3) g 2).mp
        (mem_pairSubmonoid_of_excludes_outside (k := 3) hS 2 hmH hm_no)
      have hrep_alt : u * g 4 + (d₁ + 1 + v) * g 5 = h₁ := by
        change u * g 4 + v * g 5 = m at huv; linarith only [h1_eq, huv]
      have hmul : ((c₁ : ℤ) - (u : ℤ)) * g 4 = (((d₁ + 1 + v : ℕ) : ℤ) - (d₁ : ℤ)) * g 5 := by
        have e2 : c₁ * g 4 + d₁ * g 5 = h₁ := hrep1_2.2.2
        have : ((u * g 4 + (d₁ + 1 + v) * g 5 : ℕ) : ℤ) = ((c₁ * g 4 + d₁ * g 5 : ℕ) : ℤ) := by
          exact_mod_cast hrep_alt.trans e2.symm
        push_cast at this ⊢; linarith only [this]
      obtain ⟨t, ht1, ht2⟩ := cLo_cHi_dvd_of_mul_eq hS 2 hmul
      have ht_pos : 1 ≤ t := by
        have h1 : (0 : ℤ) < t * (cHi6 g 2 : ℤ) := by omega
        have h2 : (0 : ℤ) < (cHi6 g 2 : ℤ) := by exact_mod_cast cHi_pos (k := 3) hS 2
        nlinarith only [h1, h2]
      have hc1_lt : (c₁ : ℤ) < (cLo6 g 2 : ℤ) := by exact_mod_cast hrep1_2.1
      nlinarith only [ht1, ht_pos, hc1_lt]
    refine ⟨⟨hD_bK, hD_dK, hD_a1, hD_c1⟩, ?_⟩
    intro r₁ r₂ hr12 hr2K hnoj xr1 γr1 ηr1 xr2 γr2 ηr2 hxr1 hrepr1 hxr2 hrepr2
    obtain ⟨hγ_lin, hη_lin⟩ := X_segment_linear hS hwalk (by omega) hr2K hnoj hxr1 hrepr1 hxr2 hrepr2
    have hη1_pos : 1 ≤ ηr1 := by omega
    have hγ2_pos : 1 ≤ γr2 := by omega
    obtain ⟨h1n0, h1n1, h1n4, h1n5⟩ := X_excludes_outside hS (hwalk.2 r₁ (by omega)) hxr1
    obtain ⟨h2n0, h2n1, h2n4, h2n5⟩ := X_excludes_outside hS (hwalk.2 r₂ hr2K) hxr2
    constructor
    · by_contra hnot
      obtain ⟨m, hmH, hmeq⟩ := (hdual_up ![0, ηr1 - 1, 0]).mpr hnot
      simp only [W_UP, dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, zero_mul, zero_add, add_zero] at hmeq
      have hx_eq : (γr1 + 1) * g 2 + m = xr1 := by
        have e1 : γr1 * g 2 + ηr1 * g 3 = xr1 := hrepr1.2.2
        have hη : ηr1 * g 3 = (ηr1 - 1) * g 3 + g 3 := by
          have : ηr1 = (ηr1 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hγ : (γr1 + 1) * g 2 = γr1 * g 2 + g 2 := by ring
        omega
      have hm_no : ∀ j : Fin 6, j ∉ matchedPairK (k := 3) 1 → ¬ IntMem H ((m : ℤ) - g j) := by
        intro j hj ⟨w, hwH, hweq⟩
        have hjc : j = 0 ∨ j = 1 ∨ j = 4 ∨ j = 5 := by
          fin_cases j <;> simp [matchedPair, matchedPairK] at hj ⊢
        have hm' : IntMem H ((xr1 : ℤ) - g j) :=
          ⟨(γr1 + 1) * g 2 + w, H.add_mem (H.nsmul_mem (hS.gen_mem 2) _) hwH, by omega⟩
        rcases hjc with rfl | rfl | rfl | rfl
        · exact h1n0 hm'
        · exact h1n1 hm'
        · exact h1n4 hm'
        · exact h1n5 hm'
      obtain ⟨u, v, huv⟩ := (mem_pairSubmonoid_iff (k := 3) g 1).mp
        (mem_pairSubmonoid_of_excludes_outside (k := 3) hS 1 hmH hm_no)
      have hmul : (((γr1 + 1 + u : ℕ) : ℤ) - (γr1 : ℤ)) * g 2 = ((ηr1 : ℤ) - (v : ℤ)) * g 3 := by
        have e1 : γr1 * g 2 + ηr1 * g 3 = xr1 := hrepr1.2.2
        change u * g 2 + v * g 3 = m at huv
        have : (((γr1 + 1 + u) * g 2 + v * g 3 : ℕ) : ℤ) = ((γr1 * g 2 + ηr1 * g 3 : ℕ) : ℤ) := by
          exact_mod_cast (show (γr1 + 1 + u) * g 2 + v * g 3 = γr1 * g 2 + ηr1 * g 3 by linarith only [hx_eq, huv, e1])
        push_cast at this ⊢; linarith only [this]
      obtain ⟨t, ht1, ht2⟩ := cLo_cHi_dvd_of_mul_eq hS 1 hmul
      have ht_pos : 1 ≤ t := by
        have h1 : (0 : ℤ) < t * (cLo6 g 1 : ℤ) := by omega
        have h2 : (0 : ℤ) < (cLo6 g 1 : ℤ) := by
          have : 0 < cHi6 g 1 := cHi_pos (k := 3) hS 1; have : cHi6 g 1 < cLo6 g 1 := cHi_lt_cLo (k := 3) hS 1; omega
        nlinarith only [h1, h2]
      have hη_lt : (ηr1 : ℤ) < (cHi6 g 1 : ℤ) := by exact_mod_cast hrepr1.2.1
      nlinarith only [ht2, ht_pos, hη_lt]
    · by_contra hnot
      obtain ⟨m, hmH, hmeq⟩ := (hdual_dn ![0, γr2 - 1, 0]).mpr hnot
      simp only [W_DN, dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, zero_mul, zero_add, add_zero] at hmeq
      have hx_eq : m + (ηr2 + 1) * g 3 = xr2 := by
        have e2 : γr2 * g 2 + ηr2 * g 3 = xr2 := hrepr2.2.2
        have hγ : γr2 * g 2 = (γr2 - 1) * g 2 + g 2 := by
          have : γr2 = (γr2 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hη : (ηr2 + 1) * g 3 = ηr2 * g 3 + g 3 := by ring
        omega
      have hm_no : ∀ j : Fin 6, j ∉ matchedPairK (k := 3) 1 → ¬ IntMem H ((m : ℤ) - g j) := by
        intro j hj ⟨w, hwH, hweq⟩
        have hjc : j = 0 ∨ j = 1 ∨ j = 4 ∨ j = 5 := by
          fin_cases j <;> simp [matchedPair, matchedPairK] at hj ⊢
        have hm' : IntMem H ((xr2 : ℤ) - g j) :=
          ⟨w + (ηr2 + 1) * g 3, H.add_mem hwH (H.nsmul_mem (hS.gen_mem 3) _), by omega⟩
        rcases hjc with rfl | rfl | rfl | rfl
        · exact h2n0 hm'
        · exact h2n1 hm'
        · exact h2n4 hm'
        · exact h2n5 hm'
      obtain ⟨u, v, huv⟩ := (mem_pairSubmonoid_iff (k := 3) g 1).mp
        (mem_pairSubmonoid_of_excludes_outside (k := 3) hS 1 hmH hm_no)
      have hmul : ((γr2 : ℤ) - (u : ℤ)) * g 2 = (((ηr2 + 1 + v : ℕ) : ℤ) - (ηr2 : ℤ)) * g 3 := by
        have e2 : γr2 * g 2 + ηr2 * g 3 = xr2 := hrepr2.2.2
        change u * g 2 + v * g 3 = m at huv
        have : ((u * g 2 + (ηr2 + 1 + v) * g 3 : ℕ) : ℤ) = ((γr2 * g 2 + ηr2 * g 3 : ℕ) : ℤ) := by
          exact_mod_cast (show u * g 2 + (ηr2 + 1 + v) * g 3 = γr2 * g 2 + ηr2 * g 3 by linarith only [hx_eq, huv, e2])
        push_cast at this ⊢; linarith only [this]
      obtain ⟨t, ht1, ht2⟩ := cLo_cHi_dvd_of_mul_eq hS 1 hmul
      have ht_pos : 1 ≤ t := by
        have h1 : (0 : ℤ) < t * (cHi6 g 1 : ℤ) := by omega
        have h2 : (0 : ℤ) < (cHi6 g 1 : ℤ) := by exact_mod_cast cHi_pos (k := 3) hS 1
        nlinarith only [h1, h2]
      have hγ_lt : (γr2 : ℤ) < (cLo6 g 1 : ℤ) := by exact_mod_cast hrepr2.1
      nlinarith only [ht1, ht_pos, hγ_lt]
  -- Part (4): `F ∈ H` Herzog Wall
  have hpart4 : ∀ r : ℕ, r < K →
      ∀ cr dr xr γr ηr A B C : ℕ,
        IsUnwrappedRep6 g 2 (h₁ + r * δ) cr dr →
        (xr : ℤ) = W05 g F (h₁ + r * δ) → IsUnwrappedRep6 g 1 xr γr ηr →
        1 ≤ A → A * g 1 = B * g 3 + C * g 5 →
        ¬ (B ≤ ηr ∧ C ≤ dr) ∧ ¬ (B = ηr + 1 ∧ C + 1 ≤ dr ∧ 1 ≤ γr) := by
    intro r hr cr dr xr γr ηr A B C hrepr hxr hrepXr hA hrel
    have hhr := hwalk.2 r hr
    obtain ⟨hcr_pos, hdr_pos⟩ := (B0145_rep_pos hS hhr).2 cr dr hrepr
    have hhr_z : (cr : ℤ) * g 4 + (dr : ℤ) * g 5 = ((h₁ + r * δ : ℕ) : ℤ) := by
      exact_mod_cast hrepr.2.2
    have hxr_z : (γr : ℤ) * g 2 + (ηr : ℤ) * g 3 = (xr : ℤ) := by exact_mod_cast hrepXr.2.2
    have hrel_z : (A : ℤ) * g 1 = (B : ℤ) * g 3 + (C : ℤ) * g 5 := by exact_mod_cast hrel
    have hs0z : (g 1 : ℤ) = (g 0 : ℤ) + δ := by exact_mod_cast hs0
    have hs1z : (g 3 : ℤ) = (g 2 : ℤ) + δ := by exact_mod_cast hs1
    have hs2z : (g 5 : ℤ) = (g 4 : ℤ) + δ := by exact_mod_cast hs2
    unfold W05 at hxr
    constructor
    · rintro ⟨hB, hC⟩
      apply hS.symmetric.greatest_gap.1
      refine ⟨(A - 1) * g 1 + γr * g 2 + (ηr - B) * g 3 + (cr - 1) * g 4 + (dr - C) * g 5,
        by simpa only [zero_mul, zero_add] using
          linComb_mem hS 0 (A - 1) γr (ηr - B) (cr - 1) (dr - C), ?_⟩
      have _c0 : ((A - 1 : ℕ) : ℤ) = (A : ℤ) - 1 := by omega
      have _c1 : ((ηr - B : ℕ) : ℤ) = (ηr : ℤ) - B := by omega
      have _c2 : ((cr - 1 : ℕ) : ℤ) = (cr : ℤ) - 1 := by omega
      have _c3 : ((dr - C : ℕ) : ℤ) = (dr : ℤ) - C := by omega
      push_cast; simp only [_c0, _c1, _c2, _c3, hs0z, hs1z, hs2z] at hhr_z hxr_z hrel_z hxr ⊢
      ring_nf at hhr_z hxr_z hrel_z hxr ⊢; linarith only [hhr_z, hxr_z, hrel_z, hxr]
    · rintro ⟨hB, hC, hγ1⟩
      apply hS.symmetric.greatest_gap.1
      refine ⟨(A - 1) * g 1 + (γr - 1) * g 2 + cr * g 4 + (dr - 1 - C) * g 5,
        by simpa only [zero_mul, zero_add, add_zero] using
          linComb_mem hS 0 (A - 1) (γr - 1) 0 cr (dr - 1 - C), ?_⟩
      have _c0 : ((A - 1 : ℕ) : ℤ) = (A : ℤ) - 1 := by omega
      have _c1 : ((γr - 1 : ℕ) : ℤ) = (γr : ℤ) - 1 := by omega
      have _c2 : ((dr - 1 - C : ℕ) : ℤ) = (dr : ℤ) - 1 - C := by omega
      have hBz : (B : ℤ) = (ηr : ℤ) + 1 := by exact_mod_cast hB
      push_cast; simp only [_c0, _c1, _c2, hBz, hs0z, hs1z, hs2z] at hhr_z hxr_z hrel_z hxr ⊢
      ring_nf at hhr_z hxr_z hrel_z hxr ⊢; linarith only [hhr_z, hxr_z, hrel_z, hxr]
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-! ### Proposition 6.2: Universal Cross-Edge Stop Kill (`K ≤ 1`) -/

/-- Proposition 6.2 (`prop:c_kill`): every maximal two-pair walk in `B0145 g`
with a Type-C stop at either end satisfies `K ≤ 1`. -/
theorem proposition_6_2_c_kill_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h₁ K : ℕ}
    (hwalk : IsMaximalWalk (B0145 g) δ h₁ K)
    (hC : lowerStopType H g δ h₁ 0 2 = StopType.C ∨
          upperStopType H g δ h₁ K 0 2 = StopType.C) :
    K ≤ 1 := by
  by_contra hK2
  have hK : 2 ≤ K := by omega
  have hcont := hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hh2 : h₁ + δ ∈ B0145 g := by simpa using hcont.2 1 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  have hhKm1 : h₁ + (K - 2) * δ ∈ B0145 g := hcont.2 (K - 2) (by omega)
  obtain ⟨a₁, b₁, hrep1_0, ha1, hb1⟩ := (B0145_reps hS hh1).1
  obtain ⟨c₁, d₁, hrep1_2, hc1, hd1⟩ := (B0145_reps hS hh1).2.1
  obtain ⟨aK, bK, hrepK_0, haK, hbK⟩ := (B0145_reps hS hhK).1
  obtain ⟨cK, dK, hrepK_2, hcK, hdK⟩ := (B0145_reps hS hhK).2.1
  have habs : absentPair 0 2 = 1 := by decide
  rcases hC with hloC | hhiC
  · -- Lower Type-C stop at `h₀ = h₁ - δ`
    have hloC' : IsLowerStopC H g δ h₁ 0 2 1 := by
      unfold lowerStopType at hloC; rw [habs] at hloC
      by_cases hA : IsLowerStopA H g δ h₁ 1
      · simp [hA] at hloC
      · by_cases hC' : IsLowerStopC H g δ h₁ 0 2 1
        · exact hC'
        · simp [hA, hC'] at hloC
    obtain ⟨hnoA, u, hu, v, hv, hce⟩ := hloC'
    have hno3_h0 : ¬ IntMem H ((h₁ : ℤ) - δ - g 3) := hnoA
    obtain ⟨hδle, h0_eq0, h0_eq2, hh0_mem, hno2_h0, hno05_h0, hno14_h0⟩ :=
      B0145_h0_basics hS hh1 hrep1_0 hrep1_2
    have h2_nc := (B0145_spec hS hh2).2.2.2.2.2.2.2
    have h1_nc := (B0145_spec hS hh1).2.2.2.2.2.2.2
    simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu hv
    have hor : IntMem H ((h₁ : ℤ) - δ - g 1 - g 5) ∨ IntMem H ((h₁ : ℤ) - δ - g 0 - g 4) := by
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact Or.inr hce
      · exact (hno05_h0 hce).elim
      · exact (hno14_h0 hce).elim
      · exact Or.inl hce
    rcases hor with h15 | h04
    · -- `h₀ - g 1 - g 5 ∈ H`
      obtain ⟨m, hmH, hmeq⟩ := h15
      obtain ⟨x, hx⟩ := mem_H_weightedDegree hS hmH
      have hx0 : x 0 = 0 := by
        by_contra hne; apply hno05_h0
        obtain ⟨w, hwH, hweq⟩ := sub_gen_of_weightedDegree_pos hS hx (j := 0) (by omega)
        exact ⟨w + g 1, H.add_mem hwH (hS.gen_mem 1), by omega⟩
      have hx2 : x 2 = 0 := by
        by_contra hne; apply hno2_h0
        obtain ⟨w, hwH, hweq⟩ := sub_gen_of_weightedDegree_pos hS hx (j := 2) (by omega)
        exact ⟨w + g 1 + g 5, H.add_mem (H.add_mem hwH (hS.gen_mem 1)) (hS.gen_mem 5), by omega⟩
      have hx3 : x 3 = 0 := by
        by_contra hne; apply hno3_h0
        obtain ⟨w, hwH, hweq⟩ := sub_gen_of_weightedDegree_pos hS hx (j := 3) (by omega)
        exact ⟨w + g 1 + g 5, H.add_mem (H.add_mem hwH (hS.gen_mem 1)) (hS.gen_mem 5), by omega⟩
      have hx4 : x 4 = 0 := by
        by_contra hne; apply hno14_h0
        obtain ⟨w, hwH, hweq⟩ := sub_gen_of_weightedDegree_pos hS hx (j := 4) (by omega)
        exact ⟨w + g 5, H.add_mem hwH (hS.gen_mem 5), by omega⟩
      have hh0_up : (((x 1 + 1) * g 1 + 0 * g 3 + (x 5 + 1) * g 5 : ℕ) : ℤ) = (h₁ : ℤ) - δ := by
        rw [weightedDegree_fin6, hx0, hx2, hx3, hx4] at hx
        simp only [zero_mul, zero_add, add_zero] at hx
        have hmz : (x 1 : ℤ) * g 1 + (x 5 : ℤ) * g 5 = (m : ℤ) := by exact_mod_cast hx
        push_cast; linarith only [hmz, hmeq]
      have hax := (lemma_2_5_axis_uncond_proved hS hK (Or.inl hcont)).1
        a₁ b₁ c₁ d₁ (x 1 + 1) 0 (x 5 + 1) hrep1_0 hrep1_2 hh0_up
      have hp_le : x 1 + 1 ≤ b₁ := hax.1
      have hs_le : x 5 + 1 ≤ d₁ := hax.2.1
      -- `h₂ = 2 h₁ - h₀ = a₁ g 0 + (b₁ - (x 1 + 1)) g 1 + c₁ g 4 + (d₁ - (x 5 + 1)) g 5` -> `(0, 4)` edge in `h₂`!
      apply h2_nc 0 (by decide) 4 (by decide)
      refine ⟨(a₁ - 1) * g 0 + (b₁ - (x 1 + 1)) * g 1 + (c₁ - 1) * g 4 + (d₁ - (x 5 + 1)) * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using
          linComb_mem hS (a₁ - 1) (b₁ - (x 1 + 1)) 0 0 (c₁ - 1) (d₁ - (x 5 + 1)), ?_⟩
      have e0 : (a₁ : ℤ) * g 0 + (b₁ : ℤ) * g 1 = h₁ := by exact_mod_cast hrep1_0.2.2
      have e2 : (c₁ : ℤ) * g 4 + (d₁ : ℤ) * g 5 = h₁ := by exact_mod_cast hrep1_2.2.2
      have _c0 : ((a₁ - 1 : ℕ) : ℤ) = (a₁ : ℤ) - 1 := by omega
      have _c1 : ((b₁ - (x 1 + 1) : ℕ) : ℤ) = (b₁ : ℤ) - x 1 - 1 := by omega
      have _c2 : ((c₁ - 1 : ℕ) : ℤ) = (c₁ : ℤ) - 1 := by omega
      have _c3 : ((d₁ - (x 5 + 1) : ℕ) : ℤ) = (d₁ : ℤ) - x 5 - 1 := by omega
      push_cast at hh0_up ⊢; simp only [_c0, _c1, _c2, _c3]; ring_nf at e0 e2 hh0_up ⊢
      linarith only [e0, e2, hh0_up]
    · -- `h₀ - g 0 - g 4 ∈ H`
      obtain ⟨m, hmH, hmeq⟩ := h04
      obtain ⟨x, hx⟩ := mem_H_weightedDegree hS hmH
      have hx1 : x 1 = 0 := by
        by_contra hne; apply hno14_h0
        obtain ⟨w, hwH, hweq⟩ := sub_gen_of_weightedDegree_pos hS hx (j := 1) (by omega)
        exact ⟨w + g 0, H.add_mem hwH (hS.gen_mem 0), by omega⟩
      have hx2 : x 2 = 0 := by
        by_contra hne; apply hno2_h0
        obtain ⟨w, hwH, hweq⟩ := sub_gen_of_weightedDegree_pos hS hx (j := 2) (by omega)
        exact ⟨w + g 0 + g 4, H.add_mem (H.add_mem hwH (hS.gen_mem 0)) (hS.gen_mem 4), by omega⟩
      have hx3 : x 3 = 0 := by
        by_contra hne; apply hno3_h0
        obtain ⟨w, hwH, hweq⟩ := sub_gen_of_weightedDegree_pos hS hx (j := 3) (by omega)
        exact ⟨w + g 0 + g 4, H.add_mem (H.add_mem hwH (hS.gen_mem 0)) (hS.gen_mem 4), by omega⟩
      have hx5 : x 5 = 0 := by
        by_contra hne; apply hno05_h0
        obtain ⟨w, hwH, hweq⟩ := sub_gen_of_weightedDegree_pos hS hx (j := 5) (by omega)
        exact ⟨w + g 4, H.add_mem hwH (hS.gen_mem 4), by omega⟩
      have hh0_dn : (x 0 + 1) * g 0 + (x 4 + 1) * g 4 = h₁ - δ := by
        rw [weightedDegree_fin6, hx1, hx2, hx3, hx5] at hx
        simp only [zero_mul, zero_add, add_zero] at hx
        have hm : m + g 0 + g 4 = h₁ - δ := by omega
        linarith only [hx, hm]
      have hx0_le : x 0 + 1 ≤ a₁ := by
        by_contra hgt
        -- `(b₁ - 1) g 1 = (x 0 - a₁) g 0 + (x 4 + 1) g 4` -> `(1, 4)` cross-edge in `h₁`!
        have hb1_ge2 : 2 ≤ b₁ := by
          by_contra h1
          have hb1_1 : b₁ = 1 := by omega
          rw [hb1_1, Nat.sub_self, zero_mul, add_zero] at h0_eq0
          have hmul : (a₁ + 1) * g 0 = (x 0 + 1) * g 0 + (x 4 + 1) * g 4 := by omega
          have hgt0 : 0 < (x 4 + 1) * g 4 := Nat.mul_pos (by omega) (hS.gen_pos 4)
          have : (a₁ + 1) * g 0 ≤ (x 0 + 1) * g 0 := Nat.mul_le_mul_right _ (by omega)
          omega
        apply h1_nc 1 (by decide) 4 (by decide)
        refine ⟨(a₁ + (x 0 - a₁)) * g 0 + x 4 * g 4, pair_lin_mem hS 0 4 _ _, ?_⟩
        have e0 : a₁ * g 0 + b₁ * g 1 = h₁ := hrep1_0.2.2
        have hsub_b : b₁ * g 1 = (b₁ - 1) * g 1 + g 1 := by
          have : b₁ = (b₁ - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hsub_x0 : (x 0 + 1) * g 0 = (a₁ + 1) * g 0 + (x 0 - a₁) * g 0 := by
          have : x 0 + 1 = (a₁ + 1) + (x 0 - a₁) := by omega
          conv_lhs => rw [this, add_mul]
        have hrel_b : (b₁ - 1) * g 1 = (x 0 - a₁) * g 0 + (x 4 + 1) * g 4 := by omega
        have hx4' : (x 4 + 1) * g 4 = x 4 * g 4 + g 4 := by ring
        have ha_add : (a₁ + (x 0 - a₁)) * g 0 = a₁ * g 0 + (x 0 - a₁) * g 0 := add_mul _ _ _
        omega
      have hx4_le : x 4 + 1 ≤ c₁ := by
        by_contra hgt
        have hd1_ge2 : 2 ≤ d₁ := by
          by_contra h1
          have hd1_1 : d₁ = 1 := by omega
          rw [hd1_1, Nat.sub_self, zero_mul, add_zero] at h0_eq2
          have hmul : (c₁ + 1) * g 4 = (x 0 + 1) * g 0 + (x 4 + 1) * g 4 := by omega
          have hgt0 : 0 < (x 0 + 1) * g 0 := Nat.mul_pos (by omega) (hS.gen_pos 0)
          have : (c₁ + 1) * g 4 ≤ (x 4 + 1) * g 4 := Nat.mul_le_mul_right _ (by omega)
          omega
        apply h1_nc 0 (by decide) 5 (by decide)
        refine ⟨x 0 * g 0 + (c₁ + (x 4 - c₁)) * g 4, pair_lin_mem hS 0 4 _ _, ?_⟩
        have e2 : c₁ * g 4 + d₁ * g 5 = h₁ := hrep1_2.2.2
        have hsub_d : d₁ * g 5 = (d₁ - 1) * g 5 + g 5 := by
          have : d₁ = (d₁ - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hsub_x4 : (x 4 + 1) * g 4 = (c₁ + 1) * g 4 + (x 4 - c₁) * g 4 := by
          have : x 4 + 1 = (c₁ + 1) + (x 4 - c₁) := by omega
          conv_lhs => rw [this, add_mul]
        have hrel_d : (d₁ - 1) * g 5 = (x 0 + 1) * g 0 + (x 4 - c₁) * g 4 := by omega
        have hx0' : (x 0 + 1) * g 0 = x 0 * g 0 + g 0 := by ring
        have hc_add : (c₁ + (x 4 - c₁)) * g 4 = c₁ * g 4 + (x 4 - c₁) * g 4 := add_mul _ _ _
        omega
      -- `h₂ = 2 h₁ - h₀ = (a₁ - (x 0 + 1)) g 0 + b₁ g 1 + (c₁ - (x 4 + 1)) g 4 + d₁ g 5` -> `(1, 5)` edge in `h₂`!
      apply h2_nc 1 (by decide) 5 (by decide)
      refine ⟨(a₁ - (x 0 + 1)) * g 0 + (b₁ - 1) * g 1 + (c₁ - (x 4 + 1)) * g 4 + (d₁ - 1) * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using
          linComb_mem hS (a₁ - (x 0 + 1)) (b₁ - 1) 0 0 (c₁ - (x 4 + 1)) (d₁ - 1), ?_⟩
      have e0 : (a₁ : ℤ) * g 0 + (b₁ : ℤ) * g 1 = h₁ := by exact_mod_cast hrep1_0.2.2
      have e2 : (c₁ : ℤ) * g 4 + (d₁ : ℤ) * g 5 = h₁ := by exact_mod_cast hrep1_2.2.2
      have hh0z : ((x 0 + 1 : ℕ) : ℤ) * g 0 + ((x 4 + 1 : ℕ) : ℤ) * g 4 = (h₁ : ℤ) - δ := by
        have : ((h₁ - δ : ℕ) : ℤ) = (h₁ : ℤ) - δ := by omega
        rw [← this]; exact_mod_cast hh0_dn
      have _c0 : ((a₁ - (x 0 + 1) : ℕ) : ℤ) = (a₁ : ℤ) - x 0 - 1 := by omega
      have _c1 : ((b₁ - 1 : ℕ) : ℤ) = (b₁ : ℤ) - 1 := by omega
      have _c2 : ((c₁ - (x 4 + 1) : ℕ) : ℤ) = (c₁ : ℤ) - x 4 - 1 := by omega
      have _c3 : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
      push_cast at hh0z ⊢; simp only [_c0, _c1, _c2, _c3]; ring_nf at e0 e2 hh0z ⊢
      linarith only [e0, e2, hh0z]
  · -- Upper Type-C stop at `h_{K+1} = h₁ + K * δ`
    have hhiC' : IsUpperStopC H g δ h₁ K 0 2 1 := by
      unfold upperStopType at hhiC; rw [habs] at hhiC
      by_cases hA : IsUpperStopA H g δ h₁ K 1
      · simp [hA] at hhiC
      · by_cases hC' : IsUpperStopC H g δ h₁ K 0 2 1
        · exact hC'
        · simp [hA, hC'] at hhiC
    obtain ⟨hnoA, u, hu, v, hv, hce⟩ := hhiC'
    have hno2_hK1 : ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 2) := hnoA
    obtain ⟨hK1_eq0, hK1_eq2, hhK1_mem, hno3_hK1, hno05_hK1, hno14_hK1⟩ :=
      B0145_hK1_basics hS (by omega) hhK hrepK_0 hrepK_2
    have hKm1_nc := (B0145_spec hS hhKm1).2.2.2.2.2.2.2
    have hK_nc := (B0145_spec hS hhK).2.2.2.2.2.2.2
    simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu hv
    have hor : IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 0 - g 4) ∨
               IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 1 - g 5) := by
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact Or.inl hce
      · exact (hno05_hK1 hce).elim
      · exact (hno14_hK1 hce).elim
      · exact Or.inr hce
    have hKstep : (K - 2) * δ + δ = (K - 1) * δ := by
      have : K - 1 = (K - 2) + 1 := by omega
      conv_rhs => rw [this, add_mul, one_mul]
    have hKstep' : (K - 1) * δ + δ = K * δ := by
      have : K = (K - 1) + 1 := by omega
      conv_rhs => rw [this, add_mul, one_mul]
    rcases hor with h04 | h15
    · -- `h_{K+1} - g 0 - g 4 ∈ H`
      obtain ⟨m, hmH, hmeq⟩ := h04
      obtain ⟨x, hx⟩ := mem_H_weightedDegree hS hmH
      have hx1 : x 1 = 0 := by
        by_contra hne; apply hno14_hK1
        obtain ⟨w, hwH, hweq⟩ := sub_gen_of_weightedDegree_pos hS hx (j := 1) (by omega)
        exact ⟨w + g 0, H.add_mem hwH (hS.gen_mem 0), by omega⟩
      have hx2 : x 2 = 0 := by
        by_contra hne; apply hno2_hK1
        obtain ⟨w, hwH, hweq⟩ := sub_gen_of_weightedDegree_pos hS hx (j := 2) (by omega)
        exact ⟨w + g 0 + g 4, H.add_mem (H.add_mem hwH (hS.gen_mem 0)) (hS.gen_mem 4), by omega⟩
      have hx3 : x 3 = 0 := by
        by_contra hne; apply hno3_hK1
        obtain ⟨w, hwH, hweq⟩ := sub_gen_of_weightedDegree_pos hS hx (j := 3) (by omega)
        exact ⟨w + g 0 + g 4, H.add_mem (H.add_mem hwH (hS.gen_mem 0)) (hS.gen_mem 4), by omega⟩
      have hx5 : x 5 = 0 := by
        by_contra hne; apply hno05_hK1
        obtain ⟨w, hwH, hweq⟩ := sub_gen_of_weightedDegree_pos hS hx (j := 5) (by omega)
        exact ⟨w + g 4, H.add_mem hwH (hS.gen_mem 4), by omega⟩
      have hhK1_dn : (x 0 + 1) * g 0 + 0 * g 2 + (x 4 + 1) * g 4 = h₁ + K * δ := by
        rw [weightedDegree_fin6, hx1, hx2, hx3, hx5] at hx
        simp only [zero_mul, zero_add, add_zero] at hx
        have hm : m + g 0 + g 4 = h₁ + K * δ := by omega
        linarith only [hx, hm]
      have hax := (lemma_2_5_axis_uncond_proved hS hK (Or.inl hcont)).2
        aK bK cK dK (x 0 + 1) 0 (x 4 + 1) hrepK_0 hrepK_2 hhK1_dn
      have hp_le : x 0 + 1 ≤ aK := hax.1
      have hs_le : x 4 + 1 ≤ cK := hax.2.1
      -- `h_{K-1} = 2 h_K - h_{K+1}` -> `(1, 5)` cross-edge in `h_{K-1}`!
      apply hKm1_nc 1 (by decide) 5 (by decide)
      refine ⟨(aK - (x 0 + 1)) * g 0 + (bK - 1) * g 1 + (cK - (x 4 + 1)) * g 4 + (dK - 1) * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using
          linComb_mem hS (aK - (x 0 + 1)) (bK - 1) 0 0 (cK - (x 4 + 1)) (dK - 1), ?_⟩
      have e0 : (aK : ℤ) * g 0 + (bK : ℤ) * g 1 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_0.2.2
      have e2 : (cK : ℤ) * g 4 + (dK : ℤ) * g 5 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_2.2.2
      have hK1z : ((x 0 + 1 : ℕ) : ℤ) * g 0 + ((x 4 + 1 : ℕ) : ℤ) * g 4 = ((h₁ + K * δ : ℕ) : ℤ) := by
        exact_mod_cast (show (x 0 + 1) * g 0 + (x 4 + 1) * g 4 = h₁ + K * δ by omega)
      have _c0 : ((aK - (x 0 + 1) : ℕ) : ℤ) = (aK : ℤ) - x 0 - 1 := by omega
      have _c1 : ((bK - 1 : ℕ) : ℤ) = (bK : ℤ) - 1 := by omega
      have _c2 : ((cK - (x 4 + 1) : ℕ) : ℤ) = (cK : ℤ) - x 4 - 1 := by omega
      have _c3 : ((dK - 1 : ℕ) : ℤ) = (dK : ℤ) - 1 := by omega
      have _ck1 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
      have _ck2 : ((K - 2 : ℕ) : ℤ) = (K : ℤ) - 2 := by omega
      push_cast at e0 e2 hK1z ⊢; simp only [_c0, _c1, _c2, _c3, _ck1, _ck2] at e0 e2 ⊢
      ring_nf at e0 e2 hK1z ⊢; linarith only [e0, e2, hK1z]
    · -- `h_{K+1} - g 1 - g 5 ∈ H`
      obtain ⟨m, hmH, hmeq⟩ := h15
      obtain ⟨x, hx⟩ := mem_H_weightedDegree hS hmH
      have hx0 : x 0 = 0 := by
        by_contra hne; apply hno05_hK1
        obtain ⟨w, hwH, hweq⟩ := sub_gen_of_weightedDegree_pos hS hx (j := 0) (by omega)
        exact ⟨w + g 1, H.add_mem hwH (hS.gen_mem 1), by omega⟩
      have hx2 : x 2 = 0 := by
        by_contra hne; apply hno2_hK1
        obtain ⟨w, hwH, hweq⟩ := sub_gen_of_weightedDegree_pos hS hx (j := 2) (by omega)
        exact ⟨w + g 1 + g 5, H.add_mem (H.add_mem hwH (hS.gen_mem 1)) (hS.gen_mem 5), by omega⟩
      have hx3 : x 3 = 0 := by
        by_contra hne; apply hno3_hK1
        obtain ⟨w, hwH, hweq⟩ := sub_gen_of_weightedDegree_pos hS hx (j := 3) (by omega)
        exact ⟨w + g 1 + g 5, H.add_mem (H.add_mem hwH (hS.gen_mem 1)) (hS.gen_mem 5), by omega⟩
      have hx4 : x 4 = 0 := by
        by_contra hne; apply hno14_hK1
        obtain ⟨w, hwH, hweq⟩ := sub_gen_of_weightedDegree_pos hS hx (j := 4) (by omega)
        exact ⟨w + g 5, H.add_mem hwH (hS.gen_mem 5), by omega⟩
      have hhK1_up : (x 1 + 1) * g 1 + (x 5 + 1) * g 5 = h₁ + K * δ := by
        rw [weightedDegree_fin6, hx0, hx2, hx3, hx4] at hx
        simp only [zero_mul, zero_add, add_zero] at hx
        have hm : m + g 1 + g 5 = h₁ + K * δ := by omega
        linarith only [hx, hm]
      have hx1_le : x 1 + 1 ≤ bK := by
        by_contra hgt
        have haK_ge2 : 2 ≤ aK := by
          by_contra h1
          have haK_1 : aK = 1 := by omega
          rw [haK_1, Nat.sub_self, zero_mul, zero_add] at hK1_eq0
          have hmul : (bK + 1) * g 1 = (x 1 + 1) * g 1 + (x 5 + 1) * g 5 := by omega
          have hgt0 : 0 < (x 5 + 1) * g 5 := Nat.mul_pos (by omega) (hS.gen_pos 5)
          have : (bK + 1) * g 1 ≤ (x 1 + 1) * g 1 := Nat.mul_le_mul_right _ (by omega)
          omega
        apply hK_nc 0 (by decide) 5 (by decide)
        refine ⟨(bK + (x 1 - bK)) * g 1 + x 5 * g 5, pair_lin_mem hS 1 5 _ _, ?_⟩
        have e0 : aK * g 0 + bK * g 1 = h₁ + (K - 1) * δ := hrepK_0.2.2
        have hsub_a : aK * g 0 = (aK - 1) * g 0 + g 0 := by
          have : aK = (aK - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hsub_x1 : (x 1 + 1) * g 1 = (bK + 1) * g 1 + (x 1 - bK) * g 1 := by
          have : x 1 + 1 = (bK + 1) + (x 1 - bK) := by omega
          conv_lhs => rw [this, add_mul]
        have hrel_a : (aK - 1) * g 0 = (x 1 - bK) * g 1 + (x 5 + 1) * g 5 := by omega
        have hx5' : (x 5 + 1) * g 5 = x 5 * g 5 + g 5 := by ring
        have hb_add : (bK + (x 1 - bK)) * g 1 = bK * g 1 + (x 1 - bK) * g 1 := add_mul _ _ _
        omega
      have hx5_le : x 5 + 1 ≤ dK := by
        by_contra hgt
        have hcK_ge2 : 2 ≤ cK := by
          by_contra h1
          have hcK_1 : cK = 1 := by omega
          rw [hcK_1, Nat.sub_self, zero_mul, zero_add] at hK1_eq2
          have hmul : (dK + 1) * g 5 = (x 1 + 1) * g 1 + (x 5 + 1) * g 5 := by omega
          have hgt0 : 0 < (x 1 + 1) * g 1 := Nat.mul_pos (by omega) (hS.gen_pos 1)
          have : (dK + 1) * g 5 ≤ (x 5 + 1) * g 5 := Nat.mul_le_mul_right _ (by omega)
          omega
        apply hK_nc 1 (by decide) 4 (by decide)
        refine ⟨x 1 * g 1 + (dK + (x 5 - dK)) * g 5, pair_lin_mem hS 1 5 _ _, ?_⟩
        have e2 : cK * g 4 + dK * g 5 = h₁ + (K - 1) * δ := hrepK_2.2.2
        have hsub_c : cK * g 4 = (cK - 1) * g 4 + g 4 := by
          have : cK = (cK - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hsub_x5 : (x 5 + 1) * g 5 = (dK + 1) * g 5 + (x 5 - dK) * g 5 := by
          have : x 5 + 1 = (dK + 1) + (x 5 - dK) := by omega
          conv_lhs => rw [this, add_mul]
        have hrel_c : (cK - 1) * g 4 = (x 1 + 1) * g 1 + (x 5 - dK) * g 5 := by omega
        have hx1' : (x 1 + 1) * g 1 = x 1 * g 1 + g 1 := by ring
        have hd_add : (dK + (x 5 - dK)) * g 5 = dK * g 5 + (x 5 - dK) * g 5 := add_mul _ _ _
        omega
      -- `h_{K-1} = 2 h_K - h_{K+1}` -> `(0, 4)` cross-edge in `h_{K-1}`!
      apply hKm1_nc 0 (by decide) 4 (by decide)
      refine ⟨(aK - 1) * g 0 + (bK - (x 1 + 1)) * g 1 + (cK - 1) * g 4 + (dK - (x 5 + 1)) * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using
          linComb_mem hS (aK - 1) (bK - (x 1 + 1)) 0 0 (cK - 1) (dK - (x 5 + 1)), ?_⟩
      have e0 : (aK : ℤ) * g 0 + (bK : ℤ) * g 1 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_0.2.2
      have e2 : (cK : ℤ) * g 4 + (dK : ℤ) * g 5 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_2.2.2
      have hK1z : ((x 1 + 1 : ℕ) : ℤ) * g 1 + ((x 5 + 1 : ℕ) : ℤ) * g 5 = ((h₁ + K * δ : ℕ) : ℤ) := by
        exact_mod_cast hhK1_up
      have _c0 : ((aK - 1 : ℕ) : ℤ) = (aK : ℤ) - 1 := by omega
      have _c1 : ((bK - (x 1 + 1) : ℕ) : ℤ) = (bK : ℤ) - x 1 - 1 := by omega
      have _c2 : ((cK - 1 : ℕ) : ℤ) = (cK : ℤ) - 1 := by omega
      have _c3 : ((dK - (x 5 + 1) : ℕ) : ℤ) = (dK : ℤ) - x 5 - 1 := by omega
      have _ck1 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
      have _ck2 : ((K - 2 : ℕ) : ℤ) = (K : ℤ) - 2 := by omega
      push_cast at e0 e2 hK1z ⊢; simp only [_c0, _c1, _c2, _c3, _ck1, _ck2] at e0 e2 ⊢
      ring_nf at e0 e2 hK1z ⊢; linarith only [e0, e2, hK1z]

/-! ### Pair-swap symmetry `{0, 1} ↔ {4, 5}`, Type-B boundary, and Shared Corner Lemmas -/

private theorem sixConstantStep_swap02 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
    SixConstantStep H (g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false) F δ := by
  let τ := symPerm (Equiv.swap (0 : Fin 3) 2) false
  have hrange : Set.range (g ∘ τ) = Set.range g := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact ⟨τ i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨τ.symm i, by simp [τ]⟩
  refine
    { hk := hS.hk
      finite_complement := hS.finite_complement
      injective := hS.injective.comp τ.injective
      generates := by rw [hrange]; exact hS.generates
      minimal := by rw [hrange]; exact hS.minimal
      symmetric := hS.symmetric
      hδ := hS.hδ
      step := fun j => ?_ }
  fin_cases j
  · simpa [τ, symPerm, Equiv.swap_apply_def] using hS.step 2
  · simpa [τ, symPerm, Equiv.swap_apply_def] using hS.step 1
  · simpa [τ, symPerm, Equiv.swap_apply_def] using hS.step 0

/-- Membership in `B0145 g` from vertex/edge conditions (used for Type-B boundary and swap02). -/
private theorem mem_B0145_of_edges {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ}
    (hv0 : IntMem H ((h : ℤ) - g 0)) (hv1 : IntMem H ((h : ℤ) - g 1))
    (hv4 : IntMem H ((h : ℤ) - g 4)) (hv5 : IntMem H ((h : ℤ) - g 5))
    (hno2 : ¬ IntMem H ((h : ℤ) - g 2)) (hno3 : ¬ IntMem H ((h : ℤ) - g 3))
    (he01 : IntMem H ((h : ℤ) - g 0 - g 1)) (he45 : IntMem H ((h : ℤ) - g 4 - g 5))
    (hnc : ∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair 2, ¬ IntMem H ((h : ℤ) - g u - g v)) :
    h ∈ B0145 g := by
  have hface (u : Fin 6) : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {u} ↔ IntMem H ((h : ℤ) - g u) := by
    rw [signedDivisorFace_singleton_iff, hS.generates]
  have hf0 : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {0} := (hface 0).mpr hv0
  have hf1 : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {1} := (hface 1).mpr hv1
  have hf4 : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {4} := (hface 4).mpr hv4
  have hf5 : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {5} := (hface 5).mpr hv5
  have hnf2 : ¬ SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {2} := fun hm => hno2 ((hface 2).mp hm)
  have hnf3 : ¬ SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {3} := fun hm => hno3 ((hface 3).mp hm)
  have hfin6 (u : Fin 6) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by fin_cases u <;> simp
  have hv_all_fn : ∀ (v : GeneratorGraph.Vertex g h), v.val = 0 ∨ v.val = 1 ∨ v.val = 4 ∨ v.val = 5 := by
    intro v
    rcases hfin6 v.val with hv | hv | hv | hv | hv | hv
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
    · exact (hnf2 (hv ▸ v.property)).elim
    · exact (hnf3 (hv ▸ v.property)).elim
    · exact Or.inr (Or.inr (Or.inl hv))
    · exact Or.inr (Or.inr (Or.inr hv))
  have hadj01 : (GeneratorGraph.graph g h).Adj ⟨0, hf0⟩ ⟨1, hf1⟩ := by
    refine ⟨by simp, ?_⟩
    rw [signedDivisorFace_pair_iff _ g h (show (0 : Fin 6) ≠ 1 by decide), hS.generates]; exact he01
  have hadj45 : (GeneratorGraph.graph g h).Adj ⟨4, hf4⟩ ⟨5, hf5⟩ := by
    refine ⟨by simp, ?_⟩
    rw [signedDivisorFace_pair_iff _ g h (show (4 : Fin 6) ≠ 5 by decide), hS.generates]; exact he45
  have hno_adj_02 : ∀ (x y : GeneratorGraph.Vertex g h),
      x.val ∈ matchedPair 0 → y.val ∈ matchedPair 2 → ¬ (GeneratorGraph.graph g h).Adj x y := by
    intro x y hx hy hadj
    have hne : x.val ≠ y.val := fun heq => hadj.1 (Subtype.ext heq)
    have hpair := (signedDivisorFace_pair_iff _ g h hne).mp hadj.2
    have key : ∀ m : ℤ, IntMem (AddSubmonoid.closure (Set.range g)) m → IntMem H m :=
      fun m hm => by rwa [hS.generates] at hm
    exact hnc x.val hx y.val hy (key _ hpair)
  have hreach_stay0 : ∀ (x y : GeneratorGraph.Vertex g h),
      (GeneratorGraph.graph g h).Reachable x y → x.val ∈ matchedPair 0 → y.val ∈ matchedPair 0 := by
    intro x y hr hx
    obtain ⟨w⟩ := hr
    induction w with
    | nil => exact hx
    | @cons u v z hadj _ ih =>
      apply ih
      rcases hv_all_fn v with hv | hv | hv | hv
      · rw [hv]; decide
      · rw [hv]; decide
      · exact (hno_adj_02 u v hx (by rw [hv]; decide) hadj).elim
      · exact (hno_adj_02 u v hx (by rw [hv]; decide) hadj).elim
  have hreach_stay2 : ∀ (x y : GeneratorGraph.Vertex g h),
      (GeneratorGraph.graph g h).Reachable x y → x.val ∈ matchedPair 2 → y.val ∈ matchedPair 2 := by
    intro x y hr hx
    obtain ⟨w⟩ := hr
    induction w with
    | nil => exact hx
    | @cons u v z hadj _ ih =>
      apply ih
      rcases hv_all_fn v with hv | hv | hv | hv
      · exact (hno_adj_02 v u (by rw [hv]; decide) hx hadj.symm).elim
      · exact (hno_adj_02 v u (by rw [hv]; decide) hx hadj.symm).elim
      · rw [hv]; decide
      · rw [hv]; decide
  let C0 := (GeneratorGraph.graph g h).connectedComponentMk ⟨0, hf0⟩
  let C2 := (GeneratorGraph.graph g h).connectedComponentMk ⟨4, hf4⟩
  have hC0 : compVertices g h C0 = matchedPair 0 := by
    ext j; classical simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hj, hmk⟩
      have hr : (GeneratorGraph.graph g h).Reachable ⟨0, hf0⟩ ⟨j, hj⟩ :=
        SimpleGraph.ConnectedComponent.exact hmk.symm
      exact hreach_stay0 _ _ hr (show (0 : Fin 6) ∈ matchedPair 0 by decide)
    · intro hj
      simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact ⟨hf0, rfl⟩
      · exact ⟨hf1, SimpleGraph.ConnectedComponent.sound hadj01.symm.reachable⟩
  have hC2 : compVertices g h C2 = matchedPair 2 := by
    ext j; classical simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hj, hmk⟩
      have hr : (GeneratorGraph.graph g h).Reachable ⟨4, hf4⟩ ⟨j, hj⟩ :=
        SimpleGraph.ConnectedComponent.exact hmk.symm
      exact hreach_stay2 _ _ hr (show (4 : Fin 6) ∈ matchedPair 2 by decide)
    · intro hj
      simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact ⟨hf4, rfl⟩
      · exact ⟨hf5, SimpleGraph.ConnectedComponent.sound hadj45.symm.reachable⟩
  change compPartition g h = {matchedPair 0, matchedPair 2}
  ext A
  rw [mem_compPartition_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨C, rfl⟩
    obtain ⟨v, hv⟩ := C.exists_rep
    rcases hv_all_fn v with h0 | h1 | h4 | h5
    · left; have hveq : v = ⟨0, hf0⟩ := Subtype.ext h0; rw [← hv, hveq]; exact hC0
    · left; have hveq : v = ⟨1, hf1⟩ := Subtype.ext h1
      have hce : C = C0 := hv.symm.trans (by rw [hveq]; exact SimpleGraph.ConnectedComponent.sound hadj01.symm.reachable)
      rw [hce]; exact hC0
    · right; have hveq : v = ⟨4, hf4⟩ := Subtype.ext h4; rw [← hv, hveq]; exact hC2
    · right; have hveq : v = ⟨5, hf5⟩ := Subtype.ext h5
      have hce : C = C2 := hv.symm.trans (by rw [hveq]; exact SimpleGraph.ConnectedComponent.sound hadj45.symm.reachable)
      rw [hce]; exact hC2
  · rintro (rfl | rfl)
    · exact ⟨C0, hC0⟩
    · exact ⟨C2, hC2⟩

private theorem matchedPair_zero : matchedPair 0 = ({0, 1} : Finset (Fin 6)) := by decide

private theorem matchedPair_two : matchedPair 2 = ({4, 5} : Finset (Fin 6)) := by decide

private theorem mem_B0145_swap02 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hh : h ∈ B0145 g) :
    h ∈ B0145 (g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false) := by
  let g' := g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false
  have hS' := sixConstantStep_swap02 hS
  obtain ⟨_, hv0, hv1, hv4, hv5, hno2, hno3, hnc⟩ := B0145_spec hS hh
  obtain ⟨⟨a, b, hr0, ha1, hb1⟩, ⟨c, d, hr2, hc1, hd1⟩, _⟩ := B0145_reps hS hh
  have he01 : IntMem H ((h : ℤ) - g 0 - g 1) := by
    refine ⟨(a - 1) * g 0 + (b - 1) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
    have e0 : a * g 0 + b * g 1 = h := hr0.2.2
    have ha' : a * g 0 = (a - 1) * g 0 + g 0 := by
      have : a = (a - 1) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    have hb' : b * g 1 = (b - 1) * g 1 + g 1 := by
      have : b = (b - 1) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    omega
  have he45 : IntMem H ((h : ℤ) - g 4 - g 5) := by
    refine ⟨(c - 1) * g 4 + (d - 1) * g 5, pair_lin_mem hS 4 5 _ _, ?_⟩
    have e2 : c * g 4 + d * g 5 = h := hr2.2.2
    have hc' : c * g 4 = (c - 1) * g 4 + g 4 := by
      have : c = (c - 1) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    have hd' : d * g 5 = (d - 1) * g 5 + g 5 := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    omega
  have hg0 : g' 0 = g 4 := by simp [g', symPerm, Equiv.swap_apply_def]
  have hg1 : g' 1 = g 5 := by simp [g', symPerm, Equiv.swap_apply_def]
  have hg2 : g' 2 = g 2 := by simp [g', symPerm, Equiv.swap_apply_def]
  have hg3 : g' 3 = g 3 := by simp [g', symPerm, Equiv.swap_apply_def]
  have hg4 : g' 4 = g 0 := by simp [g', symPerm, Equiv.swap_apply_def]
  have hg5 : g' 5 = g 1 := by simp [g', symPerm, Equiv.swap_apply_def]
  change h ∈ B0145 g'
  apply mem_B0145_of_edges (g := g') hS'
    (by rw [hg0]; exact hv4) (by rw [hg1]; exact hv5)
    (by rw [hg4]; exact hv0) (by rw [hg5]; exact hv1)
    (by rw [hg2]; exact hno2) (by rw [hg3]; exact hno3)
    (by rw [hg0, hg1]; exact he45) (by rw [hg4, hg5]; exact he01)
  intro u hu v hv hm
  change IntMem H ((h : ℤ) - g' u - g' v) at hm
  simp only [matchedPair_zero, matchedPair_two, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · rw [hg0, hg4] at hm; apply hnc 0 (by decide) 4 (by decide); convert hm using 1; ring
  · rw [hg0, hg5] at hm; apply hnc 1 (by decide) 4 (by decide); convert hm using 1; ring
  · rw [hg1, hg4] at hm; apply hnc 0 (by decide) 5 (by decide); convert hm using 1; ring
  · rw [hg1, hg5] at hm; apply hnc 1 (by decide) 5 (by decide); convert hm using 1; ring

private theorem swap02_invol (g : Fin 6 → ℕ) :
    (g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false) ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false = g := by
  funext i; fin_cases i <;> simp [symPerm, Equiv.swap_apply_def]

private theorem mem_B0145_swap02_iff {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} :
    h ∈ B0145 (g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false) ↔ h ∈ B0145 g := by
  constructor
  · intro hh; have := mem_B0145_swap02 (sixConstantStep_swap02 hS) hh; rwa [swap02_invol] at this
  · exact mem_B0145_swap02 hS

private theorem maximalWalk_swap02 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (hwalk : IsMaximalWalk (B0145 g) δ h₁ K) :
    IsMaximalWalk (B0145 (g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false)) δ h₁ K := by
  refine ⟨⟨hwalk.1.1, fun r hr => (mem_B0145_swap02_iff hS).mpr (hwalk.1.2 r hr)⟩,
          fun h0 hh0 hm => hwalk.2.1 h0 hh0 ((mem_B0145_swap02_iff hS).mp hm),
          fun hm => hwalk.2.2 ((mem_B0145_swap02_iff hS).mp hm)⟩

private theorem lowerStopType_swap02 (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (δ h₁ : ℕ) :
    lowerStopType H (g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false) δ h₁ 0 2 =
    lowerStopType H g δ h₁ 0 2 := by
  let g' := g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false
  have hg0 : g' 0 = g 4 := by simp [g', symPerm, Equiv.swap_apply_def]
  have hg1 : g' 1 = g 5 := by simp [g', symPerm, Equiv.swap_apply_def]
  have hg3 : g' 3 = g 3 := by simp [g', symPerm, Equiv.swap_apply_def]
  have hg4 : g' 4 = g 0 := by simp [g', symPerm, Equiv.swap_apply_def]
  have hg5 : g' 5 = g 1 := by simp [g', symPerm, Equiv.swap_apply_def]
  have habs : absentPair 0 2 = 1 := by decide
  have hA : IsLowerStopA H g' δ h₁ 1 ↔ IsLowerStopA H g δ h₁ 1 := by
    unfold IsLowerStopA; change IntMem H ((h₁ : ℤ) - δ - g' 3) ↔ IntMem H ((h₁ : ℤ) - δ - g 3)
    rw [hg3]
  have hC : IsLowerStopC H g' δ h₁ 0 2 1 ↔ IsLowerStopC H g δ h₁ 0 2 1 := by
    unfold IsLowerStopC; rw [hA]; apply and_congr_right; intro _
    constructor
    · rintro ⟨u, hu, v, hv, hm⟩
      simp only [matchedPair_zero, matchedPair_two, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact ⟨0, by decide, 4, by decide, by rw [hg0, hg4] at hm; convert hm using 1; ring⟩
      · exact ⟨1, by decide, 4, by decide, by rw [hg0, hg5] at hm; convert hm using 1; ring⟩
      · exact ⟨0, by decide, 5, by decide, by rw [hg1, hg4] at hm; convert hm using 1; ring⟩
      · exact ⟨1, by decide, 5, by decide, by rw [hg1, hg5] at hm; convert hm using 1; ring⟩
    · rintro ⟨u, hu, v, hv, hm⟩
      simp only [matchedPair_zero, matchedPair_two, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact ⟨0, by decide, 4, by decide, by rw [hg0, hg4]; convert hm using 1; ring⟩
      · exact ⟨1, by decide, 4, by decide, by rw [hg1, hg4]; convert hm using 1; ring⟩
      · exact ⟨0, by decide, 5, by decide, by rw [hg0, hg5]; convert hm using 1; ring⟩
      · exact ⟨1, by decide, 5, by decide, by rw [hg1, hg5]; convert hm using 1; ring⟩
  unfold lowerStopType; rw [habs]
  classical exact if_congr hA rfl (if_congr hC rfl rfl)

private theorem upperStopType_swap02 (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (δ h₁ K : ℕ) :
    upperStopType H (g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false) δ h₁ K 0 2 =
    upperStopType H g δ h₁ K 0 2 := by
  let g' := g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false
  have hg0 : g' 0 = g 4 := by simp [g', symPerm, Equiv.swap_apply_def]
  have hg1 : g' 1 = g 5 := by simp [g', symPerm, Equiv.swap_apply_def]
  have hg2 : g' 2 = g 2 := by simp [g', symPerm, Equiv.swap_apply_def]
  have hg4 : g' 4 = g 0 := by simp [g', symPerm, Equiv.swap_apply_def]
  have hg5 : g' 5 = g 1 := by simp [g', symPerm, Equiv.swap_apply_def]
  have habs : absentPair 0 2 = 1 := by decide
  have hA : IsUpperStopA H g' δ h₁ K 1 ↔ IsUpperStopA H g δ h₁ K 1 := by
    unfold IsUpperStopA
    change IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g' 2) ↔ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 2)
    rw [hg2]
  have hC : IsUpperStopC H g' δ h₁ K 0 2 1 ↔ IsUpperStopC H g δ h₁ K 0 2 1 := by
    unfold IsUpperStopC; rw [hA]; apply and_congr_right; intro _
    constructor
    · rintro ⟨u, hu, v, hv, hm⟩
      simp only [matchedPair_zero, matchedPair_two, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact ⟨0, by decide, 4, by decide, by rw [hg0, hg4] at hm; convert hm using 1; ring⟩
      · exact ⟨1, by decide, 4, by decide, by rw [hg0, hg5] at hm; convert hm using 1; ring⟩
      · exact ⟨0, by decide, 5, by decide, by rw [hg1, hg4] at hm; convert hm using 1; ring⟩
      · exact ⟨1, by decide, 5, by decide, by rw [hg1, hg5] at hm; convert hm using 1; ring⟩
    · rintro ⟨u, hu, v, hv, hm⟩
      simp only [matchedPair_zero, matchedPair_two, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact ⟨0, by decide, 4, by decide, by rw [hg0, hg4]; convert hm using 1; ring⟩
      · exact ⟨1, by decide, 4, by decide, by rw [hg1, hg4]; convert hm using 1; ring⟩
      · exact ⟨0, by decide, 5, by decide, by rw [hg0, hg5]; convert hm using 1; ring⟩
      · exact ⟨1, by decide, 5, by decide, by rw [hg1, hg5]; convert hm using 1; ring⟩
  unfold upperStopType; rw [habs]
  classical exact if_congr hA rfl (if_congr hC rfl rfl)

private theorem lower_stopB_spec {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (hwalk : IsMaximalWalk (B0145 g) δ h₁ K)
    (hB : lowerStopType H g δ h₁ 0 2 = StopType.B)
    {a₁ b₁ c₁ d₁ : ℕ}
    (hrep0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hrep2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁) :
    ¬ IntMem H ((h₁ : ℤ) - δ - g 3) ∧
    (∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair 2, ¬ IntMem H ((h₁ : ℤ) - δ - g u - g v)) ∧
    (b₁ = 1 ∨ d₁ = 1) := by
  have habs : absentPair 0 2 = 1 := by decide
  have hnoA : ¬ IntMem H ((h₁ : ℤ) - δ - g 3) := by
    intro hA; unfold lowerStopType at hB; rw [habs] at hB
    have hA' : IsLowerStopA H g δ h₁ 1 := hA
    simp [hA'] at hB
  have hnc : ∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair 2, ¬ IntMem H ((h₁ : ℤ) - δ - g u - g v) := by
    intro u hu v hv hm
    unfold lowerStopType at hB; rw [habs] at hB
    have hA' : ¬ IsLowerStopA H g δ h₁ 1 := hnoA
    have hC' : IsLowerStopC H g δ h₁ 0 2 1 := ⟨hA', u, hu, v, hv, hm⟩
    simp [hA', hC'] at hB
  refine ⟨hnoA, hnc, ?_⟩
  have hh1 : h₁ ∈ B0145 g := by simpa using hwalk.1.2 0 hwalk.1.1
  obtain ⟨ha1, hb1⟩ := (B0145_rep_pos hS hh1).1 a₁ b₁ hrep0
  obtain ⟨hc1, hd1⟩ := (B0145_rep_pos hS hh1).2 c₁ d₁ hrep2
  obtain ⟨hδle, h0_eq0, h0_eq2, _, hno2, _, _⟩ := B0145_h0_basics hS hh1 hrep0 hrep2
  by_contra hne
  have hb2 : 2 ≤ b₁ := by omega
  have hd2 : 2 ≤ d₁ := by omega
  have h0z : ((h₁ - δ : ℕ) : ℤ) = (h₁ : ℤ) - δ := by omega
  have he01 : IntMem H (((h₁ - δ : ℕ) : ℤ) - g 0 - g 1) := by
    refine ⟨a₁ * g 0 + (b₁ - 2) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
    have hb' : (b₁ - 1) * g 1 = (b₁ - 2) * g 1 + g 1 := by
      have : b₁ - 1 = (b₁ - 2) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    have ha' : (a₁ + 1) * g 0 = a₁ * g 0 + g 0 := by ring
    omega
  have he45 : IntMem H (((h₁ - δ : ℕ) : ℤ) - g 4 - g 5) := by
    refine ⟨c₁ * g 4 + (d₁ - 2) * g 5, pair_lin_mem hS 4 5 _ _, ?_⟩
    have hd' : (d₁ - 1) * g 5 = (d₁ - 2) * g 5 + g 5 := by
      have : d₁ - 1 = (d₁ - 2) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    have hc' : (c₁ + 1) * g 4 = c₁ * g 4 + g 4 := by ring
    omega
  have hmem : h₁ - δ ∈ B0145 g := by
    apply mem_B0145_of_edges hS
    · obtain ⟨m, hmH, hmeq⟩ := he01; exact ⟨m + g 1, H.add_mem hmH (hS.gen_mem 1), by omega⟩
    · obtain ⟨m, hmH, hmeq⟩ := he01; exact ⟨m + g 0, H.add_mem hmH (hS.gen_mem 0), by omega⟩
    · obtain ⟨m, hmH, hmeq⟩ := he45; exact ⟨m + g 5, H.add_mem hmH (hS.gen_mem 5), by omega⟩
    · obtain ⟨m, hmH, hmeq⟩ := he45; exact ⟨m + g 4, H.add_mem hmH (hS.gen_mem 4), by omega⟩
    · rw [h0z]; exact hno2
    · rw [h0z]; exact hnoA
    · exact he01
    · exact he45
    · intro u hu v hv; rw [h0z]; exact hnc u hu v hv
  exact hwalk.2.1 (h₁ - δ) (by omega) hmem

private theorem upper_stopB_spec {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (hwalk : IsMaximalWalk (B0145 g) δ h₁ K)
    (hB : upperStopType H g δ h₁ K 0 2 = StopType.B)
    {aK bK cK dK : ℕ}
    (hrep0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrep2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK) :
    ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 2) ∧
    (∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair 2, ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g u - g v)) ∧
    (aK = 1 ∨ cK = 1) := by
  have habs : absentPair 0 2 = 1 := by decide
  have hnoA : ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 2) := by
    intro hA; unfold upperStopType at hB; rw [habs] at hB
    have hA' : IsUpperStopA H g δ h₁ K 1 := hA
    simp [hA'] at hB
  have hnc : ∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair 2, ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g u - g v) := by
    intro u hu v hv hm
    unfold upperStopType at hB; rw [habs] at hB
    have hA' : ¬ IsUpperStopA H g δ h₁ K 1 := hnoA
    have hC' : IsUpperStopC H g δ h₁ K 0 2 1 := ⟨hA', u, hu, v, hv, hm⟩
    simp [hA', hC'] at hB
  refine ⟨hnoA, hnc, ?_⟩
  have hK1 := hwalk.1.1
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hwalk.1.2 (K - 1) (by omega)
  obtain ⟨haK, hbK⟩ := (B0145_rep_pos hS hhK).1 aK bK hrep0
  obtain ⟨hcK, hdK⟩ := (B0145_rep_pos hS hhK).2 cK dK hrep2
  obtain ⟨hK1_eq0, hK1_eq2, _, hno3, _, _⟩ := B0145_hK1_basics hS hK1 hhK hrep0 hrep2
  by_contra hne
  have ha2 : 2 ≤ aK := by omega
  have hc2 : 2 ≤ cK := by omega
  have he01 : IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 0 - g 1) := by
    refine ⟨(aK - 2) * g 0 + bK * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
    have ha' : (aK - 1) * g 0 = (aK - 2) * g 0 + g 0 := by
      have : aK - 1 = (aK - 2) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    have hb' : (bK + 1) * g 1 = bK * g 1 + g 1 := by ring
    omega
  have he45 : IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 4 - g 5) := by
    refine ⟨(cK - 2) * g 4 + dK * g 5, pair_lin_mem hS 4 5 _ _, ?_⟩
    have hc' : (cK - 1) * g 4 = (cK - 2) * g 4 + g 4 := by
      have : cK - 1 = (cK - 2) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    have hd' : (dK + 1) * g 5 = dK * g 5 + g 5 := by ring
    omega
  have hmem : h₁ + K * δ ∈ B0145 g := by
    apply mem_B0145_of_edges hS
    · obtain ⟨m, hmH, hmeq⟩ := he01; exact ⟨m + g 1, H.add_mem hmH (hS.gen_mem 1), by omega⟩
    · obtain ⟨m, hmH, hmeq⟩ := he01; exact ⟨m + g 0, H.add_mem hmH (hS.gen_mem 0), by omega⟩
    · obtain ⟨m, hmH, hmeq⟩ := he45; exact ⟨m + g 5, H.add_mem hmH (hS.gen_mem 5), by omega⟩
    · obtain ⟨m, hmH, hmeq⟩ := he45; exact ⟨m + g 4, H.add_mem hmH (hS.gen_mem 4), by omega⟩
    · exact hnoA
    · exact hno3
    · exact he01
    · exact he45
    · exact hnc
  exact hwalk.2.2 hmem

/-- Step 1 of Proposition 6.4 (`BA` lower boundary `b₁ = 1`): constructs `Y_bot = u'₀ g 0 + v'₀ g 2 + w'₀ g 4 ∈ S_DN`
and `P_bot = ![a₁ + u'₀, v'₀, w'₀] ∈ Z_DN(F + δ)` with `v'₀ ≤ γ₁` (and `u'₀ = 0` when `d₁ ≥ 2`). -/
private theorem ba_step1_v0_le_gamma1 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ : ℕ}
    (hS : SixConstantStep H g F δ) (hh1 : h₁ ∈ B0145 g)
    {a₁ b₁ c₁ d₁ x₁ γ₁ η₁ : ℕ}
    (hrep0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hrep2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hx1 : (x₁ : ℤ) = W05 g F h₁) (hrepX1 : IsUnwrappedRep6 g 1 x₁ γ₁ η₁)
    (hb1 : b₁ = 1)
    (hno3_h0 : ¬ IntMem H ((h₁ : ℤ) - δ - g 3))
    (hnc_h0 : ∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair 2, ¬ IntMem H ((h₁ : ℤ) - δ - g u - g v)) :
    ¬ IntMem H ((h₁ : ℤ) - δ - g 1) ∧
    (∀ u' v' w' : ℕ, (u' * g 0 + v' * g 2 + w' * g 4 : ℤ) = F - ((h₁ : ℤ) - δ) + g 1 → v' ≤ γ₁) ∧
    ∃ u'₀ v'₀ w'₀ : ℕ,
      (u'₀ * g 0 + v'₀ * g 2 + w'₀ * g 4 : ℤ) = F - ((h₁ : ℤ) - δ) + g 1 ∧
      ![a₁ + u'₀, v'₀, w'₀] ∈ Z_DN g (F + δ) ∧
      v'₀ ≤ γ₁ ∧ (2 ≤ d₁ → u'₀ = 0) := by
  obtain ⟨ha1_pos, _⟩ := (B0145_rep_pos hS hh1).1 a₁ b₁ hrep0
  obtain ⟨hc1_pos, hd1_pos⟩ := (B0145_rep_pos hS hh1).2 c₁ d₁ hrep2
  obtain ⟨hδle, h0_eq0, h0_eq2, hh0_mem, hno2_h0, _, _⟩ := B0145_h0_basics hS hh1 hrep0 hrep2
  obtain ⟨hX1_no0, hX1_no1, hX1_no4, hX1_no5⟩ := X_excludes_outside hS hh1 hx1
  obtain ⟨_, _, _, _, _, h1_no2, _, h1_nc⟩ := B0145_spec hS hh1
  have hs0 := g_step0 hS; have hs1 := g_step1 hS; have hs2 := g_step2 hS
  have h0z : ((h₁ - δ : ℕ) : ℤ) = (h₁ : ℤ) - δ := by omega
  have h0_pure : (a₁ + 1) * g 0 = h₁ - δ := by
    rw [hb1, Nat.sub_self, zero_mul, add_zero] at h0_eq0; exact h0_eq0
  -- Show `h₀ - g 1 ∉ H` via `nowrap_pair` on `h₀`
  have hno1_h0 : ¬ IntMem H ((h₁ : ℤ) - δ - g 1) := by
    intro hm
    obtain ⟨m, hmH, hmeq⟩ := hm
    have hm_no : ∀ j : Fin 6, j ∉ matchedPairK (k := 3) 0 → ¬ IntMem H ((m : ℤ) - g j) := by
      intro j hj ⟨w, hwH, hweq⟩
      have hjc : j = 2 ∨ j = 3 ∨ j ∈ matchedPair 2 := by
        fin_cases j <;> simp [matchedPair, matchedPairK] at hj ⊢
      rcases hjc with rfl | rfl | hj2
      · apply hno2_h0; exact ⟨w + g 1, H.add_mem hwH (hS.gen_mem 1), by omega⟩
      · apply hno3_h0; exact ⟨w + g 1, H.add_mem hwH (hS.gen_mem 1), by omega⟩
      · apply hnc_h0 1 (by decide) j hj2; exact ⟨w, hwH, by omega⟩
    obtain ⟨u, v, huv⟩ := (mem_pairSubmonoid_iff (k := 3) g 0).mp
      (mem_pairSubmonoid_of_excludes_outside (k := 3) hS 0 hmH hm_no)
    have hnc0 : ∀ u' ∈ matchedPairK (k := 3) 0, ∀ v' : Fin 6, v' ∉ matchedPairK (k := 3) 0 →
        ¬ IntMem H (((h₁ - δ : ℕ) : ℤ) - g u' - g v') := by
      intro u' hu' v' hv' ⟨w, hwH, hweq⟩
      have hvc : v' = 2 ∨ v' = 3 ∨ v' ∈ matchedPair 2 := by
        fin_cases v' <;> simp [matchedPair, matchedPairK] at hv' ⊢
      rcases hvc with rfl | rfl | hv2
      · apply hno2_h0; exact ⟨w + g u', H.add_mem hwH (hS.gen_mem u'), by omega⟩
      · apply hno3_h0; exact ⟨w + g u', H.add_mem hwH (hS.gen_mem u'), by omega⟩
      · apply hnc_h0 u' hu' v' hv2; exact ⟨w, hwH, by omega⟩
    have hout : ∃ v' : Fin 6, v' ∉ matchedPairK (k := 3) 0 ∧ IntMem H (((h₁ - δ : ℕ) : ℤ) - g v') := by
      refine ⟨4, by decide, c₁ * g 4 + (d₁ - 1) * g 5, pair_lin_mem hS 4 5 _ _, ?_⟩
      have : (c₁ + 1) * g 4 = c₁ * g 4 + g 4 := by ring
      omega
    have hrepA : (a₁ + 1) * g 0 + 0 * g 1 = h₁ - δ := by omega
    have hrepB : u * g 0 + (v + 1) * g 1 = h₁ - δ := by
      change u * g 0 + v * g 1 = m at huv
      have hm : m + g 1 = h₁ - δ := by omega
      linarith only [huv, hm]
    have hnwA := nowrap_pair_int hS 0 hnc0 hout (a₁ + 1) 0 hrepA
    have hnwB := nowrap_pair_int hS 0 hnc0 hout u (v + 1) hrepB
    have hu := unwrapped_unique (k := 3) hS 0 ⟨hnwA.1, hnwA.2, hrepA⟩ ⟨hnwB.1, hnwB.2, hrepB⟩
    omega
  refine ⟨hno1_h0, ?_⟩
  -- `Y_bot = F - h₀ + g 1 ∈ H` excludes `g 1, g 3, g 5`
  obtain ⟨Y, hYH, hYeq⟩ := hS.symmetric.complement_of_gap hno1_h0
  have hYeq' : (Y : ℤ) = F - ((h₁ : ℤ) - δ) + g 1 := by linarith only [hYeq]
  have hY_no1 : ¬ IntMem H ((Y : ℤ) - g 1) := by
    intro hm; apply (hS.symmetric _).mp hm
    refine ⟨h₁ - δ, hh0_mem, by omega⟩
  have hY_no3 : ¬ IntMem H ((Y : ℤ) - g 3) := by
    intro hm; apply (hS.symmetric _).mp hm
    refine ⟨a₁ * g 0 + g 2, H.add_mem (H.nsmul_mem (hS.gen_mem 0) a₁) (hS.gen_mem 2), ?_⟩
    have : (a₁ + 1) * g 0 = a₁ * g 0 + g 0 := by ring
    omega
  have hY_no5 : ¬ IntMem H ((Y : ℤ) - g 5) := by
    intro hm; apply (hS.symmetric _).mp hm
    refine ⟨a₁ * g 0 + g 4, H.add_mem (H.nsmul_mem (hS.gen_mem 0) a₁) (hS.gen_mem 4), ?_⟩
    have : (a₁ + 1) * g 0 = a₁ * g 0 + g 0 := by ring
    omega
  obtain ⟨y, hy⟩ := mem_S_DN_of_excludes_odd hS hYH hY_no1 hY_no3 hY_no5
  set u'₀ := y 0; set v'₀ := y 1; set w'₀ := y 2
  have hY_dot : u'₀ * g 0 + v'₀ * g 2 + w'₀ * g 4 = Y := by simpa [dot3, gDn] using hy
  have hY_z : (u'₀ * g 0 + v'₀ * g 2 + w'₀ * g 4 : ℤ) = F - ((h₁ : ℤ) - δ) + g 1 := by
    have : (u'₀ * g 0 + v'₀ * g 2 + w'₀ * g 4 : ℤ) = (Y : ℤ) := by exact_mod_cast hY_dot
    linarith only [this, hYeq']
  have hPbot : ![a₁ + u'₀, v'₀, w'₀] ∈ Z_DN g (F + δ) := by
    change (dot3 ![a₁ + u'₀, v'₀, w'₀] (gDn g) : ℤ) = F + δ
    simp only [dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have hpz : ((a₁ + 1 : ℕ) : ℤ) * g 0 = (h₁ : ℤ) - δ := by rw [← h0z]; exact_mod_cast h0_pure
    push_cast at hpz hY_z ⊢; linarith only [hY_z, hpz, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0]
  have hu0_zero : 2 ≤ d₁ → u'₀ = 0 := by
    intro hd2
    by_contra hne
    have hY_no0 : ¬ IntMem H ((Y : ℤ) - g 0) := by
      intro hm; apply (hS.symmetric _).mp hm
      refine ⟨(c₁ + 2) * g 4 + (d₁ - 2) * g 5, pair_lin_mem hS 4 5 _ _, ?_⟩
      have hd' : (d₁ - 1) * g 5 = (d₁ - 2) * g 5 + g 5 := by
        have : d₁ - 1 = (d₁ - 2) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hc' : (c₁ + 2) * g 4 = (c₁ + 1) * g 4 + g 4 := by ring
      omega
    apply hY_no0
    refine ⟨(u'₀ - 1) * g 0 + v'₀ * g 2 + w'₀ * g 4,
      H.add_mem (H.add_mem (H.nsmul_mem (hS.gen_mem 0) _) (H.nsmul_mem (hS.gen_mem 2) _))
        (H.nsmul_mem (hS.gen_mem 4) _), ?_⟩
    have hu' : u'₀ * g 0 = (u'₀ - 1) * g 0 + g 0 := by
      have : u'₀ = (u'₀ - 1) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    omega
  -- Prove `v'₀ ≤ γ₁` for ANY representation `(u'₀, v'₀, w'₀)` of `F - h₀ + g 1`
  have hv_all : ∀ u'₀ v'₀ w'₀ : ℕ,
      (u'₀ * g 0 + v'₀ * g 2 + w'₀ * g 4 : ℤ) = F - ((h₁ : ℤ) - δ) + g 1 → v'₀ ≤ γ₁ := by
    intro u'₀ v'₀ w'₀ hY_z
    have hPbot : ![a₁ + u'₀, v'₀, w'₀] ∈ Z_DN g (F + δ) := by
      change (dot3 ![a₁ + u'₀, v'₀, w'₀] (gDn g) : ℤ) = F + δ
      simp only [dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have hpz : ((a₁ + 1 : ℕ) : ℤ) * g 0 = (h₁ : ℤ) - δ := by rw [← h0z]; exact_mod_cast h0_pure
      push_cast at hpz hY_z ⊢; linarith only [hY_z, hpz, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0]
    by_contra hgt
    set t₀ := v'₀ - γ₁
    have ht0_pos : 1 ≤ t₀ := by omega
    have hY_X1 : u'₀ * g 0 + v'₀ * g 2 + (w'₀ + 1) * g 4 = γ₁ * g 2 + η₁ * g 3 + δ := by
      have hX1z : (γ₁ : ℤ) * g 2 + (η₁ : ℤ) * g 3 = (x₁ : ℤ) := by exact_mod_cast hrepX1.2.2
      have hZ : ((u'₀ * g 0 + v'₀ * g 2 + (w'₀ + 1) * g 4 : ℕ) : ℤ) =
          ((γ₁ * g 2 + η₁ * g 3 + δ : ℕ) : ℤ) := by
        unfold W05 at hx1
        have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
        have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
        push_cast; linarith only [hY_z, hX1z, hx1, hs0z, hs2z]
      exact_mod_cast hZ
    have hrel_t0 : u'₀ * g 0 + t₀ * g 2 + (w'₀ + 1) * g 4 = η₁ * g 3 + δ := by
      have hv' : v'₀ * g 2 = γ₁ * g 2 + t₀ * g 2 := by
        have : v'₀ = γ₁ + t₀ := by omega
        conv_lhs => rw [this, add_mul]
      omega
    by_cases hη0 : η₁ = 0
    · rw [hη0, zero_mul, zero_add] at hrel_t0
      apply hS.delta_not_mem
      rw [← hrel_t0]
      exact H.add_mem (H.add_mem (H.nsmul_mem (hS.gen_mem 0) _) (H.nsmul_mem (hS.gen_mem 2) _))
        (H.nsmul_mem (hS.gen_mem 4) _)
    · have hη1 : 1 ≤ η₁ := by omega
      -- `W_DN ![u'₀, t₀ - 1, w'₀ + 1] = (η₁ - 1) * g 3 + δ ∉ H`
      have hnotI : ![u'₀, t₀ - 1, w'₀ + 1] ∉ I_DN H g δ := by
        intro ⟨m, hmH, hmeq⟩
        simp only [W_DN, dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons] at hmeq
        have hm_val : m = (η₁ - 1) * g 3 + δ := by
          have ht' : t₀ * g 2 = (t₀ - 1) * g 2 + g 2 := by
            have : t₀ = (t₀ - 1) + 1 := by omega
            conv_lhs => rw [this, add_mul, one_mul]
          have hη' : η₁ * g 3 = (η₁ - 1) * g 3 + g 3 := by
            have : η₁ = (η₁ - 1) + 1 := by omega
            conv_lhs => rw [this, add_mul, one_mul]
          omega
        have hx_eq : (γ₁ + 1) * g 2 + m = x₁ := by
          have e1 : γ₁ * g 2 + η₁ * g 3 = x₁ := hrepX1.2.2
          have hη' : η₁ * g 3 = (η₁ - 1) * g 3 + g 3 := by
            have : η₁ = (η₁ - 1) + 1 := by omega
            conv_lhs => rw [this, add_mul, one_mul]
          have hγ' : (γ₁ + 1) * g 2 = γ₁ * g 2 + g 2 := by ring
          omega
        have hm_no : ∀ j : Fin 6, j ∉ matchedPairK (k := 3) 1 → ¬ IntMem H ((m : ℤ) - g j) := by
          intro j hj ⟨w, hwH, hweq⟩
          have hjc : j = 0 ∨ j = 1 ∨ j = 4 ∨ j = 5 := by
            fin_cases j <;> simp [matchedPair, matchedPairK] at hj ⊢
          have hm' : IntMem H ((x₁ : ℤ) - g j) :=
            ⟨(γ₁ + 1) * g 2 + w, H.add_mem (H.nsmul_mem (hS.gen_mem 2) _) hwH, by omega⟩
          rcases hjc with rfl | rfl | rfl | rfl
          · exact hX1_no0 hm'
          · exact hX1_no1 hm'
          · exact hX1_no4 hm'
          · exact hX1_no5 hm'
        obtain ⟨u, v, huv⟩ := (mem_pairSubmonoid_iff (k := 3) g 1).mp
          (mem_pairSubmonoid_of_excludes_outside (k := 3) hS 1 hmH hm_no)
        have hmul : (((γ₁ + 1 + u : ℕ) : ℤ) - (γ₁ : ℤ)) * g 2 = ((η₁ : ℤ) - (v : ℤ)) * g 3 := by
          have e1 : γ₁ * g 2 + η₁ * g 3 = x₁ := hrepX1.2.2
          change u * g 2 + v * g 3 = m at huv
          have : (((γ₁ + 1 + u) * g 2 + v * g 3 : ℕ) : ℤ) = ((γ₁ * g 2 + η₁ * g 3 : ℕ) : ℤ) := by
            exact_mod_cast (show (γ₁ + 1 + u) * g 2 + v * g 3 = γ₁ * g 2 + η₁ * g 3 by linarith only [hx_eq, huv, e1])
          push_cast at this ⊢; linarith only [this]
        obtain ⟨t, ht1, ht2⟩ := cLo_cHi_dvd_of_mul_eq hS 1 hmul
        have ht_pos : 1 ≤ t := by
          have h1 : (0 : ℤ) < t * (cLo6 g 1 : ℤ) := by omega
          have h2 : (0 : ℤ) < (cLo6 g 1 : ℤ) := by
            have : 0 < cHi6 g 1 := cHi_pos (k := 3) hS 1; have : cHi6 g 1 < cLo6 g 1 := cHi_lt_cLo (k := 3) hS 1; omega
          nlinarith only [h1, h2]
        have hη_lt : (η₁ : ℤ) < (cHi6 g 1 : ℤ) := by exact_mod_cast hrepX1.2.1
        nlinarith only [ht2, ht_pos, hη_lt]
      have hD : ![u'₀, t₀ - 1, w'₀ + 1] ∈ D_DN g F δ := by
        by_contra hnotD; exact hnotI (((proposition_2_4_z3dual_proved hS).1.2 _).mpr hnotD)
      obtain ⟨Q', hQ'Z, hQ'le⟩ := hD
      set u'' := Q' 0; set v'' := Q' 1; set w'' := Q' 2
      have hu'' : u'₀ ≤ u'' := hQ'le 0
      have hv'' : t₀ - 1 ≤ v'' := hQ'le 1
      have hw'' : w'₀ + 1 ≤ w'' := hQ'le 2
      have hQ_eq_P : u'' * g 0 + v'' * g 2 + w'' * g 4 = (a₁ + u'₀) * g 0 + v'₀ * g 2 + w'₀ * g 4 := by
        have h1 : (u'' * g 0 + v'' * g 2 + w'' * g 4 : ℤ) = F + δ := by simpa [Z_DN, dot3, gDn] using hQ'Z
        have h2 : ((a₁ + u'₀) * g 0 + v'₀ * g 2 + w'₀ * g 4 : ℤ) = F + δ := by
          simpa [Z_DN, dot3, gDn] using hPbot
        exact_mod_cast (h1.trans h2.symm)
      by_cases hcase1 : a₁ + u'₀ ≤ u''
      · -- Case 1: `u'' ≥ a₁ + u'₀` -> `v'' < v'₀`, `(v'₀ - v'') g 2 = (u'' - a₁ - u'₀) g 0 + (w'' - w'₀) g 4`
        have hv_lt : v'' < v'₀ := by
          by_contra hge
          have h1 : (a₁ + u'₀) * g 0 ≤ u'' * g 0 := Nat.mul_le_mul_right _ hcase1
          have h2 : v'₀ * g 2 ≤ v'' * g 2 := Nat.mul_le_mul_right _ (by omega)
          have h3 : w'₀ * g 4 + g 4 ≤ w'' * g 4 := by
            have : (w'₀ + 1) * g 4 ≤ w'' * g 4 := Nat.mul_le_mul_right _ hw''
            linarith only [this]
          have := hS.gen_pos 4; omega
        have hrel_g2 : (v'₀ - v'') * g 2 = (u'' - (a₁ + u'₀)) * g 0 + (w'' - w'₀) * g 4 := by
          have hZ : (((v'₀ - v'') * g 2 : ℕ) : ℤ) = (((u'' - (a₁ + u'₀)) * g 0 + (w'' - w'₀) * g 4 : ℕ) : ℤ) := by
            have _c0 : ((v'₀ - v'' : ℕ) : ℤ) = (v'₀ : ℤ) - v'' := by omega
            have _c1 : ((u'' - (a₁ + u'₀) : ℕ) : ℤ) = (u'' : ℤ) - (a₁ + u'₀) := by omega
            have _c2 : ((w'' - w'₀ : ℕ) : ℤ) = (w'' : ℤ) - w'₀ := by omega
            have hQPz : (u'' : ℤ) * g 0 + v'' * g 2 + w'' * g 4 = ((a₁ + u'₀ : ℕ) : ℤ) * g 0 + v'₀ * g 2 + w'₀ * g 4 := by
              exact_mod_cast hQ_eq_P
            push_cast at hQPz ⊢; simp only [_c0, _c1, _c2]; linarith only [hQPz]
          exact_mod_cast hZ
        have hdiff_le : v'₀ - v'' ≤ γ₁ + 1 := by omega
        by_cases hleγ : v'₀ - v'' ≤ γ₁
        · apply hX1_no4
          refine ⟨(u'' - (a₁ + u'₀)) * g 0 + (γ₁ - (v'₀ - v'')) * g 2 + η₁ * g 3 + (w'' - w'₀ - 1) * g 4,
            by simpa only [zero_mul, add_zero, zero_add] using
              linComb_mem hS (u'' - (a₁ + u'₀)) 0 (γ₁ - (v'₀ - v'')) η₁ (w'' - w'₀ - 1) 0, ?_⟩
          have e1 : γ₁ * g 2 + η₁ * g 3 = x₁ := hrepX1.2.2
          have hγ' : γ₁ * g 2 = (γ₁ - (v'₀ - v'')) * g 2 + (v'₀ - v'') * g 2 := by
            have : γ₁ = (γ₁ - (v'₀ - v'')) + (v'₀ - v'') := by omega
            conv_lhs => rw [this, add_mul]
          have hw' : (w'' - w'₀) * g 4 = (w'' - w'₀ - 1) * g 4 + g 4 := by
            have : w'' - w'₀ = (w'' - w'₀ - 1) + 1 := by omega
            conv_lhs => rw [this, add_mul, one_mul]
          omega
        · have heqγ : v'₀ - v'' = γ₁ + 1 := by omega
          apply hX1_no5
          refine ⟨(u'' - (a₁ + u'₀)) * g 0 + (η₁ - 1) * g 3 + (w'' - w'₀ - 1) * g 4,
            by simpa only [zero_mul, add_zero, zero_add] using
              linComb_mem hS (u'' - (a₁ + u'₀)) 0 0 (η₁ - 1) (w'' - w'₀ - 1) 0, ?_⟩
          have e1 : γ₁ * g 2 + η₁ * g 3 = x₁ := hrepX1.2.2
          have hη' : η₁ * g 3 = (η₁ - 1) * g 3 + g 3 := by
            have : η₁ = (η₁ - 1) + 1 := by omega
            conv_lhs => rw [this, add_mul, one_mul]
          have hw' : (w'' - w'₀) * g 4 = (w'' - w'₀ - 1) * g 4 + g 4 := by
            have : w'' - w'₀ = (w'' - w'₀ - 1) + 1 := by omega
            conv_lhs => rw [this, add_mul, one_mul]
          rw [heqγ] at hrel_g2
          have : (γ₁ + 1) * g 2 = γ₁ * g 2 + g 2 := by ring
          omega
      · by_cases hcase2 : v'₀ ≤ v''
        · -- Case 2: `u'' < a₁ + u'₀` and `v'' ≥ v'₀` -> `(1, 4)` cross-edge in `h₁`!
          have hrel_g0 : (a₁ + u'₀ - u'') * g 0 = (v'' - v'₀) * g 2 + (w'' - w'₀) * g 4 := by
            have hZ : (((a₁ + u'₀ - u'') * g 0 : ℕ) : ℤ) = (((v'' - v'₀) * g 2 + (w'' - w'₀) * g 4 : ℕ) : ℤ) := by
              have _c0 : ((a₁ + u'₀ - u'' : ℕ) : ℤ) = (a₁ + u'₀ : ℤ) - u'' := by omega
              have _c1 : ((v'' - v'₀ : ℕ) : ℤ) = (v'' : ℤ) - v'₀ := by omega
              have _c2 : ((w'' - w'₀ : ℕ) : ℤ) = (w'' : ℤ) - w'₀ := by omega
              have hQPz : (u'' : ℤ) * g 0 + v'' * g 2 + w'' * g 4 = ((a₁ + u'₀ : ℕ) : ℤ) * g 0 + v'₀ * g 2 + w'₀ * g 4 := by
                exact_mod_cast hQ_eq_P
              push_cast at hQPz ⊢; simp only [_c0, _c1, _c2]; linarith only [hQPz]
            exact_mod_cast hZ
          apply h1_nc 1 (by decide) 4 (by decide)
          refine ⟨(a₁ - (a₁ + u'₀ - u'')) * g 0 + (v'' - v'₀) * g 2 + (w'' - w'₀ - 1) * g 4,
            by simpa only [zero_mul, add_zero, zero_add] using
              linComb_mem hS (a₁ - (a₁ + u'₀ - u'')) 0 (v'' - v'₀) 0 (w'' - w'₀ - 1) 0, ?_⟩
          have e0 : a₁ * g 0 + 1 * g 1 = h₁ := by rw [← hb1]; exact hrep0.2.2
          have ha' : a₁ * g 0 = (a₁ - (a₁ + u'₀ - u'')) * g 0 + (a₁ + u'₀ - u'') * g 0 := by
            have : a₁ = (a₁ - (a₁ + u'₀ - u'')) + (a₁ + u'₀ - u'') := by omega
            conv_lhs => rw [this, add_mul]
          have hw' : (w'' - w'₀) * g 4 = (w'' - w'₀ - 1) * g 4 + g 4 := by
            have : w'' - w'₀ = (w'' - w'₀ - 1) + 1 := by omega
            conv_lhs => rw [this, add_mul, one_mul]
          omega
        · -- Case 3: `u'' < a₁ + u'₀` and `v'' < v'₀` -> `A₀ g 0 + B₀ g 2 = C₀ g 4` -> `F ∈ H` or `g 4` not atom!
          set A₀ := a₁ + u'₀ - u''
          set B₀ := v'₀ - v''
          set C₀ := w'' - w'₀
          have hA0_le : A₀ ≤ a₁ := by omega
          have hA0_pos : 1 ≤ A₀ := by omega
          have hB0_pos : 1 ≤ B₀ := by omega
          have hB0_le : B₀ ≤ γ₁ + 1 := by omega
          have hC0_pos : 1 ≤ C₀ := by omega
          have hrel_ABC : A₀ * g 0 + B₀ * g 2 = C₀ * g 4 := by
            have hZ : ((A₀ * g 0 + B₀ * g 2 : ℕ) : ℤ) = ((C₀ * g 4 : ℕ) : ℤ) := by
              have _c0 : (A₀ : ℤ) = (a₁ + u'₀ : ℤ) - u'' := by omega
              have _c1 : (B₀ : ℤ) = (v'₀ : ℤ) - v'' := by omega
              have _c2 : (C₀ : ℤ) = (w'' : ℤ) - w'₀ := by omega
              have hQPz : (u'' : ℤ) * g 0 + v'' * g 2 + w'' * g 4 = ((a₁ + u'₀ : ℕ) : ℤ) * g 0 + v'₀ * g 2 + w'₀ * g 4 := by
                exact_mod_cast hQ_eq_P
              push_cast at hQPz ⊢; simp only [_c0, _c1, _c2]; linarith only [hQPz]
            exact_mod_cast hZ
          have hFg4 : F + (g 4 : ℤ) = (a₁ : ℤ) * g 0 + (γ₁ : ℤ) * g 2 + (η₁ : ℤ) * g 3 := by
            have e0 : (a₁ : ℤ) * g 0 + g 1 = h₁ := by
              have : a₁ * g 0 + 1 * g 1 = h₁ := by rw [← hb1]; exact hrep0.2.2
              have : a₁ * g 0 + g 1 = h₁ := by linarith only [this]
              exact_mod_cast this
            have eX : (γ₁ : ℤ) * g 2 + (η₁ : ℤ) * g 3 = (x₁ : ℤ) := by exact_mod_cast hrepX1.2.2
            unfold W05 at hx1
            have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
            have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
            linarith only [e0, eX, hx1, hs0z, hs2z]
          by_cases hBle : B₀ ≤ γ₁
          · apply hS.symmetric.greatest_gap.1
            refine ⟨(a₁ - A₀) * g 0 + (γ₁ - B₀) * g 2 + η₁ * g 3 + (C₀ - 1) * g 4,
              by simpa only [zero_mul, add_zero, zero_add] using
                linComb_mem hS (a₁ - A₀) 0 (γ₁ - B₀) η₁ (C₀ - 1) 0, ?_⟩
            have _c0 : ((a₁ - A₀ : ℕ) : ℤ) = (a₁ : ℤ) - A₀ := by omega
            have _c1 : ((γ₁ - B₀ : ℕ) : ℤ) = (γ₁ : ℤ) - B₀ := by omega
            have _c2 : ((C₀ - 1 : ℕ) : ℤ) = (C₀ : ℤ) - 1 := by omega
            have hABCz : (A₀ : ℤ) * g 0 + (B₀ : ℤ) * g 2 = (C₀ : ℤ) * g 4 := by exact_mod_cast hrel_ABC
            push_cast; simp only [_c0, _c1, _c2]; linarith only [hFg4, hABCz]
          · have hBeq : B₀ = γ₁ + 1 := by omega
            by_cases hC2 : 2 ≤ C₀
            · apply hS.symmetric.greatest_gap.1
              refine ⟨(a₁ - A₀) * g 0 + (η₁ - 1) * g 3 + (C₀ - 2) * g 4 + 1 * g 5,
                by simpa only [zero_mul, add_zero, zero_add] using
                  linComb_mem hS (a₁ - A₀) 0 0 (η₁ - 1) (C₀ - 2) 1, ?_⟩
              have _c0 : ((a₁ - A₀ : ℕ) : ℤ) = (a₁ : ℤ) - A₀ := by omega
              have _c1 : ((η₁ - 1 : ℕ) : ℤ) = (η₁ : ℤ) - 1 := by omega
              have _c2 : ((C₀ - 2 : ℕ) : ℤ) = (C₀ : ℤ) - 2 := by omega
              have hABCz : (A₀ : ℤ) * g 0 + ((γ₁ + 1 : ℕ) : ℤ) * g 2 = (C₀ : ℤ) * g 4 := by
                rw [← hBeq]; exact_mod_cast hrel_ABC
              have hs1z : (g 3 : ℤ) = g 2 + δ := by exact_mod_cast hs1
              have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
              push_cast at hABCz ⊢; simp only [_c0, _c1, _c2]; linarith only [hFg4, hABCz, hs1z, hs2z]
            · have hC1 : C₀ = 1 := by omega
              rw [hC1, one_mul] at hrel_ABC
              have hat := hS.gen_atom 4
              rcases hat.2.2 (A₀ * g 0) (H.nsmul_mem (hS.gen_mem 0) A₀)
                (B₀ * g 2) (H.nsmul_mem (hS.gen_mem 2) B₀) hrel_ABC.symm with hL | hR
              · have := Nat.mul_pos hA0_pos (hS.gen_pos 0); omega
              · have := Nat.mul_pos hB0_pos (hS.gen_pos 2); omega
  exact ⟨hv_all, u'₀, v'₀, w'₀, hY_z, hPbot, hv_all u'₀ v'₀ w'₀ hY_z, hu0_zero⟩

/-- Mirror of Step 1 (`AB` upper boundary `aK = 1`): constructs `Y_top = u₀ g 1 + v₀ g 3 + w₀ g 5 ∈ S_UP`
and `P_top = ![bK + u₀, v₀, w₀] ∈ Z_UP(F - δ)` with `v₀ ≤ ηK` (and `u₀ = 0` when `cK ≥ 2`). -/
private theorem ab_step1_v0_le_etaK {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (hK1 : 1 ≤ K)
    (hhK : h₁ + (K - 1) * δ ∈ B0145 g)
    {aK bK cK dK xK γK ηK : ℕ}
    (hrep0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrep2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK)
    (hxK : (xK : ℤ) = W05 g F (h₁ + (K - 1) * δ)) (hrepXK : IsUnwrappedRep6 g 1 xK γK ηK)
    (haK : aK = 1)
    (hno2_hK1 : ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 2))
    (hnc_hK1 : ∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair 2, ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g u - g v)) :
    ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 0) ∧
    (∀ u' v' w' : ℕ, (u' * g 1 + v' * g 3 + w' * g 5 : ℤ) = F - ((h₁ + K * δ : ℕ) : ℤ) + g 0 → v' ≤ ηK) ∧
    ∃ u₀ v₀ w₀ : ℕ,
      (u₀ * g 1 + v₀ * g 3 + w₀ * g 5 : ℤ) = F - ((h₁ + K * δ : ℕ) : ℤ) + g 0 ∧
      ![bK + u₀, v₀, w₀] ∈ Z_UP g (F - δ) ∧
      v₀ ≤ ηK ∧ (2 ≤ cK → u₀ = 0) := by
  obtain ⟨_, hbK_pos⟩ := (B0145_rep_pos hS hhK).1 aK bK hrep0
  obtain ⟨hcK_pos, hdK_pos⟩ := (B0145_rep_pos hS hhK).2 cK dK hrep2
  obtain ⟨hK1_eq0, hK1_eq2, hhK1_mem, hno3_hK1, _, _⟩ := B0145_hK1_basics hS hK1 hhK hrep0 hrep2
  obtain ⟨hXK_no0, hXK_no1, hXK_no4, hXK_no5⟩ := X_excludes_outside hS hhK hxK
  obtain ⟨_, _, _, _, _, _, hK_no3, hK_nc⟩ := B0145_spec hS hhK
  have hs0 := g_step0 hS; have hs1 := g_step1 hS; have hs2 := g_step2 hS
  have hK1_pure : (bK + 1) * g 1 = h₁ + K * δ := by
    rw [haK, Nat.sub_self, zero_mul, zero_add] at hK1_eq0; exact hK1_eq0
  have hKstep : (K - 1) * δ + δ = K * δ := by
    have : K = (K - 1) + 1 := by omega
    conv_rhs => rw [this, add_mul, one_mul]
  -- Show `h_{K+1} - g 0 ∉ H` via `nowrap_pair` on `h_{K+1}`
  have hno0_hK1 : ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 0) := by
    intro hm
    obtain ⟨m, hmH, hmeq⟩ := hm
    have hm_no : ∀ j : Fin 6, j ∉ matchedPairK (k := 3) 0 → ¬ IntMem H ((m : ℤ) - g j) := by
      intro j hj ⟨w, hwH, hweq⟩
      have hjc : j = 2 ∨ j = 3 ∨ j ∈ matchedPair 2 := by
        fin_cases j <;> simp [matchedPair, matchedPairK] at hj ⊢
      rcases hjc with rfl | rfl | hj2
      · apply hno2_hK1; exact ⟨w + g 0, H.add_mem hwH (hS.gen_mem 0), by omega⟩
      · apply hno3_hK1; exact ⟨w + g 0, H.add_mem hwH (hS.gen_mem 0), by omega⟩
      · apply hnc_hK1 0 (by decide) j hj2; exact ⟨w, hwH, by omega⟩
    obtain ⟨u, v, huv⟩ := (mem_pairSubmonoid_iff (k := 3) g 0).mp
      (mem_pairSubmonoid_of_excludes_outside (k := 3) hS 0 hmH hm_no)
    have hnc0 : ∀ u' ∈ matchedPairK (k := 3) 0, ∀ v' : Fin 6, v' ∉ matchedPairK (k := 3) 0 →
        ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g u' - g v') := by
      intro u' hu' v' hv' ⟨w, hwH, hweq⟩
      have hvc : v' = 2 ∨ v' = 3 ∨ v' ∈ matchedPair 2 := by
        fin_cases v' <;> simp [matchedPair, matchedPairK] at hv' ⊢
      rcases hvc with rfl | rfl | hv2
      · apply hno2_hK1; exact ⟨w + g u', H.add_mem hwH (hS.gen_mem u'), by omega⟩
      · apply hno3_hK1; exact ⟨w + g u', H.add_mem hwH (hS.gen_mem u'), by omega⟩
      · apply hnc_hK1 u' hu' v' hv2; exact ⟨w, hwH, by omega⟩
    have hout : ∃ v' : Fin 6, v' ∉ matchedPairK (k := 3) 0 ∧ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g v') := by
      refine ⟨5, by decide, (cK - 1) * g 4 + dK * g 5, pair_lin_mem hS 4 5 _ _, ?_⟩
      have : (dK + 1) * g 5 = dK * g 5 + g 5 := by ring
      omega
    have hrepA : 0 * g 0 + (bK + 1) * g 1 = h₁ + K * δ := by omega
    have hrepB : (u + 1) * g 0 + v * g 1 = h₁ + K * δ := by
      change u * g 0 + v * g 1 = m at huv
      have hm : m + g 0 = h₁ + K * δ := by omega
      linarith only [huv, hm]
    have hnwA := nowrap_pair_int hS 0 hnc0 hout 0 (bK + 1) hrepA
    have hnwB := nowrap_pair_int hS 0 hnc0 hout (u + 1) v hrepB
    have hu := unwrapped_unique (k := 3) hS 0 ⟨hnwA.1, hnwA.2, hrepA⟩ ⟨hnwB.1, hnwB.2, hrepB⟩
    omega
  refine ⟨hno0_hK1, ?_⟩
  -- `Y_top = F - h_{K+1} + g 0 ∈ H` excludes `g 0, g 2, g 4`
  obtain ⟨Y, hYH, hYeq⟩ := hS.symmetric.complement_of_gap hno0_hK1
  have hYeq' : (Y : ℤ) = F - ((h₁ + K * δ : ℕ) : ℤ) + g 0 := by linarith only [hYeq]
  have hY_no0 : ¬ IntMem H ((Y : ℤ) - g 0) := by
    intro hm; apply (hS.symmetric _).mp hm
    refine ⟨h₁ + K * δ, hhK1_mem, by omega⟩
  have hY_no2 : ¬ IntMem H ((Y : ℤ) - g 2) := by
    intro hm; apply (hS.symmetric _).mp hm
    refine ⟨bK * g 1 + g 3, H.add_mem (H.nsmul_mem (hS.gen_mem 1) bK) (hS.gen_mem 3), ?_⟩
    have : (bK + 1) * g 1 = bK * g 1 + g 1 := by ring
    omega
  have hY_no4 : ¬ IntMem H ((Y : ℤ) - g 4) := by
    intro hm; apply (hS.symmetric _).mp hm
    refine ⟨bK * g 1 + g 5, H.add_mem (H.nsmul_mem (hS.gen_mem 1) bK) (hS.gen_mem 5), ?_⟩
    have : (bK + 1) * g 1 = bK * g 1 + g 1 := by ring
    omega
  obtain ⟨y, hy⟩ := mem_S_UP_of_excludes_even hS hYH hY_no0 hY_no2 hY_no4
  set u₀ := y 0; set v₀ := y 1; set w₀ := y 2
  have hY_dot : u₀ * g 1 + v₀ * g 3 + w₀ * g 5 = Y := by simpa [dot3, gUp] using hy
  have hY_z : (u₀ * g 1 + v₀ * g 3 + w₀ * g 5 : ℤ) = F - ((h₁ + K * δ : ℕ) : ℤ) + g 0 := by
    have : (u₀ * g 1 + v₀ * g 3 + w₀ * g 5 : ℤ) = (Y : ℤ) := by exact_mod_cast hY_dot
    linarith only [this, hYeq']
  have hPtop : ![bK + u₀, v₀, w₀] ∈ Z_UP g (F - δ) := by
    change (dot3 ![bK + u₀, v₀, w₀] (gUp g) : ℤ) = F - δ
    simp only [dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have hpz : ((bK + 1 : ℕ) : ℤ) * g 1 = ((h₁ + K * δ : ℕ) : ℤ) := by exact_mod_cast hK1_pure
    push_cast at hpz hY_z ⊢; linarith only [hY_z, hpz, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0]
  have hu0_zero : 2 ≤ cK → u₀ = 0 := by
    intro hc2
    by_contra hne
    have hY_no1 : ¬ IntMem H ((Y : ℤ) - g 1) := by
      intro hm; apply (hS.symmetric _).mp hm
      refine ⟨(cK - 2) * g 4 + (dK + 2) * g 5, pair_lin_mem hS 4 5 _ _, ?_⟩
      have hc' : (cK - 1) * g 4 = (cK - 2) * g 4 + g 4 := by
        have : cK - 1 = (cK - 2) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hd' : (dK + 2) * g 5 = (dK + 1) * g 5 + g 5 := by ring
      omega
    apply hY_no1
    refine ⟨(u₀ - 1) * g 1 + v₀ * g 3 + w₀ * g 5,
      H.add_mem (H.add_mem (H.nsmul_mem (hS.gen_mem 1) _) (H.nsmul_mem (hS.gen_mem 3) _))
        (H.nsmul_mem (hS.gen_mem 5) _), ?_⟩
    have hu' : u₀ * g 1 = (u₀ - 1) * g 1 + g 1 := by
      have : u₀ = (u₀ - 1) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    omega
  -- Prove `v₀ ≤ ηK` for ANY representation `(u₀, v₀, w₀)` of `F - h_{K+1} + g 0`
  have hv_all : ∀ u₀ v₀ w₀ : ℕ,
      (u₀ * g 1 + v₀ * g 3 + w₀ * g 5 : ℤ) = F - ((h₁ + K * δ : ℕ) : ℤ) + g 0 → v₀ ≤ ηK := by
    intro u₀ v₀ w₀ hY_z
    have hPtop : ![bK + u₀, v₀, w₀] ∈ Z_UP g (F - δ) := by
      change (dot3 ![bK + u₀, v₀, w₀] (gUp g) : ℤ) = F - δ
      simp only [dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have hpz : ((bK + 1 : ℕ) : ℤ) * g 1 = ((h₁ + K * δ : ℕ) : ℤ) := by exact_mod_cast hK1_pure
      push_cast at hpz hY_z ⊢; linarith only [hY_z, hpz, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0]
    by_contra hgt
    set t₀ := v₀ - ηK
    have ht0_pos : 1 ≤ t₀ := by omega
    have hY_XK : u₀ * g 1 + v₀ * g 3 + (w₀ + 1) * g 5 + δ = γK * g 2 + ηK * g 3 := by
      have hXKz : (γK : ℤ) * g 2 + (ηK : ℤ) * g 3 = (xK : ℤ) := by exact_mod_cast hrepXK.2.2
      have hZ : ((u₀ * g 1 + v₀ * g 3 + (w₀ + 1) * g 5 + δ : ℕ) : ℤ) =
          ((γK * g 2 + ηK * g 3 : ℕ) : ℤ) := by
        unfold W05 at hxK
        have hKs_z : ((h₁ + K * δ : ℕ) : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) + δ := by
          exact_mod_cast (show h₁ + (K - 1) * δ + δ = h₁ + K * δ by omega).symm
        push_cast; linarith only [hY_z, hXKz, hxK, hKs_z]
      exact_mod_cast hZ
    have hrel_t0 : u₀ * g 1 + t₀ * g 3 + (w₀ + 1) * g 5 + δ = γK * g 2 := by
      have hv' : v₀ * g 3 = ηK * g 3 + t₀ * g 3 := by
        have : v₀ = ηK + t₀ := by omega
        conv_lhs => rw [this, add_mul]
      omega
    have hγ1 : 1 ≤ γK := by
      by_contra h0; have hγ0 : γK = 0 := by omega
      rw [hγ0, zero_mul] at hrel_t0; have := hS.hδ; omega
    -- `W_UP ![u₀, t₀ - 1, w₀ + 1] = (γK - 1) * g 2 - δ ∉ H`
    have hnotI : ![u₀, t₀ - 1, w₀ + 1] ∉ I_UP H g δ := by
      intro ⟨m, hmH, hmeq⟩
      simp only [W_UP, dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at hmeq
      have hx_eq : m + (ηK + 1) * g 3 = xK := by
        have e1 : γK * g 2 + ηK * g 3 = xK := hrepXK.2.2
        have ht' : t₀ * g 3 = (t₀ - 1) * g 3 + g 3 := by
          have : t₀ = (t₀ - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hη' : (ηK + 1) * g 3 = ηK * g 3 + g 3 := by ring
        omega
      have hm_no : ∀ j : Fin 6, j ∉ matchedPairK (k := 3) 1 → ¬ IntMem H ((m : ℤ) - g j) := by
        intro j hj ⟨w, hwH, hweq⟩
        have hjc : j = 0 ∨ j = 1 ∨ j = 4 ∨ j = 5 := by
          fin_cases j <;> simp [matchedPair, matchedPairK] at hj ⊢
        have hm' : IntMem H ((xK : ℤ) - g j) :=
          ⟨w + (ηK + 1) * g 3, H.add_mem hwH (H.nsmul_mem (hS.gen_mem 3) _), by omega⟩
        rcases hjc with rfl | rfl | rfl | rfl
        · exact hXK_no0 hm'
        · exact hXK_no1 hm'
        · exact hXK_no4 hm'
        · exact hXK_no5 hm'
      obtain ⟨u, v, huv⟩ := (mem_pairSubmonoid_iff (k := 3) g 1).mp
        (mem_pairSubmonoid_of_excludes_outside (k := 3) hS 1 hmH hm_no)
      have hmul : ((γK : ℤ) - (u : ℤ)) * g 2 = (((ηK + 1 + v : ℕ) : ℤ) - (ηK : ℤ)) * g 3 := by
        have e1 : γK * g 2 + ηK * g 3 = xK := hrepXK.2.2
        change u * g 2 + v * g 3 = m at huv
        have : ((u * g 2 + (ηK + 1 + v) * g 3 : ℕ) : ℤ) = ((γK * g 2 + ηK * g 3 : ℕ) : ℤ) := by
          exact_mod_cast (show u * g 2 + (ηK + 1 + v) * g 3 = γK * g 2 + ηK * g 3 by linarith only [hx_eq, huv, e1])
        push_cast at this ⊢; linarith only [this]
      obtain ⟨t, ht1, ht2⟩ := cLo_cHi_dvd_of_mul_eq hS 1 hmul
      have ht_pos : 1 ≤ t := by
        have h1 : (0 : ℤ) < t * (cHi6 g 1 : ℤ) := by omega
        have h2 : (0 : ℤ) < (cHi6 g 1 : ℤ) := by exact_mod_cast cHi_pos (k := 3) hS 1
        nlinarith only [h1, h2]
      have hγ_lt : (γK : ℤ) < (cLo6 g 1 : ℤ) := by exact_mod_cast hrepXK.1
      nlinarith only [ht1, ht_pos, hγ_lt]
    have hD : ![u₀, t₀ - 1, w₀ + 1] ∈ D_UP g F δ := by
      by_contra hnotD; exact hnotI (((proposition_2_4_z3dual_proved hS).1.1 _).mpr hnotD)
    obtain ⟨Q', hQ'Z, hQ'le⟩ := hD
    set u'' := Q' 0; set v'' := Q' 1; set w'' := Q' 2
    have hu'' : u₀ ≤ u'' := hQ'le 0
    have hv'' : t₀ - 1 ≤ v'' := hQ'le 1
    have hw'' : w₀ + 1 ≤ w'' := hQ'le 2
    have hQ_eq_P : u'' * g 1 + v'' * g 3 + w'' * g 5 = (bK + u₀) * g 1 + v₀ * g 3 + w₀ * g 5 := by
      have h1 : (u'' * g 1 + v'' * g 3 + w'' * g 5 : ℤ) = F - δ := by simpa [Z_UP, dot3, gUp] using hQ'Z
      have h2 : ((bK + u₀) * g 1 + v₀ * g 3 + w₀ * g 5 : ℤ) = F - δ := by
        simpa [Z_UP, dot3, gUp] using hPtop
      exact_mod_cast (h1.trans h2.symm)
    by_cases hcase1 : bK + u₀ ≤ u''
    · have hv_lt : v'' < v₀ := by
        by_contra hge
        have h1 : (bK + u₀) * g 1 ≤ u'' * g 1 := Nat.mul_le_mul_right _ hcase1
        have h2 : v₀ * g 3 ≤ v'' * g 3 := Nat.mul_le_mul_right _ (by omega)
        have h3 : w₀ * g 5 + g 5 ≤ w'' * g 5 := by
          have : (w₀ + 1) * g 5 ≤ w'' * g 5 := Nat.mul_le_mul_right _ hw''
          linarith only [this]
        have := hS.gen_pos 5; omega
      have hrel_g3 : (v₀ - v'') * g 3 = (u'' - (bK + u₀)) * g 1 + (w'' - w₀) * g 5 := by
        have hZ : (((v₀ - v'') * g 3 : ℕ) : ℤ) = (((u'' - (bK + u₀)) * g 1 + (w'' - w₀) * g 5 : ℕ) : ℤ) := by
          have _c0 : ((v₀ - v'' : ℕ) : ℤ) = (v₀ : ℤ) - v'' := by omega
          have _c1 : ((u'' - (bK + u₀) : ℕ) : ℤ) = (u'' : ℤ) - (bK + u₀) := by omega
          have _c2 : ((w'' - w₀ : ℕ) : ℤ) = (w'' : ℤ) - w₀ := by omega
          have hQPz : (u'' : ℤ) * g 1 + v'' * g 3 + w'' * g 5 = ((bK + u₀ : ℕ) : ℤ) * g 1 + v₀ * g 3 + w₀ * g 5 := by
            exact_mod_cast hQ_eq_P
          push_cast at hQPz ⊢; simp only [_c0, _c1, _c2]; linarith only [hQPz]
        exact_mod_cast hZ
      have hdiff_le : v₀ - v'' ≤ ηK + 1 := by omega
      by_cases hleη : v₀ - v'' ≤ ηK
      · apply hXK_no5
        refine ⟨(u'' - (bK + u₀)) * g 1 + γK * g 2 + (ηK - (v₀ - v'')) * g 3 + (w'' - w₀ - 1) * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using
            linComb_mem hS 0 (u'' - (bK + u₀)) γK (ηK - (v₀ - v'')) 0 (w'' - w₀ - 1), ?_⟩
        have e1 : γK * g 2 + ηK * g 3 = xK := hrepXK.2.2
        have hη' : ηK * g 3 = (ηK - (v₀ - v'')) * g 3 + (v₀ - v'') * g 3 := by
          have : ηK = (ηK - (v₀ - v'')) + (v₀ - v'') := by omega
          conv_lhs => rw [this, add_mul]
        have hw' : (w'' - w₀) * g 5 = (w'' - w₀ - 1) * g 5 + g 5 := by
          have : w'' - w₀ = (w'' - w₀ - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
      · have heqη : v₀ - v'' = ηK + 1 := by omega
        apply hXK_no4
        refine ⟨(u'' - (bK + u₀)) * g 1 + (γK - 1) * g 2 + (w'' - w₀ - 1) * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using
            linComb_mem hS 0 (u'' - (bK + u₀)) (γK - 1) 0 0 (w'' - w₀ - 1), ?_⟩
        have e1 : γK * g 2 + ηK * g 3 = xK := hrepXK.2.2
        have hγ' : γK * g 2 = (γK - 1) * g 2 + g 2 := by
          have : γK = (γK - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hw' : (w'' - w₀) * g 5 = (w'' - w₀ - 1) * g 5 + g 5 := by
          have : w'' - w₀ = (w'' - w₀ - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        rw [heqη] at hrel_g3
        have : (ηK + 1) * g 3 = ηK * g 3 + g 3 := by ring
        omega
    · by_cases hcase2 : v₀ ≤ v''
      · have hrel_g1 : (bK + u₀ - u'') * g 1 = (v'' - v₀) * g 3 + (w'' - w₀) * g 5 := by
          have hZ : (((bK + u₀ - u'') * g 1 : ℕ) : ℤ) = (((v'' - v₀) * g 3 + (w'' - w₀) * g 5 : ℕ) : ℤ) := by
            have _c0 : ((bK + u₀ - u'' : ℕ) : ℤ) = (bK + u₀ : ℤ) - u'' := by omega
            have _c1 : ((v'' - v₀ : ℕ) : ℤ) = (v'' : ℤ) - v₀ := by omega
            have _c2 : ((w'' - w₀ : ℕ) : ℤ) = (w'' : ℤ) - w₀ := by omega
            have hQPz : (u'' : ℤ) * g 1 + v'' * g 3 + w'' * g 5 = ((bK + u₀ : ℕ) : ℤ) * g 1 + v₀ * g 3 + w₀ * g 5 := by
              exact_mod_cast hQ_eq_P
            push_cast at hQPz ⊢; simp only [_c0, _c1, _c2]; linarith only [hQPz]
          exact_mod_cast hZ
        apply hK_nc 0 (by decide) 5 (by decide)
        refine ⟨(bK - (bK + u₀ - u'')) * g 1 + (v'' - v₀) * g 3 + (w'' - w₀ - 1) * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using
            linComb_mem hS 0 (bK - (bK + u₀ - u'')) 0 (v'' - v₀) 0 (w'' - w₀ - 1), ?_⟩
        have e0 : 1 * g 0 + bK * g 1 = h₁ + (K - 1) * δ := by
          have hraw := hrep0.2.2; rw [haK] at hraw; exact hraw
        have hb' : bK * g 1 = (bK - (bK + u₀ - u'')) * g 1 + (bK + u₀ - u'') * g 1 := by
          have : bK = (bK - (bK + u₀ - u'')) + (bK + u₀ - u'') := by omega
          conv_lhs => rw [this, add_mul]
        have hw' : (w'' - w₀) * g 5 = (w'' - w₀ - 1) * g 5 + g 5 := by
          have : w'' - w₀ = (w'' - w₀ - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
      · set A₀ := bK + u₀ - u''
        set B₀ := v₀ - v''
        set C₀ := w'' - w₀
        have hA0_le : A₀ ≤ bK := by omega
        have hA0_pos : 1 ≤ A₀ := by omega
        have hB0_pos : 1 ≤ B₀ := by omega
        have hB0_le : B₀ ≤ ηK + 1 := by omega
        have hC0_pos : 1 ≤ C₀ := by omega
        have hrel_ABC : A₀ * g 1 + B₀ * g 3 = C₀ * g 5 := by
          have hZ : ((A₀ * g 1 + B₀ * g 3 : ℕ) : ℤ) = ((C₀ * g 5 : ℕ) : ℤ) := by
            have _c0 : (A₀ : ℤ) = (bK + u₀ : ℤ) - u'' := by omega
            have _c1 : (B₀ : ℤ) = (v₀ : ℤ) - v'' := by omega
            have _c2 : (C₀ : ℤ) = (w'' : ℤ) - w₀ := by omega
            have hQPz : (u'' : ℤ) * g 1 + v'' * g 3 + w'' * g 5 = ((bK + u₀ : ℕ) : ℤ) * g 1 + v₀ * g 3 + w₀ * g 5 := by
              exact_mod_cast hQ_eq_P
            push_cast at hQPz ⊢; simp only [_c0, _c1, _c2]; linarith only [hQPz]
          exact_mod_cast hZ
        have hFg5 : F + (g 5 : ℤ) = (bK : ℤ) * g 1 + (γK : ℤ) * g 2 + (ηK : ℤ) * g 3 := by
          have e0 : (g 0 : ℤ) + (bK : ℤ) * g 1 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by
            have : 1 * g 0 + bK * g 1 = h₁ + (K - 1) * δ := by have hraw := hrep0.2.2; rw [haK] at hraw; exact hraw
            have : g 0 + bK * g 1 = h₁ + (K - 1) * δ := by linarith only [this]
            exact_mod_cast this
          have eX : (γK : ℤ) * g 2 + (ηK : ℤ) * g 3 = (xK : ℤ) := by exact_mod_cast hrepXK.2.2
          unfold W05 at hxK
          linarith only [e0, eX, hxK]
        by_cases hBle : B₀ ≤ ηK
        · apply hS.symmetric.greatest_gap.1
          refine ⟨(bK - A₀) * g 1 + γK * g 2 + (ηK - B₀) * g 3 + (C₀ - 1) * g 5,
            by simpa only [zero_mul, add_zero, zero_add] using
              linComb_mem hS 0 (bK - A₀) γK (ηK - B₀) 0 (C₀ - 1), ?_⟩
          have _c0 : ((bK - A₀ : ℕ) : ℤ) = (bK : ℤ) - A₀ := by omega
          have _c1 : ((ηK - B₀ : ℕ) : ℤ) = (ηK : ℤ) - B₀ := by omega
          have _c2 : ((C₀ - 1 : ℕ) : ℤ) = (C₀ : ℤ) - 1 := by omega
          have hABCz : (A₀ : ℤ) * g 1 + (B₀ : ℤ) * g 3 = (C₀ : ℤ) * g 5 := by exact_mod_cast hrel_ABC
          push_cast; simp only [_c0, _c1, _c2]; linarith only [hFg5, hABCz]
        · have hBeq : B₀ = ηK + 1 := by omega
          by_cases hC2 : 2 ≤ C₀
          · apply hS.symmetric.greatest_gap.1
            refine ⟨(bK - A₀) * g 1 + (γK - 1) * g 2 + 1 * g 4 + (C₀ - 2) * g 5,
              by simpa only [zero_mul, add_zero, zero_add] using
                linComb_mem hS 0 (bK - A₀) (γK - 1) 0 1 (C₀ - 2), ?_⟩
            have _c0 : ((bK - A₀ : ℕ) : ℤ) = (bK : ℤ) - A₀ := by omega
            have _c1 : ((γK - 1 : ℕ) : ℤ) = (γK : ℤ) - 1 := by omega
            have _c2 : ((C₀ - 2 : ℕ) : ℤ) = (C₀ : ℤ) - 2 := by omega
            have hABCz : (A₀ : ℤ) * g 1 + ((ηK + 1 : ℕ) : ℤ) * g 3 = (C₀ : ℤ) * g 5 := by
              rw [← hBeq]; exact_mod_cast hrel_ABC
            have hs1z : (g 3 : ℤ) = g 2 + δ := by exact_mod_cast hs1
            have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
            push_cast at hABCz ⊢; simp only [_c0, _c1, _c2]; linarith only [hFg5, hABCz, hs1z, hs2z]
          · have hC1 : C₀ = 1 := by omega
            rw [hC1, one_mul] at hrel_ABC
            have hat := hS.gen_atom 5
            rcases hat.2.2 (A₀ * g 1) (H.nsmul_mem (hS.gen_mem 1) A₀)
              (B₀ * g 3) (H.nsmul_mem (hS.gen_mem 3) B₀) hrel_ABC.symm with hL | hR
            · have := Nat.mul_pos hA0_pos (hS.gen_pos 1); omega
            · have := Nat.mul_pos hB0_pos (hS.gen_pos 3); omega
  exact ⟨hv_all, u₀, v₀, w₀, hY_z, hPtop, hv_all u₀ v₀ w₀ hY_z, hu0_zero⟩

/-- Shared Step-2 comparison lemma (DN side): if `b₁ = 1`, `P_bot = ![a₁ + u'₀, v'₀, w'₀] ∈ Z_DN(F + δ)`
with `u'₀ = 0` when `d₁ ≥ 2`, and `Q ∈ Z_DN(F + δ)` has `Q 1 > v'₀`, then `minMult3 (gDn g) 1 ≤ Q 1 - v'₀`. -/
private theorem dn_corner_above_v0_gives_m2' {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ : ℕ}
    (hS : SixConstantStep H g F δ) (hh1 : h₁ ∈ B0145 g)
    {a₁ b₁ c₁ d₁ u'₀ v'₀ w'₀ : ℕ}
    (hrep0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hrep2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hb1 : b₁ = 1)
    (hPbot : ![a₁ + u'₀, v'₀, w'₀] ∈ Z_DN g (F + δ))
    (hu0_zero : 2 ≤ d₁ → u'₀ = 0)
    {Q : Fin 3 → ℕ} (hQ : Q ∈ Z_DN g (F + δ)) (hv_gt : v'₀ < Q 1) :
    minMult3 (gDn g) 1 ≤ Q 1 - v'₀ := by
  obtain ⟨_, _, _, _, _, h1_no2, _, _⟩ := B0145_spec hS hh1
  obtain ⟨hδle, h0_eq0, h0_eq2, _, _, _, _⟩ := B0145_h0_basics hS hh1 hrep0 hrep2
  have h0_pure : (a₁ + 1) * g 0 = h₁ - δ := by
    rw [hb1, Nat.sub_self, zero_mul, add_zero] at h0_eq0; exact h0_eq0
  have h1_e0 : a₁ * g 0 + g 1 = h₁ := by
    have : a₁ * g 0 + 1 * g 1 = h₁ := by rw [← hb1]; exact hrep0.2.2
    linarith only [this]
  have hQ_eq_P : Q 0 * g 0 + Q 1 * g 2 + Q 2 * g 4 = (a₁ + u'₀) * g 0 + v'₀ * g 2 + w'₀ * g 4 := by
    have h1 : (Q 0 * g 0 + Q 1 * g 2 + Q 2 * g 4 : ℤ) = F + δ := by simpa [Z_DN, dot3, gDn] using hQ
    have h2 : ((a₁ + u'₀) * g 0 + v'₀ * g 2 + w'₀ * g 4 : ℤ) = F + δ := by
      simpa [Z_DN, dot3, gDn] using hPbot
    exact_mod_cast (h1.trans h2.symm)
  by_cases hd2 : 2 ≤ d₁
  · have hu0 : u'₀ = 0 := hu0_zero hd2
    rw [hu0, add_zero] at hQ_eq_P
    -- `h_{-1} = (a₁ + 1) g 0 - δ = (c₁ + 2) g 4 + (d₁ - 2) g 5 ∈ H` forces `Q 0 ≤ a₁`!
    have hQ0_le : Q 0 ≤ a₁ := by
      by_contra hgt
      have hI : ![a₁ + 1, 0, 0] ∈ I_DN H g δ := by
        refine ⟨(c₁ + 2) * g 4 + (d₁ - 2) * g 5, pair_lin_mem hS 4 5 _ _, ?_⟩
        simp only [W_DN, dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
        have hd' : (d₁ - 1) * g 5 = (d₁ - 2) * g 5 + g 5 := by
          have : d₁ - 1 = (d₁ - 2) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hc' : (c₁ + 2) * g 4 = (c₁ + 1) * g 4 + g 4 := by ring
        have hs2 := g_step2 hS
        omega
      have hnotD := ((proposition_2_4_z3dual_proved hS).1.2 ![a₁ + 1, 0, 0]).mp hI
      apply hnotD
      refine ⟨Q, hQ, fun i => ?_⟩
      fin_cases i <;> simp <;> omega
    by_cases hw : Q 2 ≤ w'₀
    · apply minMult3_le (r := ![a₁ - Q 0, 0, w'₀ - Q 2]) (by omega) (by simp)
      simp only [dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
      have hZ : (((Q 1 - v'₀) * g 2 : ℕ) : ℤ) = (((a₁ - Q 0) * g 0 + (w'₀ - Q 2) * g 4 : ℕ) : ℤ) := by
        have _c0 : ((Q 1 - v'₀ : ℕ) : ℤ) = (Q 1 : ℤ) - v'₀ := by omega
        have _c1 : ((a₁ - Q 0 : ℕ) : ℤ) = (a₁ : ℤ) - Q 0 := by omega
        have _c2 : ((w'₀ - Q 2 : ℕ) : ℤ) = (w'₀ : ℤ) - Q 2 := by omega
        have hQPz : (Q 0 : ℤ) * g 0 + Q 1 * g 2 + Q 2 * g 4 = a₁ * g 0 + v'₀ * g 2 + w'₀ * g 4 := by
          exact_mod_cast hQ_eq_P
        push_cast; simp only [_c0, _c1, _c2]; linarith only [hQPz]
      exact_mod_cast hZ
    · -- `Q 2 > w'₀`: `(a₁ - Q 0) g 0 = (Q 1 - v'₀) g 2 + (Q 2 - w'₀) g 4` -> `h₁ - g 2 ∈ H`!
      exfalso; apply h1_no2
      have hrel : (a₁ - Q 0) * g 0 = (Q 1 - v'₀) * g 2 + (Q 2 - w'₀) * g 4 := by
        have hZ : (((a₁ - Q 0) * g 0 : ℕ) : ℤ) = (((Q 1 - v'₀) * g 2 + (Q 2 - w'₀) * g 4 : ℕ) : ℤ) := by
          have _c0 : ((a₁ - Q 0 : ℕ) : ℤ) = (a₁ : ℤ) - Q 0 := by omega
          have _c1 : ((Q 1 - v'₀ : ℕ) : ℤ) = (Q 1 : ℤ) - v'₀ := by omega
          have _c2 : ((Q 2 - w'₀ : ℕ) : ℤ) = (Q 2 : ℤ) - w'₀ := by omega
          have hQPz : (Q 0 : ℤ) * g 0 + Q 1 * g 2 + Q 2 * g 4 = a₁ * g 0 + v'₀ * g 2 + w'₀ * g 4 := by
            exact_mod_cast hQ_eq_P
          push_cast; simp only [_c0, _c1, _c2]; linarith only [hQPz]
        exact_mod_cast hZ
      refine ⟨Q 0 * g 0 + g 1 + (Q 1 - v'₀ - 1) * g 2 + (Q 2 - w'₀) * g 4,
        by simpa only [zero_mul, one_mul, add_zero, zero_add] using
          linComb_mem hS (Q 0) 1 (Q 1 - v'₀ - 1) 0 (Q 2 - w'₀) 0, ?_⟩
      have ha' : a₁ * g 0 = Q 0 * g 0 + (a₁ - Q 0) * g 0 := by
        have : a₁ = Q 0 + (a₁ - Q 0) := by omega
        conv_lhs => rw [this, add_mul]
      have hv' : (Q 1 - v'₀) * g 2 = (Q 1 - v'₀ - 1) * g 2 + g 2 := by
        have : Q 1 - v'₀ = (Q 1 - v'₀ - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      omega
  · -- `d₁ = 1`: `h₀ = (a₁ + 1) g 0 = (c₁ + 1) g 4`
    have hd1 : d₁ = 1 := by
      have := (B0145_rep_pos hS hh1).2 c₁ d₁ hrep2; omega
    have htrade : (a₁ + 1) * g 0 = (c₁ + 1) * g 4 := by
      rw [hd1, Nat.sub_self, zero_mul, add_zero] at h0_eq2; omega
    have h1_e2 : c₁ * g 4 + g 5 = h₁ := by
      have : c₁ * g 4 + 1 * g 5 = h₁ := by rw [← hd1]; exact hrep2.2.2
      linarith only [this]
    -- Reduce both `a₁ + u'₀` and `Q 0` modulo `a₁ + 1`
    set q1 := (a₁ + u'₀) / (a₁ + 1)
    set uhat := (a₁ + u'₀) % (a₁ + 1)
    set what := w'₀ + q1 * (c₁ + 1)
    set q2 := Q 0 / (a₁ + 1)
    set util := Q 0 % (a₁ + 1)
    set wtil := Q 2 + q2 * (c₁ + 1)
    have huhat_le : uhat ≤ a₁ := by
      have := Nat.mod_lt (a₁ + u'₀) (show 0 < a₁ + 1 by omega); omega
    have hutil_le : util ≤ a₁ := by
      have := Nat.mod_lt (Q 0) (show 0 < a₁ + 1 by omega); omega
    have hred : util * g 0 + Q 1 * g 2 + wtil * g 4 = uhat * g 0 + v'₀ * g 2 + what * g 4 := by
      have hdiv1 : a₁ + u'₀ = q1 * (a₁ + 1) + uhat := by
        rw [mul_comm]; exact (Nat.div_add_mod (a₁ + u'₀) (a₁ + 1)).symm
      have hdiv2 : Q 0 = q2 * (a₁ + 1) + util := by
        rw [mul_comm]; exact (Nat.div_add_mod (Q 0) (a₁ + 1)).symm
      have h1 : (a₁ + u'₀) * g 0 = q1 * ((c₁ + 1) * g 4) + uhat * g 0 := by
        rw [hdiv1, add_mul, mul_assoc, htrade]
      have h2 : Q 0 * g 0 = q2 * ((c₁ + 1) * g 4) + util * g 0 := by
        rw [hdiv2, add_mul, mul_assoc, htrade]
      have h3 : what * g 4 = w'₀ * g 4 + q1 * ((c₁ + 1) * g 4) := by
        dsimp [what]; rw [add_mul, mul_assoc]
      have h4 : wtil * g 4 = Q 2 * g 4 + q2 * ((c₁ + 1) * g 4) := by
        dsimp [wtil]; rw [add_mul, mul_assoc]
      linarith only [hQ_eq_P, h1, h2, h3, h4]
    by_cases hu : util ≤ uhat
    · by_cases hw : wtil ≤ what
      · apply minMult3_le (r := ![uhat - util, 0, what - wtil]) (by omega) (by simp)
        simp only [dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
        have hZ : (((Q 1 - v'₀) * g 2 : ℕ) : ℤ) = (((uhat - util) * g 0 + (what - wtil) * g 4 : ℕ) : ℤ) := by
          have _c0 : ((Q 1 - v'₀ : ℕ) : ℤ) = (Q 1 : ℤ) - v'₀ := by omega
          have _c1 : ((uhat - util : ℕ) : ℤ) = (uhat : ℤ) - util := by omega
          have _c2 : ((what - wtil : ℕ) : ℤ) = (what : ℤ) - wtil := by omega
          have hrz : (util : ℤ) * g 0 + Q 1 * g 2 + wtil * g 4 = uhat * g 0 + v'₀ * g 2 + what * g 4 := by
            exact_mod_cast hred
          push_cast; simp only [_c0, _c1, _c2]; linarith only [hrz]
        exact_mod_cast hZ
      · -- `util ≤ uhat` and `what < wtil`: `(uhat - util) g 0 = (Q 1 - v'₀) g 2 + (wtil - what) g 4` -> `h₁ - g 2 ∈ H`!
        exfalso; apply h1_no2
        have hrel : (uhat - util) * g 0 = (Q 1 - v'₀) * g 2 + (wtil - what) * g 4 := by
          have hZ : (((uhat - util) * g 0 : ℕ) : ℤ) = (((Q 1 - v'₀) * g 2 + (wtil - what) * g 4 : ℕ) : ℤ) := by
            have _c0 : ((uhat - util : ℕ) : ℤ) = (uhat : ℤ) - util := by omega
            have _c1 : ((Q 1 - v'₀ : ℕ) : ℤ) = (Q 1 : ℤ) - v'₀ := by omega
            have _c2 : ((wtil - what : ℕ) : ℤ) = (wtil : ℤ) - what := by omega
            have hrz : (util : ℤ) * g 0 + Q 1 * g 2 + wtil * g 4 = uhat * g 0 + v'₀ * g 2 + what * g 4 := by
              exact_mod_cast hred
            push_cast; simp only [_c0, _c1, _c2]; linarith only [hrz]
          exact_mod_cast hZ
        refine ⟨(a₁ - (uhat - util)) * g 0 + g 1 + (Q 1 - v'₀ - 1) * g 2 + (wtil - what) * g 4,
          by simpa only [zero_mul, one_mul, add_zero, zero_add] using
            linComb_mem hS (a₁ - (uhat - util)) 1 (Q 1 - v'₀ - 1) 0 (wtil - what) 0, ?_⟩
        have ha' : a₁ * g 0 = (a₁ - (uhat - util)) * g 0 + (uhat - util) * g 0 := by
          have : a₁ = (a₁ - (uhat - util)) + (uhat - util) := by omega
          conv_lhs => rw [this, add_mul]
        have hv' : (Q 1 - v'₀) * g 2 = (Q 1 - v'₀ - 1) * g 2 + g 2 := by
          have : Q 1 - v'₀ = (Q 1 - v'₀ - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
    · -- `uhat < util`: must have `wtil < what`
      have hw_lt : wtil < what := by
        by_contra hge
        have h1 : uhat * g 0 ≤ util * g 0 := Nat.mul_le_mul_right _ (by omega)
        have h2 : v'₀ * g 2 + g 2 ≤ Q 1 * g 2 := by
          have : (v'₀ + 1) * g 2 ≤ Q 1 * g 2 := Nat.mul_le_mul_right _ (by omega)
          linarith only [this]
        have h3 : what * g 4 ≤ wtil * g 4 := Nat.mul_le_mul_right _ (by omega)
        have := hS.gen_pos 2; omega
      have hrel_w : (what - wtil) * g 4 = (util - uhat) * g 0 + (Q 1 - v'₀) * g 2 := by
        have hZ : (((what - wtil) * g 4 : ℕ) : ℤ) = (((util - uhat) * g 0 + (Q 1 - v'₀) * g 2 : ℕ) : ℤ) := by
          have _c0 : ((what - wtil : ℕ) : ℤ) = (what : ℤ) - wtil := by omega
          have _c1 : ((util - uhat : ℕ) : ℤ) = (util : ℤ) - uhat := by omega
          have _c2 : ((Q 1 - v'₀ : ℕ) : ℤ) = (Q 1 : ℤ) - v'₀ := by omega
          have hrz : (util : ℤ) * g 0 + Q 1 * g 2 + wtil * g 4 = uhat * g 0 + v'₀ * g 2 + what * g 4 := by
            exact_mod_cast hred
          push_cast; simp only [_c0, _c1, _c2]; linarith only [hrz]
        exact_mod_cast hZ
      set Qw := (what - wtil) / (c₁ + 1)
      set Rw := (what - wtil) % (c₁ + 1)
      have hRw_le : Rw ≤ c₁ := by
        have := Nat.mod_lt (what - wtil) (show 0 < c₁ + 1 by omega); omega
      have hdiv_w : what - wtil = Qw * (c₁ + 1) + Rw := by
        rw [mul_comm]; exact (Nat.div_add_mod (what - wtil) (c₁ + 1)).symm
      by_cases hQw0 : Qw = 0
      · -- `what - wtil = Rw ≤ c₁`: substitute into `h₁ = c₁ g 4 + g 5` -> `h₁ - g 2 ∈ H`!
        exfalso; apply h1_no2
        have hRw_eq : what - wtil = Rw := by rw [hQw0, zero_mul, zero_add] at hdiv_w; exact hdiv_w
        rw [hRw_eq] at hrel_w
        refine ⟨(util - uhat) * g 0 + (Q 1 - v'₀ - 1) * g 2 + (c₁ - Rw) * g 4 + g 5,
          by simpa only [zero_mul, one_mul, add_zero, zero_add] using
            linComb_mem hS (util - uhat) 0 (Q 1 - v'₀ - 1) 0 (c₁ - Rw) 1, ?_⟩
        have hc' : c₁ * g 4 = (c₁ - Rw) * g 4 + Rw * g 4 := by
          have : c₁ = (c₁ - Rw) + Rw := by omega
          conv_lhs => rw [this, add_mul]
        have hv' : (Q 1 - v'₀) * g 2 = (Q 1 - v'₀ - 1) * g 2 + g 2 := by
          have : Q 1 - v'₀ = (Q 1 - v'₀ - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
      · -- `Qw ≥ 1`: trade `Qw * (c₁ + 1) g 4 = Qw * (a₁ + 1) g 0`, cancel `(util - uhat) g 0`!
        have h1q : a₁ + 1 ≤ Qw * (a₁ + 1) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hQw0)
        have hge_u : util - uhat ≤ Qw * (a₁ + 1) := by omega
        apply minMult3_le (r := ![Qw * (a₁ + 1) - (util - uhat), 0, Rw]) (by omega) (by simp)
        simp only [dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
        have h1 : (what - wtil) * g 4 = Qw * ((a₁ + 1) * g 0) + Rw * g 4 := by
          rw [hdiv_w, add_mul, mul_assoc, ← htrade]
        have h2 : (Qw * (a₁ + 1)) * g 0 = (Qw * (a₁ + 1) - (util - uhat)) * g 0 + (util - uhat) * g 0 := by
          have : Qw * (a₁ + 1) = (Qw * (a₁ + 1) - (util - uhat)) + (util - uhat) := by omega
          conv_lhs => rw [this, add_mul]
        have h3 : Qw * ((a₁ + 1) * g 0) = (Qw * (a₁ + 1)) * g 0 := (mul_assoc _ _ _).symm
        omega

/-- Mirror of Step-2 comparison lemma (UP side): if `aK = 1`, `P_top = ![bK + u₀, v₀, w₀] ∈ Z_UP(F - δ)`
with `u₀ = 0` when `cK ≥ 2`, and `P ∈ Z_UP(F - δ)` has `P 1 > v₀`, then `minMult3 (gUp g) 1 ≤ P 1 - v₀`. -/
private theorem up_corner_above_v0_gives_m3 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (hK1 : 1 ≤ K) (hhK : h₁ + (K - 1) * δ ∈ B0145 g)
    {aK bK cK dK u₀ v₀ w₀ : ℕ}
    (hrep0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrep2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK)
    (haK : aK = 1)
    (hPtop : ![bK + u₀, v₀, w₀] ∈ Z_UP g (F - δ))
    (hu0_zero : 2 ≤ cK → u₀ = 0)
    {P : Fin 3 → ℕ} (hP : P ∈ Z_UP g (F - δ)) (hv_gt : v₀ < P 1) :
    minMult3 (gUp g) 1 ≤ P 1 - v₀ := by
  obtain ⟨_, _, _, _, _, _, hK_no3, _⟩ := B0145_spec hS hhK
  obtain ⟨hK1_eq0, hK1_eq2, _, _, _, _⟩ := B0145_hK1_basics hS hK1 hhK hrep0 hrep2
  have hK1_pure : (bK + 1) * g 1 = h₁ + K * δ := by
    rw [haK, Nat.sub_self, zero_mul, zero_add] at hK1_eq0; exact hK1_eq0
  have hK_e0 : g 0 + bK * g 1 = h₁ + (K - 1) * δ := by
    have : 1 * g 0 + bK * g 1 = h₁ + (K - 1) * δ := by have hraw := hrep0.2.2; rw [haK] at hraw; exact hraw
    linarith only [this]
  have hP_eq_P : P 0 * g 1 + P 1 * g 3 + P 2 * g 5 = (bK + u₀) * g 1 + v₀ * g 3 + w₀ * g 5 := by
    have h1 : (P 0 * g 1 + P 1 * g 3 + P 2 * g 5 : ℤ) = F - δ := by simpa [Z_UP, dot3, gUp] using hP
    have h2 : ((bK + u₀) * g 1 + v₀ * g 3 + w₀ * g 5 : ℤ) = F - δ := by
      simpa [Z_UP, dot3, gUp] using hPtop
    exact_mod_cast (h1.trans h2.symm)
  by_cases hc2 : 2 ≤ cK
  · have hu0 : u₀ = 0 := hu0_zero hc2
    rw [hu0, add_zero] at hP_eq_P
    -- `h_{K+2} = (bK + 1) g 1 + δ = (cK - 2) g 4 + (dK + 2) g 5 ∈ H` forces `P 0 ≤ bK`!
    have hP0_le : P 0 ≤ bK := by
      by_contra hgt
      have hI : ![bK + 1, 0, 0] ∈ I_UP H g δ := by
        refine ⟨(cK - 2) * g 4 + (dK + 2) * g 5, pair_lin_mem hS 4 5 _ _, ?_⟩
        simp only [W_UP, dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
        have hc' : (cK - 1) * g 4 = (cK - 2) * g 4 + g 4 := by
          have : cK - 1 = (cK - 2) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hd' : (dK + 2) * g 5 = (dK + 1) * g 5 + g 5 := by ring
        have hs2 := g_step2 hS
        omega
      have hnotD := ((proposition_2_4_z3dual_proved hS).1.1 ![bK + 1, 0, 0]).mp hI
      apply hnotD
      refine ⟨P, hP, fun i => ?_⟩
      fin_cases i <;> simp <;> omega
    by_cases hw : P 2 ≤ w₀
    · apply minMult3_le (r := ![bK - P 0, 0, w₀ - P 2]) (by omega) (by simp)
      simp only [dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
      have hZ : (((P 1 - v₀) * g 3 : ℕ) : ℤ) = (((bK - P 0) * g 1 + (w₀ - P 2) * g 5 : ℕ) : ℤ) := by
        have _c0 : ((P 1 - v₀ : ℕ) : ℤ) = (P 1 : ℤ) - v₀ := by omega
        have _c1 : ((bK - P 0 : ℕ) : ℤ) = (bK : ℤ) - P 0 := by omega
        have _c2 : ((w₀ - P 2 : ℕ) : ℤ) = (w₀ : ℤ) - P 2 := by omega
        have hPPz : (P 0 : ℤ) * g 1 + P 1 * g 3 + P 2 * g 5 = bK * g 1 + v₀ * g 3 + w₀ * g 5 := by
          exact_mod_cast hP_eq_P
        push_cast; simp only [_c0, _c1, _c2]; linarith only [hPPz]
      exact_mod_cast hZ
    · exfalso; apply hK_no3
      have hrel : (bK - P 0) * g 1 = (P 1 - v₀) * g 3 + (P 2 - w₀) * g 5 := by
        have hZ : (((bK - P 0) * g 1 : ℕ) : ℤ) = (((P 1 - v₀) * g 3 + (P 2 - w₀) * g 5 : ℕ) : ℤ) := by
          have _c0 : ((bK - P 0 : ℕ) : ℤ) = (bK : ℤ) - P 0 := by omega
          have _c1 : ((P 1 - v₀ : ℕ) : ℤ) = (P 1 : ℤ) - v₀ := by omega
          have _c2 : ((P 2 - w₀ : ℕ) : ℤ) = (P 2 : ℤ) - w₀ := by omega
          have hPPz : (P 0 : ℤ) * g 1 + P 1 * g 3 + P 2 * g 5 = bK * g 1 + v₀ * g 3 + w₀ * g 5 := by
            exact_mod_cast hP_eq_P
          push_cast; simp only [_c0, _c1, _c2]; linarith only [hPPz]
        exact_mod_cast hZ
      refine ⟨g 0 + P 0 * g 1 + (P 1 - v₀ - 1) * g 3 + (P 2 - w₀) * g 5,
        by simpa only [zero_mul, one_mul, add_zero, zero_add] using
          linComb_mem hS 1 (P 0) 0 (P 1 - v₀ - 1) 0 (P 2 - w₀), ?_⟩
      have hb' : bK * g 1 = P 0 * g 1 + (bK - P 0) * g 1 := by
        have : bK = P 0 + (bK - P 0) := by omega
        conv_lhs => rw [this, add_mul]
      have hv' : (P 1 - v₀) * g 3 = (P 1 - v₀ - 1) * g 3 + g 3 := by
        have : P 1 - v₀ = (P 1 - v₀ - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      omega
  · -- `cK = 1`: `h_{K+1} = (bK + 1) g 1 = (dK + 1) g 5`
    have hc1 : cK = 1 := by
      have := (B0145_rep_pos hS hhK).2 cK dK hrep2; omega
    have htrade : (bK + 1) * g 1 = (dK + 1) * g 5 := by
      rw [hc1, Nat.sub_self, zero_mul, zero_add] at hK1_eq2; omega
    have hK_e2 : g 4 + dK * g 5 = h₁ + (K - 1) * δ := by
      have : 1 * g 4 + dK * g 5 = h₁ + (K - 1) * δ := by have hraw := hrep2.2.2; rw [hc1] at hraw; exact hraw
      linarith only [this]
    set q1 := (bK + u₀) / (bK + 1)
    set uhat := (bK + u₀) % (bK + 1)
    set what := w₀ + q1 * (dK + 1)
    set q2 := P 0 / (bK + 1)
    set util := P 0 % (bK + 1)
    set wtil := P 2 + q2 * (dK + 1)
    have huhat_le : uhat ≤ bK := by
      have := Nat.mod_lt (bK + u₀) (show 0 < bK + 1 by omega); omega
    have hutil_le : util ≤ bK := by
      have := Nat.mod_lt (P 0) (show 0 < bK + 1 by omega); omega
    have hred : util * g 1 + P 1 * g 3 + wtil * g 5 = uhat * g 1 + v₀ * g 3 + what * g 5 := by
      have hdiv1 : bK + u₀ = q1 * (bK + 1) + uhat := by
        rw [mul_comm]; exact (Nat.div_add_mod (bK + u₀) (bK + 1)).symm
      have hdiv2 : P 0 = q2 * (bK + 1) + util := by
        rw [mul_comm]; exact (Nat.div_add_mod (P 0) (bK + 1)).symm
      have h1 : (bK + u₀) * g 1 = q1 * ((dK + 1) * g 5) + uhat * g 1 := by
        rw [hdiv1, add_mul, mul_assoc, htrade]
      have h2 : P 0 * g 1 = q2 * ((dK + 1) * g 5) + util * g 1 := by
        rw [hdiv2, add_mul, mul_assoc, htrade]
      have h3 : what * g 5 = w₀ * g 5 + q1 * ((dK + 1) * g 5) := by
        dsimp [what]; rw [add_mul, mul_assoc]
      have h4 : wtil * g 5 = P 2 * g 5 + q2 * ((dK + 1) * g 5) := by
        dsimp [wtil]; rw [add_mul, mul_assoc]
      linarith only [hP_eq_P, h1, h2, h3, h4]
    by_cases hu : util ≤ uhat
    · by_cases hw : wtil ≤ what
      · apply minMult3_le (r := ![uhat - util, 0, what - wtil]) (by omega) (by simp)
        simp only [dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
        have hZ : (((P 1 - v₀) * g 3 : ℕ) : ℤ) = (((uhat - util) * g 1 + (what - wtil) * g 5 : ℕ) : ℤ) := by
          have _c0 : ((P 1 - v₀ : ℕ) : ℤ) = (P 1 : ℤ) - v₀ := by omega
          have _c1 : ((uhat - util : ℕ) : ℤ) = (uhat : ℤ) - util := by omega
          have _c2 : ((what - wtil : ℕ) : ℤ) = (what : ℤ) - wtil := by omega
          have hrz : (util : ℤ) * g 1 + P 1 * g 3 + wtil * g 5 = uhat * g 1 + v₀ * g 3 + what * g 5 := by
            exact_mod_cast hred
          push_cast; simp only [_c0, _c1, _c2]; linarith only [hrz]
        exact_mod_cast hZ
      · exfalso; apply hK_no3
        have hrel : (uhat - util) * g 1 = (P 1 - v₀) * g 3 + (wtil - what) * g 5 := by
          have hZ : (((uhat - util) * g 1 : ℕ) : ℤ) = (((P 1 - v₀) * g 3 + (wtil - what) * g 5 : ℕ) : ℤ) := by
            have _c0 : ((uhat - util : ℕ) : ℤ) = (uhat : ℤ) - util := by omega
            have _c1 : ((P 1 - v₀ : ℕ) : ℤ) = (P 1 : ℤ) - v₀ := by omega
            have _c2 : ((wtil - what : ℕ) : ℤ) = (wtil : ℤ) - what := by omega
            have hrz : (util : ℤ) * g 1 + P 1 * g 3 + wtil * g 5 = uhat * g 1 + v₀ * g 3 + what * g 5 := by
              exact_mod_cast hred
            push_cast; simp only [_c0, _c1, _c2]; linarith only [hrz]
          exact_mod_cast hZ
        refine ⟨g 0 + (bK - (uhat - util)) * g 1 + (P 1 - v₀ - 1) * g 3 + (wtil - what) * g 5,
          by simpa only [zero_mul, one_mul, add_zero, zero_add] using
            linComb_mem hS 1 (bK - (uhat - util)) 0 (P 1 - v₀ - 1) 0 (wtil - what), ?_⟩
        have hb' : bK * g 1 = (bK - (uhat - util)) * g 1 + (uhat - util) * g 1 := by
          have : bK = (bK - (uhat - util)) + (uhat - util) := by omega
          conv_lhs => rw [this, add_mul]
        have hv' : (P 1 - v₀) * g 3 = (P 1 - v₀ - 1) * g 3 + g 3 := by
          have : P 1 - v₀ = (P 1 - v₀ - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
    · have hw_lt : wtil < what := by
        by_contra hge
        have h1 : uhat * g 1 ≤ util * g 1 := Nat.mul_le_mul_right _ (by omega)
        have h2 : v₀ * g 3 + g 3 ≤ P 1 * g 3 := by
          have : (v₀ + 1) * g 3 ≤ P 1 * g 3 := Nat.mul_le_mul_right _ (by omega)
          linarith only [this]
        have h3 : what * g 5 ≤ wtil * g 5 := Nat.mul_le_mul_right _ (by omega)
        have := hS.gen_pos 3; omega
      have hrel_w : (what - wtil) * g 5 = (util - uhat) * g 1 + (P 1 - v₀) * g 3 := by
        have hZ : (((what - wtil) * g 5 : ℕ) : ℤ) = (((util - uhat) * g 1 + (P 1 - v₀) * g 3 : ℕ) : ℤ) := by
          have _c0 : ((what - wtil : ℕ) : ℤ) = (what : ℤ) - wtil := by omega
          have _c1 : ((util - uhat : ℕ) : ℤ) = (util : ℤ) - uhat := by omega
          have _c2 : ((P 1 - v₀ : ℕ) : ℤ) = (P 1 : ℤ) - v₀ := by omega
          have hrz : (util : ℤ) * g 1 + P 1 * g 3 + wtil * g 5 = uhat * g 1 + v₀ * g 3 + what * g 5 := by
            exact_mod_cast hred
          push_cast; simp only [_c0, _c1, _c2]; linarith only [hrz]
        exact_mod_cast hZ
      set Qw := (what - wtil) / (dK + 1)
      set Rw := (what - wtil) % (dK + 1)
      have hRw_le : Rw ≤ dK := by
        have := Nat.mod_lt (what - wtil) (show 0 < dK + 1 by omega); omega
      have hdiv_w : what - wtil = Qw * (dK + 1) + Rw := by
        rw [mul_comm]; exact (Nat.div_add_mod (what - wtil) (dK + 1)).symm
      by_cases hQw0 : Qw = 0
      · exfalso; apply hK_no3
        have hRw_eq : what - wtil = Rw := by rw [hQw0, zero_mul, zero_add] at hdiv_w; exact hdiv_w
        rw [hRw_eq] at hrel_w
        refine ⟨(util - uhat) * g 1 + (P 1 - v₀ - 1) * g 3 + g 4 + (dK - Rw) * g 5,
          by simpa only [zero_mul, one_mul, add_zero, zero_add] using
            linComb_mem hS 0 (util - uhat) 0 (P 1 - v₀ - 1) 1 (dK - Rw), ?_⟩
        have hd' : dK * g 5 = (dK - Rw) * g 5 + Rw * g 5 := by
          have : dK = (dK - Rw) + Rw := by omega
          conv_lhs => rw [this, add_mul]
        have hv' : (P 1 - v₀) * g 3 = (P 1 - v₀ - 1) * g 3 + g 3 := by
          have : P 1 - v₀ = (P 1 - v₀ - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
      · have h1q : bK + 1 ≤ Qw * (bK + 1) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hQw0)
        have hge_u : util - uhat ≤ Qw * (bK + 1) := by omega
        apply minMult3_le (r := ![Qw * (bK + 1) - (util - uhat), 0, Rw]) (by omega) (by simp)
        simp only [dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
        have h1 : (what - wtil) * g 5 = Qw * ((bK + 1) * g 1) + Rw * g 5 := by
          rw [hdiv_w, add_mul, mul_assoc, ← htrade]
        have h2 : (Qw * (bK + 1)) * g 1 = (Qw * (bK + 1) - (util - uhat)) * g 1 + (util - uhat) * g 1 := by
          have : Qw * (bK + 1) = (Qw * (bK + 1) - (util - uhat)) + (util - uhat) := by omega
          conv_lhs => rw [this, add_mul]
        have h3 : Qw * ((bK + 1) * g 1) = (Qw * (bK + 1)) * g 1 := (mul_assoc _ _ _).symm
        omega

/-! ### Proposition 6.4: Sharp Bound for Half-Stopped Walks (`BA`/`AB` -> `K ≤ 3`) -/

/-- `BA` case with `b₁ = 1`. -/
private theorem ba_upper_b1_eq_1 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (hwalk : IsMaximalWalk (B0145 g) δ h₁ K)
    (hloB : lowerStopType H g δ h₁ 0 2 = StopType.B)
    (hhiA : upperStopType H g δ h₁ K 0 2 = StopType.A)
    {a₁ b₁ c₁ d₁ : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hb1 : b₁ = 1) : K ≤ 3 := by
  by_contra hK4
  have hK : 4 ≤ K := by omega
  have hcont := hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hh2 : h₁ + δ ∈ B0145 g := by simpa using hcont.2 1 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  obtain ⟨aK, bK, hrepK_0, haK, hbK⟩ := (B0145_reps hS hhK).1
  obtain ⟨cK, dK, hrepK_2, hcK, hdK⟩ := (B0145_reps hS hhK).2.1
  obtain ⟨x₁, γ₁, η₁, hx1, hrepX1⟩ := (B0145_reps hS hh1).2.2
  obtain ⟨hshift_a, hshift_b, hshift_c, hshift_d⟩ :=
    walk_linear_shift hS hcont hrep1_0 hrep1_2 (K - 1) (by omega) aK bK cK dK hrepK_0 hrepK_2
  obtain ⟨hno3_h0, hnc_h0, _⟩ := lower_stopB_spec hS hwalk hloB hrep1_0 hrep1_2
  obtain ⟨_, _, u'₀, v'₀, w'₀, _, hPbot, hv0_le, hu0_zero⟩ :=
    ba_step1_v0_le_gamma1 hS hh1 hrep1_0 hrep1_2 hx1 hrepX1 hb1 hno3_h0 hnc_h0
  -- Upper Type-A: `h_{K+1} - g 2 ∈ H` lies in `S_DN`
  have habs : absentPair 0 2 = 1 := by decide
  have hA_mem : IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 2) := by
    unfold upperStopType at hhiA; rw [habs] at hhiA
    by_cases hA : IsUpperStopA H g δ h₁ K 1
    · exact hA
    · by_cases hC : IsUpperStopC H g δ h₁ K 0 2 1 <;> simp [hA, hC] at hhiA
  obtain ⟨mA, hmAH, hmAeq⟩ := hA_mem
  obtain ⟨hhK_mem, _, _, _, _, hK_no2, _, _⟩ := B0145_spec hS hhK
  have hs0 := g_step0 hS; have hs1 := g_step1 hS; have hs2 := g_step2 hS
  have hKstep : (K - 1) * δ + δ = K * δ := by
    have : K = (K - 1) + 1 := by omega
    conv_rhs => rw [this, add_mul, one_mul]
  have hmA_no1 : ¬ IntMem H ((mA : ℤ) - g 1) := by
    intro ⟨w, hwH, hweq⟩; apply hK_no2; exact ⟨w + g 0, H.add_mem hwH (hS.gen_mem 0), by omega⟩
  have hmA_no3 : ¬ IntMem H ((mA : ℤ) - g 3) := by
    intro ⟨w, hwH, hweq⟩; apply hK_no2; exact ⟨w + g 2, H.add_mem hwH (hS.gen_mem 2), by omega⟩
  have hmA_no5 : ¬ IntMem H ((mA : ℤ) - g 5) := by
    intro ⟨w, hwH, hweq⟩; apply hK_no2; exact ⟨w + g 4, H.add_mem hwH (hS.gen_mem 4), by omega⟩
  have hSdn_ex : ∃ q', ∃ p' s', p' * g 0 + q' * g 2 + s' * g 4 = mA := by
    obtain ⟨y, hy⟩ := mem_S_DN_of_excludes_odd hS hmAH hmA_no1 hmA_no3 hmA_no5
    exact ⟨y 1, y 0, y 2, by simpa [dot3, gDn] using hy⟩
  classical
  set q' := Nat.find hSdn_ex
  obtain ⟨p', s', hpqs0⟩ := Nat.find_spec hSdn_ex
  have hpqs' : p' * g 0 + q' * g 2 + s' * g 4 = mA := hpqs0
  have hq'_lt : q' < minMult3 (gDn g) 1 := by
    by_contra hge
    have hgDn_pos : ∀ i : Fin 3, 0 < gDn g i := fun i => by fin_cases i <;> exact hS.gen_pos _
    obtain ⟨hm2_pos, r', hr'1, hrel⟩ := minMult3_spec (gDn g) hgDn_pos 1
    change minMult3 (gDn g) 1 * g 2 = r' 0 * g 0 + r' 1 * g 2 + r' 2 * g 4 at hrel
    rw [hr'1, zero_mul, add_zero] at hrel
    have hlt : q' - minMult3 (gDn g) 1 < q' := by omega
    apply Nat.find_min hSdn_ex hlt
    refine ⟨p' + r' 0, s' + r' 2, ?_⟩
    have hq_split : q' * g 2 = (q' - minMult3 (gDn g) 1) * g 2 + minMult3 (gDn g) 1 * g 2 := by
      have : q' = (q' - minMult3 (gDn g) 1) + minMult3 (gDn g) 1 := by omega
      conv_lhs => rw [this, add_mul]
    linarith only [hpqs', hq_split, hrel]
  -- `W_{K+1} := F - h_K + g 2 ∈ ⟨g 0, g 4⟩`
  obtain ⟨W, hWH, hWeq⟩ := hS.symmetric.complement_of_gap hK_no2
  have hWeq' : (W : ℤ) = F - ((h₁ + (K - 1) * δ : ℕ) : ℤ) + g 2 := by linarith only [hWeq]
  have hmA_W : (mA : ℤ) + W = F + δ := by omega
  have hW_no_odd (j : Fin 3) : ¬ IntMem H ((W : ℤ) - g ⟨2 * j.val + 1, by omega⟩) := by
    intro ⟨w, hwH, hweq⟩
    have hgen : IntMem H (g ⟨2 * j.val, by omega⟩) := ⟨_, hS.gen_mem _, rfl⟩
    apply (hS.symmetric _).mp hgen
    have hst := hS.step j
    refine ⟨mA + w, H.add_mem hmAH hwH, ?_⟩; omega
  have hW_no2 : ¬ IntMem H ((W : ℤ) - g 2) := by
    intro hm; apply (hS.symmetric _).mp hm; exact ⟨h₁ + (K - 1) * δ, hhK_mem, by omega⟩
  obtain ⟨yW, hyW⟩ := mem_S_DN_of_excludes_odd hS hWH (hW_no_odd 0) (hW_no_odd 1) (hW_no_odd 2)
  have hyW1 : yW 1 = 0 := by
    by_contra hne; apply hW_no2
    refine ⟨yW 0 * g 0 + (yW 1 - 1) * g 2 + yW 2 * g 4,
      H.add_mem (H.add_mem (H.nsmul_mem (hS.gen_mem 0) _) (H.nsmul_mem (hS.gen_mem 2) _))
        (H.nsmul_mem (hS.gen_mem 4) _), ?_⟩
    have h1 : yW 0 * g 0 + yW 1 * g 2 + yW 2 * g 4 = W := by simpa [dot3, gDn] using hyW
    have h2 : yW 1 * g 2 = (yW 1 - 1) * g 2 + g 2 := by
      have : yW 1 = (yW 1 - 1) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    omega
  have hW_eq : yW 0 * g 0 + yW 2 * g 4 = W := by
    have h1 : yW 0 * g 0 + yW 1 * g 2 + yW 2 * g 4 = W := by simpa [dot3, gDn] using hyW
    rw [hyW1, zero_mul, add_zero] at h1; exact h1
  have hPhi : ![p' + yW 0, q', s' + yW 2] ∈ Z_DN g (F + δ) := by
    change (dot3 ![p' + yW 0, q', s' + yW 2] (gDn g) : ℤ) = F + δ
    simp only [dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have h1 : (p' * g 0 + q' * g 2 + s' * g 4 : ℤ) = mA := by exact_mod_cast hpqs'
    have h2 : (yW 0 * g 0 + yW 2 * g 4 : ℤ) = W := by exact_mod_cast hW_eq
    push_cast; linarith only [h1, h2, hmA_W]
  -- Step 2: `q' ≤ v'₀ ≤ γ₁`!
  have hq'_le_v0 : q' ≤ v'₀ := by
    by_contra hgt
    have hm2_le := dn_corner_above_v0_gives_m2' hS hh1 hrep1_0 hrep1_2 hb1 hPbot hu0_zero hPhi (by simp; omega)
    simp at hm2_le; omega
  have hq'_le_γ1 : q' ≤ γ₁ := by omega
  -- Step 3: Master Zero-Corner Knockout!
  have hhK1_dn : p' * g 0 + (q' + 1) * g 2 + s' * g 4 = h₁ + K * δ := by
    have : mA + g 2 = h₁ + K * δ := by omega
    have hexp : (q' + 1) * g 2 = q' * g 2 + g 2 := by ring
    linarith only [hpqs', this, hexp]
  have hax := (lemma_2_5_axis_uncond_proved hS (by omega) (Or.inl hcont)).2
    aK bK cK dK p' (q' + 1) s' hrepK_0 hrepK_2 hhK1_dn
  have hp'_le : p' ≤ aK := hax.1
  have hs'_le : s' ≤ cK := hax.2.1
  have hK0z : (aK : ℤ) * g 0 + (bK : ℤ) * g 1 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_0.2.2
  have hK2z : (cK : ℤ) * g 4 + (dK : ℤ) * g 5 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_2.2.2
  have hK1z : (p' : ℤ) * g 0 + ((q' + 1 : ℕ) : ℤ) * g 2 + (s' : ℤ) * g 4 = ((h₁ + K * δ : ℕ) : ℤ) := by
    exact_mod_cast hhK1_dn
  have hX1z : (γ₁ : ℤ) * g 2 + (η₁ : ℤ) * g 3 = (x₁ : ℤ) := by exact_mod_cast hrepX1.2.2
  have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
  have hs1z : (g 3 : ℤ) = g 2 + δ := by exact_mod_cast hs1
  have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
  unfold W05 at hx1
  by_cases hη1 : 1 ≤ η₁
  · -- `η₁ ≥ 1` and `K ≥ 4`: convert `K - 4` copies of `g 1 → g 0 + δ` -> `F ∈ H`!
    apply hS.symmetric.greatest_gap.1
    refine ⟨(aK - p' + (K - 4)) * g 0 + (bK - 1 - (K - 4)) * g 1 + (γ₁ - q') * g 2 +
        (η₁ - 1) * g 3 + (cK - s') * g 4 + (dK - 1) * g 5,
      linComb_mem hS _ _ _ _ _ _, ?_⟩
    have _c0 : ((aK - p' : ℕ) : ℤ) = (aK : ℤ) - p' := by omega
    have _c1 : ((K - 4 : ℕ) : ℤ) = (K : ℤ) - 4 := by omega
    have _c2 : ((bK - 1 - (K - 4) : ℕ) : ℤ) = (bK : ℤ) - 1 - ((K : ℤ) - 4) := by omega
    have _c3 : ((γ₁ - q' : ℕ) : ℤ) = (γ₁ : ℤ) - q' := by omega
    have _c4 : ((η₁ - 1 : ℕ) : ℤ) = (η₁ : ℤ) - 1 := by omega
    have _c5 : ((cK - s' : ℕ) : ℤ) = (cK : ℤ) - s' := by omega
    have _c6 : ((dK - 1 : ℕ) : ℤ) = (dK : ℤ) - 1 := by omega
    have _ck1 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
    push_cast at hK0z hK2z hK1z ⊢
    simp only [_c0, _c1, _c2, _c3, _c4, _c5, _c6]
    simp only [_ck1] at hK0z hK2z
    simp only [hs0z, hs1z, hs2z] at hK0z hK2z hX1z hx1 ⊢
    ring_nf at hK0z hK2z hK1z hX1z hx1 ⊢
    linarith only [hK0z, hK2z, hK1z, hX1z, hx1]
  · -- `η₁ = 0`: `X₂ = γ₁ g 2 - δ ∈ S₂₃` forces `γ₁ = cLo6 g 1 - 1`, and `q' < γ₁`!
    have hη0 : η₁ = 0 := by omega
    obtain ⟨x₂, γ₂, η₂, hx2, hrepX2⟩ := (B0145_reps hS hh2).2.2
    have hγ1_eq : γ₁ = cLo6 g 1 - 1 := by
      have hdiff : (x₁ : ℤ) - (x₂ : ℤ) = δ := by
        rw [hx1, hx2]; unfold W05; push_cast; ring
      have he1 : γ₁ * g 2 = x₁ := by
        have := hrepX1.2.2; rw [hη0, zero_mul, add_zero] at this; exact this
      have he2 : γ₂ * g 2 + η₂ * g 3 = x₂ := hrepX2.2.2
      -- `x₁ - x₂ = δ = g 3 - g 2`, hence `(γ₁ - γ₂ + 1) g 2 = (η₂ + 1) g 3`.
      have hmul : ((γ₁ : ℤ) - (γ₂ : ℤ) + 1) * g 2 = ((η₂ : ℤ) + 1) * g 3 := by
        have h1 : (γ₁ : ℤ) * g 2 = x₁ := by exact_mod_cast he1
        have h2 : (γ₂ : ℤ) * g 2 + (η₂ : ℤ) * g 3 = x₂ := by exact_mod_cast he2
        linarith only [h1, h2, hdiff, hs1z]
      obtain ⟨t, ht1, ht2⟩ := cLo_cHi_dvd_of_mul_eq hS 1 hmul
      have hγ1_lt : (γ₁ : ℤ) < cLo6 g 1 := by exact_mod_cast hrepX1.1
      have hη2_lt : (η₂ : ℤ) < cHi6 g 1 := by exact_mod_cast hrepX2.2.1
      have hchi_pos : (0 : ℤ) < cHi6 g 1 := by exact_mod_cast cHi_pos (k := 3) hS 1
      have ht_ge1 : 1 ≤ t := by
        by_contra h1; have hle : t ≤ 0 := by omega
        have : (η₂ : ℤ) + 1 ≤ 0 := by
          rw [ht2]; exact mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hchi_pos)
        omega
      have ht_le1 : t ≤ 1 := by
        by_contra h1; have hge : 2 ≤ t := by omega
        have : 2 * (cHi6 g 1 : ℤ) ≤ (η₂ : ℤ) + 1 := by
          rw [ht2]; exact mul_le_mul_of_nonneg_right hge (le_of_lt hchi_pos)
        omega
      have ht_one : t = 1 := by omega
      rw [ht_one, one_mul] at ht1; omega
    have hq'_lt_γ1 : q' < γ₁ := by
      by_contra hge
      have hq'_eq : q' = cLo6 g 1 - 1 := by omega
      have hcmul : cLo6 g 1 * g 2 = cHi6 g 1 * g 3 := cLo_mul_eq_cHi_mul (k := 3) g 1
      have hc1_pos : 0 < cHi6 g 1 := cHi_pos (k := 3) hS 1
      apply hK_no2
      refine ⟨p' * g 0 + (cHi6 g 1 - 1) * g 3 + s' * g 4,
        by simpa only [zero_mul, add_zero, zero_add] using
          linComb_mem hS p' 0 0 (cHi6 g 1 - 1) s' 0, ?_⟩
      have h1 : q' + 1 = cLo6 g 1 := by
        have : cHi6 g 1 < cLo6 g 1 := cHi_lt_cLo (k := 3) hS 1; omega
      have h2 : cHi6 g 1 * g 3 = (cHi6 g 1 - 1) * g 3 + g 3 := by
        have : cHi6 g 1 = (cHi6 g 1 - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      rw [h1, hcmul] at hhK1_dn
      omega
    apply hS.symmetric.greatest_gap.1
    refine ⟨(aK - p' + (K - 3)) * g 0 + (bK - 1 - (K - 3)) * g 1 + (γ₁ - q' - 1) * g 2 +
        (cK - s') * g 4 + (dK - 1) * g 5,
      by simpa only [zero_mul, add_zero, zero_add] using
        linComb_mem hS (aK - p' + (K - 3)) (bK - 1 - (K - 3)) (γ₁ - q' - 1) 0 (cK - s') (dK - 1), ?_⟩
    have _c0 : ((aK - p' : ℕ) : ℤ) = (aK : ℤ) - p' := by omega
    have _c1 : ((K - 3 : ℕ) : ℤ) = (K : ℤ) - 3 := by omega
    have _c2 : ((bK - 1 - (K - 3) : ℕ) : ℤ) = (bK : ℤ) - 1 - ((K : ℤ) - 3) := by omega
    have _c3 : ((γ₁ - q' - 1 : ℕ) : ℤ) = (γ₁ : ℤ) - q' - 1 := by omega
    have _c5 : ((cK - s' : ℕ) : ℤ) = (cK : ℤ) - s' := by omega
    have _c6 : ((dK - 1 : ℕ) : ℤ) = (dK : ℤ) - 1 := by omega
    have _ck1 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
    rw [hη0] at hX1z; simp only [Nat.cast_zero, zero_mul, add_zero] at hX1z
    push_cast at hK0z hK2z hK1z ⊢
    simp only [_c0, _c1, _c2, _c3, _c5, _c6]
    simp only [_ck1] at hK0z hK2z
    simp only [hs0z, hs1z, hs2z] at hK0z hK2z hX1z hx1 ⊢
    ring_nf at hK0z hK2z hK1z hX1z hx1 ⊢
    linarith only [hK0z, hK2z, hK1z, hX1z, hx1]

/-- `AB` case with `aK = 1` (mirror of `ba_upper_b1_eq_1`). -/
private theorem ab_upper_aK_eq_1 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (hwalk : IsMaximalWalk (B0145 g) δ h₁ K)
    (hloA : lowerStopType H g δ h₁ 0 2 = StopType.A)
    (hhiB : upperStopType H g δ h₁ K 0 2 = StopType.B)
    {aK bK cK dK : ℕ}
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK)
    (haK : aK = 1) : K ≤ 3 := by
  by_contra hK4
  have hK : 4 ≤ K := by omega
  have hcont := hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhKm1 : h₁ + (K - 2) * δ ∈ B0145 g := hcont.2 (K - 2) (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  obtain ⟨a₁, b₁, hrep1_0, ha1, hb1⟩ := (B0145_reps hS hh1).1
  obtain ⟨c₁, d₁, hrep1_2, hc1, hd1⟩ := (B0145_reps hS hh1).2.1
  obtain ⟨xK, γK, ηK, hxK, hrepXK⟩ := (B0145_reps hS hhK).2.2
  obtain ⟨hshift_a, hshift_b, hshift_c, hshift_d⟩ :=
    walk_linear_shift hS hcont hrep1_0 hrep1_2 (K - 1) (by omega) aK bK cK dK hrepK_0 hrepK_2
  obtain ⟨hno2_hK1, hnc_hK1, _⟩ := upper_stopB_spec hS hwalk hhiB hrepK_0 hrepK_2
  obtain ⟨_, _, u₀, v₀, w₀, _, hPtop, hv0_le, hu0_zero⟩ :=
    ab_step1_v0_le_etaK hS (by omega) hhK hrepK_0 hrepK_2 hxK hrepXK haK hno2_hK1 hnc_hK1
  -- Lower Type-A: `h₀ - g 3 ∈ H` lies in `S_UP`
  have habs : absentPair 0 2 = 1 := by decide
  have hA_mem : IntMem H ((h₁ : ℤ) - δ - g 3) := by
    unfold lowerStopType at hloA; rw [habs] at hloA
    by_cases hA : IsLowerStopA H g δ h₁ 1
    · exact hA
    · by_cases hC : IsLowerStopC H g δ h₁ 0 2 1 <;> simp [hA, hC] at hloA
  obtain ⟨mA, hmAH, hmAeq⟩ := hA_mem
  obtain ⟨hh1_mem, _, _, _, _, _, h1_no3, _⟩ := B0145_spec hS hh1
  have hs0 := g_step0 hS; have hs1 := g_step1 hS; have hs2 := g_step2 hS
  have hmA_no0 : ¬ IntMem H ((mA : ℤ) - g 0) := by
    intro ⟨w, hwH, hweq⟩; apply h1_no3; exact ⟨w + g 1, H.add_mem hwH (hS.gen_mem 1), by omega⟩
  have hmA_no2 : ¬ IntMem H ((mA : ℤ) - g 2) := by
    intro ⟨w, hwH, hweq⟩; apply h1_no3; exact ⟨w + g 3, H.add_mem hwH (hS.gen_mem 3), by omega⟩
  have hmA_no4 : ¬ IntMem H ((mA : ℤ) - g 4) := by
    intro ⟨w, hwH, hweq⟩; apply h1_no3; exact ⟨w + g 5, H.add_mem hwH (hS.gen_mem 5), by omega⟩
  have hSup_ex : ∃ q, ∃ p s, p * g 1 + q * g 3 + s * g 5 = mA := by
    obtain ⟨y, hy⟩ := mem_S_UP_of_excludes_even hS hmAH hmA_no0 hmA_no2 hmA_no4
    exact ⟨y 1, y 0, y 2, by simpa [dot3, gUp] using hy⟩
  classical
  set q := Nat.find hSup_ex
  obtain ⟨p, s, hpqs0⟩ := Nat.find_spec hSup_ex
  have hpqs : p * g 1 + q * g 3 + s * g 5 = mA := hpqs0
  have hq_lt : q < minMult3 (gUp g) 1 := by
    by_contra hge
    have hgUp_pos : ∀ i : Fin 3, 0 < gUp g i := fun i => by fin_cases i <;> exact hS.gen_pos _
    obtain ⟨hm3_pos, r, hr1, hrel⟩ := minMult3_spec (gUp g) hgUp_pos 1
    change minMult3 (gUp g) 1 * g 3 = r 0 * g 1 + r 1 * g 3 + r 2 * g 5 at hrel
    rw [hr1, zero_mul, add_zero] at hrel
    have hlt : q - minMult3 (gUp g) 1 < q := by omega
    apply Nat.find_min hSup_ex hlt
    refine ⟨p + r 0, s + r 2, ?_⟩
    have hq_split : q * g 3 = (q - minMult3 (gUp g) 1) * g 3 + minMult3 (gUp g) 1 * g 3 := by
      have : q = (q - minMult3 (gUp g) 1) + minMult3 (gUp g) 1 := by omega
      conv_lhs => rw [this, add_mul]
    linarith only [hpqs, hq_split, hrel]
  -- `W_0 := F - h₁ + g 3 ∈ ⟨g 1, g 5⟩`
  obtain ⟨W, hWH, hWeq⟩ := hS.symmetric.complement_of_gap h1_no3
  have hWeq' : (W : ℤ) = F - (h₁ : ℤ) + g 3 := by linarith only [hWeq]
  have hmA_W : (mA : ℤ) + W = F - δ := by omega
  have hW_no_ev (j : Fin 3) : ¬ IntMem H ((W : ℤ) - g ⟨2 * j.val, by omega⟩) := by
    intro ⟨w, hwH, hweq⟩
    have hgen : IntMem H (g ⟨2 * j.val + 1, by omega⟩) := ⟨_, hS.gen_mem _, rfl⟩
    apply (hS.symmetric _).mp hgen
    have hst := hS.step j
    refine ⟨mA + w, H.add_mem hmAH hwH, ?_⟩; omega
  have hW_no3 : ¬ IntMem H ((W : ℤ) - g 3) := by
    intro hm; apply (hS.symmetric _).mp hm; exact ⟨h₁, hh1_mem, by omega⟩
  obtain ⟨yW, hyW⟩ := mem_S_UP_of_excludes_even hS hWH (hW_no_ev 0) (hW_no_ev 1) (hW_no_ev 2)
  have hyW1 : yW 1 = 0 := by
    by_contra hne; apply hW_no3
    refine ⟨yW 0 * g 1 + (yW 1 - 1) * g 3 + yW 2 * g 5,
      H.add_mem (H.add_mem (H.nsmul_mem (hS.gen_mem 1) _) (H.nsmul_mem (hS.gen_mem 3) _))
        (H.nsmul_mem (hS.gen_mem 5) _), ?_⟩
    have h1 : yW 0 * g 1 + yW 1 * g 3 + yW 2 * g 5 = W := by simpa [dot3, gUp] using hyW
    have h2 : yW 1 * g 3 = (yW 1 - 1) * g 3 + g 3 := by
      have : yW 1 = (yW 1 - 1) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    omega
  have hW_eq : yW 0 * g 1 + yW 2 * g 5 = W := by
    have h1 : yW 0 * g 1 + yW 1 * g 3 + yW 2 * g 5 = W := by simpa [dot3, gUp] using hyW
    rw [hyW1, zero_mul, add_zero] at h1; exact h1
  have hPlo : ![p + yW 0, q, s + yW 2] ∈ Z_UP g (F - δ) := by
    change (dot3 ![p + yW 0, q, s + yW 2] (gUp g) : ℤ) = F - δ
    simp only [dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have h1 : (p * g 1 + q * g 3 + s * g 5 : ℤ) = mA := by exact_mod_cast hpqs
    have h2 : (yW 0 * g 1 + yW 2 * g 5 : ℤ) = W := by exact_mod_cast hW_eq
    push_cast; linarith only [h1, h2, hmA_W]
  -- Step 2: `q ≤ v₀ ≤ ηK`!
  have hq_le_v0 : q ≤ v₀ := by
    by_contra hgt
    have hm3_le := up_corner_above_v0_gives_m3 hS (by omega) hhK hrepK_0 hrepK_2 haK hPtop hu0_zero hPlo (by simp; omega)
    simp at hm3_le; omega
  have hq_le_ηK : q ≤ ηK := by omega
  -- Step 3: Master Zero-Corner Knockout (UP mirror)!
  have hh0_up : ((p * g 1 + (q + 1) * g 3 + s * g 5 : ℕ) : ℤ) = (h₁ : ℤ) - δ := by
    have h1 : (p * g 1 + q * g 3 + s * g 5 : ℤ) = mA := by exact_mod_cast hpqs
    push_cast; linarith only [h1, hmAeq]
  have hax := (lemma_2_5_axis_uncond_proved hS (by omega) (Or.inl hcont)).1
    a₁ b₁ c₁ d₁ p (q + 1) s hrep1_0 hrep1_2 hh0_up
  have hp_le : p ≤ b₁ := hax.1
  have hs_le : s ≤ d₁ := hax.2.1
  have h10z : (a₁ : ℤ) * g 0 + (b₁ : ℤ) * g 1 = (h₁ : ℤ) := by exact_mod_cast hrep1_0.2.2
  have h12z : (c₁ : ℤ) * g 4 + (d₁ : ℤ) * g 5 = (h₁ : ℤ) := by exact_mod_cast hrep1_2.2.2
  have hXKz : (γK : ℤ) * g 2 + (ηK : ℤ) * g 3 = (xK : ℤ) := by exact_mod_cast hrepXK.2.2
  have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
  have hs1z : (g 3 : ℤ) = g 2 + δ := by exact_mod_cast hs1
  have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
  unfold W05 at hxK
  by_cases hγ1 : 1 ≤ γK
  · -- `γK ≥ 1` and `K ≥ 4`: convert `K - 4` copies of `g 0 + δ → g 1` -> `F ∈ H`!
    apply hS.symmetric.greatest_gap.1
    refine ⟨(a₁ - 1 - (K - 4)) * g 0 + (b₁ - p + (K - 4)) * g 1 + (γK - 1) * g 2 +
        (ηK - q) * g 3 + (c₁ - 1) * g 4 + (d₁ - s) * g 5,
      linComb_mem hS _ _ _ _ _ _, ?_⟩
    have _c0 : ((K - 4 : ℕ) : ℤ) = (K : ℤ) - 4 := by omega
    have _c1 : ((a₁ - 1 - (K - 4) : ℕ) : ℤ) = (a₁ : ℤ) - 1 - ((K : ℤ) - 4) := by omega
    have _c2 : ((b₁ - p : ℕ) : ℤ) = (b₁ : ℤ) - p := by omega
    have _c3 : ((γK - 1 : ℕ) : ℤ) = (γK : ℤ) - 1 := by omega
    have _c4 : ((ηK - q : ℕ) : ℤ) = (ηK : ℤ) - q := by omega
    have _c5 : ((c₁ - 1 : ℕ) : ℤ) = (c₁ : ℤ) - 1 := by omega
    have _c6 : ((d₁ - s : ℕ) : ℤ) = (d₁ : ℤ) - s := by omega
    have _ck1 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
    push_cast at hh0_up hxK ⊢
    simp only [_c0, _c1, _c2, _c3, _c4, _c5, _c6]
    simp only [_ck1] at hxK
    simp only [hs0z, hs1z, hs2z] at h10z h12z hh0_up hXKz hxK ⊢
    ring_nf at h10z h12z hh0_up hXKz hxK ⊢
    linarith only [h10z, h12z, hh0_up, hXKz, hxK]
  · -- `γK = 0`: `X_{K-1} = ηK g 3 + δ ∈ S₂₃` forces `ηK = cHi6 g 1 - 1`, and `q < ηK`!
    have hγ0 : γK = 0 := by omega
    obtain ⟨xKm1, γKm1, ηKm1, hxKm1, hrepXKm1⟩ := (B0145_reps hS hhKm1).2.2
    have hηK_eq : ηK = cHi6 g 1 - 1 := by
      have hdiff : (xKm1 : ℤ) - (xK : ℤ) = δ := by
        rw [hxKm1, hxK]; unfold W05
        have hKs : (K - 2) * δ + δ = (K - 1) * δ := by
          have : K - 1 = (K - 2) + 1 := by omega
          conv_rhs => rw [this, add_mul, one_mul]
        have : ((K - 1 : ℕ) : ℤ) * δ = ((K - 2 : ℕ) : ℤ) * δ + δ := by exact_mod_cast hKs.symm
        push_cast; linarith only [this]
      have heK : ηK * g 3 = xK := by
        have := hrepXK.2.2; rw [hγ0, zero_mul, zero_add] at this; exact this
      have heKm1 : γKm1 * g 2 + ηKm1 * g 3 = xKm1 := hrepXKm1.2.2
      have hmul : ((γKm1 : ℤ) + 1) * g 2 = ((ηK : ℤ) + 1 - (ηKm1 : ℤ)) * g 3 := by
        have h1 : (ηK : ℤ) * g 3 = xK := by exact_mod_cast heK
        have h2 : (γKm1 : ℤ) * g 2 + (ηKm1 : ℤ) * g 3 = xKm1 := by exact_mod_cast heKm1
        linarith only [h1, h2, hdiff, hs1z]
      obtain ⟨t, ht1, ht2⟩ := cLo_cHi_dvd_of_mul_eq hS 1 hmul
      have hγKm1_lt : (γKm1 : ℤ) < cLo6 g 1 := by exact_mod_cast hrepXKm1.1
      have hηK_lt : (ηK : ℤ) < cHi6 g 1 := by exact_mod_cast hrepXK.2.1
      have hchi_pos : (0 : ℤ) < cHi6 g 1 := by exact_mod_cast cHi_pos (k := 3) hS 1
      have hclo_pos : (0 : ℤ) < cLo6 g 1 := by
        have : cHi6 g 1 < cLo6 g 1 := cHi_lt_cLo (k := 3) hS 1; omega
      have ht_pos : 1 ≤ t := by
        have : (0 : ℤ) < t * cLo6 g 1 := by omega
        nlinarith only [this, hclo_pos]
      have ht_le1 : t ≤ 1 := by
        by_contra h2; have hge : 2 ≤ t := by omega
        nlinarith only [hge, ht1, hγKm1_lt, hclo_pos]
      have ht1_eq : t = 1 := by omega
      rw [ht1_eq, one_mul] at ht2; omega
    have hq_lt_ηK : q < ηK := by
      by_contra hge
      have hq_eq : q = cHi6 g 1 - 1 := by omega
      have hcmul : cLo6 g 1 * g 2 = cHi6 g 1 * g 3 := cLo_mul_eq_cHi_mul (k := 3) g 1
      have hc1_pos : 0 < cHi6 g 1 := cHi_pos (k := 3) hS 1
      have hc1_lt : cHi6 g 1 < cLo6 g 1 := cHi_lt_cLo (k := 3) hS 1
      apply h1_no3
      refine ⟨p * g 1 + (cLo6 g 1 - 1) * g 2 + s * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using
          linComb_mem hS 0 p (cLo6 g 1 - 1) 0 0 s, ?_⟩
      have h1 : q + 1 = cHi6 g 1 := by omega
      have h2 : cLo6 g 1 * g 2 = (cLo6 g 1 - 1) * g 2 + g 2 := by
        have : cLo6 g 1 = (cLo6 g 1 - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have h3 : (p * g 1 + cLo6 g 1 * g 2 + s * g 5 : ℤ) = (h₁ : ℤ) - δ := by
        rw [h1, ← hcmul] at hh0_up; exact_mod_cast hh0_up
      push_cast; linarith only [h3, show (cLo6 g 1 : ℤ) * g 2 = ((cLo6 g 1 - 1 : ℕ) : ℤ) * g 2 + g 2 by exact_mod_cast h2, hs1z]
    apply hS.symmetric.greatest_gap.1
    refine ⟨(a₁ - 1 - (K - 3)) * g 0 + (b₁ - p + (K - 3)) * g 1 +
        (ηK - q - 1) * g 3 + (c₁ - 1) * g 4 + (d₁ - s) * g 5,
      by simpa only [zero_mul, add_zero, zero_add] using
        linComb_mem hS (a₁ - 1 - (K - 3)) (b₁ - p + (K - 3)) 0 (ηK - q - 1) (c₁ - 1) (d₁ - s), ?_⟩
    have _c0 : ((K - 3 : ℕ) : ℤ) = (K : ℤ) - 3 := by omega
    have _c1 : ((a₁ - 1 - (K - 3) : ℕ) : ℤ) = (a₁ : ℤ) - 1 - ((K : ℤ) - 3) := by omega
    have _c2 : ((b₁ - p : ℕ) : ℤ) = (b₁ : ℤ) - p := by omega
    have _c4 : ((ηK - q - 1 : ℕ) : ℤ) = (ηK : ℤ) - q - 1 := by omega
    have _c5 : ((c₁ - 1 : ℕ) : ℤ) = (c₁ : ℤ) - 1 := by omega
    have _c6 : ((d₁ - s : ℕ) : ℤ) = (d₁ : ℤ) - s := by omega
    have _ck1 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
    rw [hγ0] at hXKz; simp only [Nat.cast_zero, zero_mul, zero_add] at hXKz
    push_cast at hh0_up hxK ⊢
    simp only [_c0, _c1, _c2, _c4, _c5, _c6]
    simp only [_ck1] at hxK
    simp only [hs0z, hs1z, hs2z] at h10z h12z hh0_up hXKz hxK ⊢
    ring_nf at h10z h12z hh0_up hXKz hxK ⊢
    linarith only [h10z, h12z, hh0_up, hXKz, hxK]

/-- Proposition 6.4 (`prop:ba_sharp`, universal upper bound): every `BA` or `AB`
maximal two-pair walk in `B0145 g` satisfies `K ≤ 3`. -/
theorem proposition_6_4_ba_sharp_upper {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (hwalk : IsMaximalWalk (B0145 g) δ h₁ K)
    (hBA : (lowerStopType H g δ h₁ 0 2 = StopType.B ∧ upperStopType H g δ h₁ K 0 2 = StopType.A) ∨
           (lowerStopType H g δ h₁ 0 2 = StopType.A ∧ upperStopType H g δ h₁ K 0 2 = StopType.B)) :
    K ≤ 3 := by
  have hK1 := hwalk.1.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hwalk.1.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hwalk.1.2 (K - 1) (by omega)
  obtain ⟨a₁, b₁, hrep1_0, _, _⟩ := (B0145_reps hS hh1).1
  obtain ⟨c₁, d₁, hrep1_2, _, _⟩ := (B0145_reps hS hh1).2.1
  obtain ⟨aK, bK, hrepK_0, _, _⟩ := (B0145_reps hS hhK).1
  obtain ⟨cK, dK, hrepK_2, _, _⟩ := (B0145_reps hS hhK).2.1
  rcases hBA with ⟨hloB, hhiA⟩ | ⟨hloA, hhiB⟩
  · obtain ⟨_, _, hb1_or_d1⟩ := lower_stopB_spec hS hwalk hloB hrep1_0 hrep1_2
    rcases hb1_or_d1 with hb1 | hd1
    · exact ba_upper_b1_eq_1 hS hwalk hloB hhiA hrep1_0 hrep1_2 hb1
    · -- Swap `{0, 1} ↔ {4, 5}` so `b'₁ = d₁ = 1`!
      let g' := g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false
      have hS' := sixConstantStep_swap02 hS
      have hwalk' := maximalWalk_swap02 hS hwalk
      have hloB' : lowerStopType H g' δ h₁ 0 2 = StopType.B := by rw [lowerStopType_swap02]; exact hloB
      have hhiA' : upperStopType H g' δ h₁ K 0 2 = StopType.A := by rw [upperStopType_swap02]; exact hhiA
      have hrep0' : IsUnwrappedRep6 g' 0 h₁ c₁ d₁ :=
        ⟨by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_2.1,
         by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_2.2.1,
         by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_2.2.2⟩
      have hrep2' : IsUnwrappedRep6 g' 2 h₁ a₁ b₁ :=
        ⟨by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_0.1,
         by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_0.2.1,
         by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_0.2.2⟩
      exact ba_upper_b1_eq_1 hS' hwalk' hloB' hhiA' hrep0' hrep2' hd1
  · obtain ⟨_, _, haK_or_cK⟩ := upper_stopB_spec hS hwalk hhiB hrepK_0 hrepK_2
    rcases haK_or_cK with haK | hcK
    · exact ab_upper_aK_eq_1 hS hwalk hloA hhiB hrepK_0 hrepK_2 haK
    · let g' := g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false
      have hS' := sixConstantStep_swap02 hS
      have hwalk' := maximalWalk_swap02 hS hwalk
      have hloA' : lowerStopType H g' δ h₁ 0 2 = StopType.A := by rw [lowerStopType_swap02]; exact hloA
      have hhiB' : upperStopType H g' δ h₁ K 0 2 = StopType.B := by rw [upperStopType_swap02]; exact hhiB
      have hrep0' : IsUnwrappedRep6 g' 0 (h₁ + (K - 1) * δ) cK dK :=
        ⟨by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepK_2.1,
         by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepK_2.2.1,
         by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepK_2.2.2⟩
      have hrep2' : IsUnwrappedRep6 g' 2 (h₁ + (K - 1) * δ) aK bK :=
        ⟨by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepK_0.1,
         by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepK_0.2.1,
         by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepK_0.2.2⟩
      exact ab_upper_aK_eq_1 hS' hwalk' hloA' hhiB' hrep0' hrep2' hcK

/-! ### Proposition 6.5: Sharp Bound for Doubly Boundary-Stopped Walks (`BB` -> `K ≤ 2`) -/

private theorem W05_swap02 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (h : ℕ) :
    W05 (g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false) F h = W05 g F h := by
  have hs0 : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast g_step0 hS
  have hs2 : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast g_step2 hS
  unfold W05; simp [symPerm, Equiv.swap_apply_def]; linarith only [hs0, hs2]

private theorem hasXJumpAt_swap02 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K r₀ : ℕ}
    (hS : SixConstantStep H g F δ) :
    HasXJumpAt (g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false) F δ h₁ K r₀ ↔
    HasXJumpAt g F δ h₁ K r₀ := by
  have hW : ∀ h, W05 (g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false) F h = W05 g F h := W05_swap02 hS
  have h2 : (g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false) 2 = g 2 := rfl
  have h3 : (g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false) 3 = g 3 := rfl
  have hcl : cLo6 (g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false) 1 = cLo6 g 1 := rfl
  have hch : cHi6 (g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false) 1 = cHi6 g 1 := rfl
  unfold HasXJumpAt
  rw [hW, hW, h2, h3, hcl, hch]

private theorem gUp_swap02 (g : Fin 6 → ℕ) :
    gUp (g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false) = ![g 5, g 3, g 1] := by
  funext i; fin_cases i <;> rfl

private theorem gDn_swap02 (g : Fin 6 → ℕ) :
    gDn (g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false) = ![g 4, g 2, g 0] := by
  funext i; fin_cases i <;> rfl

/-- Swapping the two outer generators does not change the minimal multiple of the middle one. -/
private theorem minMult3_rev_middle (va vb vc : ℕ) :
    minMult3 ![vc, vb, va] 1 = minMult3 ![va, vb, vc] 1 := by
  have key : ∀ pa pb pc m : ℕ, (∃ r : Fin 3 → ℕ, r 1 = 0 ∧ m * ![pa, pb, pc] 1 = dot3 r ![pa, pb, pc]) →
      ∃ r : Fin 3 → ℕ, r 1 = 0 ∧ m * ![pc, pb, pa] 1 = dot3 r ![pc, pb, pa] := by
    rintro pa pb pc m ⟨r, hr1, hrel⟩
    refine ⟨![r 2, 0, r 0], by simp, ?_⟩
    simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hrel ⊢
    rw [hr1] at hrel
    simp only [zero_mul, add_zero] at hrel ⊢
    omega
  unfold minMult3
  congr 1; ext m
  exact ⟨fun h => ⟨h.1, key vc vb va m h.2⟩, fun h => ⟨h.1, key va vb vc m h.2⟩⟩

private theorem minMult3_gUp_1_swap02 (g : Fin 6 → ℕ) :
    minMult3 (gUp (g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false)) 1 = minMult3 (gUp g) 1 := by
  rw [gUp_swap02]; exact minMult3_rev_middle (g 1) (g 3) (g 5)

private theorem minMult3_gDn_1_swap02 (g : Fin 6 → ℕ) :
    minMult3 (gDn (g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false)) 1 = minMult3 (gDn g) 1 := by
  rw [gDn_swap02]; exact minMult3_rev_middle (g 0) (g 2) (g 4)

private theorem herzog_rel_sum_ge2_up {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {r : Fin 3 → ℕ} (hr : IsHerzogRel3 (gUp g) 1 r) :
    2 ≤ r 0 + r 2 := by
  have hgUp_pos : ∀ i : Fin 3, 0 < gUp g i := fun i => by fin_cases i <;> exact hS.gen_pos _
  have hm3_pos : 1 ≤ minMult3 (gUp g) 1 := (minMult3_spec (gUp g) hgUp_pos 1).1
  have hrel := hr.2
  change minMult3 (gUp g) 1 * g 3 = r 0 * g 1 + r 1 * g 3 + r 2 * g 5 at hrel
  rw [hr.1, zero_mul, add_zero] at hrel
  by_contra hlt
  have hne0 : 1 ≤ r 0 + r 2 := by
    have := Nat.mul_pos hm3_pos (hS.gen_pos 3)
    by_contra hz; have h0 : r 0 = 0 := by omega
    have h2 : r 2 = 0 := by omega
    rw [h0, h2] at hrel; omega
  have hsum1 : r 0 + r 2 = 1 := by omega
  have hm3_ge2 : 2 ≤ minMult3 (gUp g) 1 := by
    by_contra hm1
    have h1 : minMult3 (gUp g) 1 = 1 := by omega
    rw [h1, one_mul] at hrel
    rcases (show (r 0 = 1 ∧ r 2 = 0) ∨ (r 0 = 0 ∧ r 2 = 1) by omega) with ⟨h0, h2⟩ | ⟨h0, h2⟩
    · rw [h0, h2] at hrel; simp at hrel; exact absurd (hS.injective hrel) (by decide)
    · rw [h0, h2] at hrel; simp at hrel; exact absurd (hS.injective hrel) (by decide)
  rcases (show (r 0 = 1 ∧ r 2 = 0) ∨ (r 0 = 0 ∧ r 2 = 1) by omega) with ⟨h0, h2⟩ | ⟨h0, h2⟩
  · rw [h0, h2] at hrel; simp at hrel
    have hat := hS.gen_atom 1
    rcases hat.2.2 (g 3) (hS.gen_mem 3) ((minMult3 (gUp g) 1 - 1) * g 3)
      (H.nsmul_mem (hS.gen_mem 3) _) (by
        have : minMult3 (gUp g) 1 * g 3 = g 3 + (minMult3 (gUp g) 1 - 1) * g 3 := by
          have : minMult3 (gUp g) 1 = 1 + (minMult3 (gUp g) 1 - 1) := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega) with hL | hR
    · have := hS.gen_pos 3; omega
    · have := Nat.mul_pos (show 0 < minMult3 (gUp g) 1 - 1 by omega) (hS.gen_pos 3); omega
  · rw [h0, h2] at hrel; simp at hrel
    have hat := hS.gen_atom 5
    rcases hat.2.2 (g 3) (hS.gen_mem 3) ((minMult3 (gUp g) 1 - 1) * g 3)
      (H.nsmul_mem (hS.gen_mem 3) _) (by
        have : minMult3 (gUp g) 1 * g 3 = g 3 + (minMult3 (gUp g) 1 - 1) * g 3 := by
          have : minMult3 (gUp g) 1 = 1 + (minMult3 (gUp g) 1 - 1) := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega) with hL | hR
    · have := hS.gen_pos 3; omega
    · have := Nat.mul_pos (show 0 < minMult3 (gUp g) 1 - 1 by omega) (hS.gen_pos 3); omega

private theorem herzog_rel_sum_ge2_dn {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {r' : Fin 3 → ℕ} (hr : IsHerzogRel3 (gDn g) 1 r') :
    2 ≤ r' 0 + r' 2 := by
  have hgDn_pos : ∀ i : Fin 3, 0 < gDn g i := fun i => by fin_cases i <;> exact hS.gen_pos _
  have hm2_pos : 1 ≤ minMult3 (gDn g) 1 := (minMult3_spec (gDn g) hgDn_pos 1).1
  have hrel := hr.2
  change minMult3 (gDn g) 1 * g 2 = r' 0 * g 0 + r' 1 * g 2 + r' 2 * g 4 at hrel
  rw [hr.1, zero_mul, add_zero] at hrel
  by_contra hlt
  have hne0 : 1 ≤ r' 0 + r' 2 := by
    have := Nat.mul_pos hm2_pos (hS.gen_pos 2)
    by_contra hz; have h0 : r' 0 = 0 := by omega
    have h2 : r' 2 = 0 := by omega
    rw [h0, h2] at hrel; omega
  have hsum1 : r' 0 + r' 2 = 1 := by omega
  have hm2_ge2 : 2 ≤ minMult3 (gDn g) 1 := by
    by_contra hm1
    have h1 : minMult3 (gDn g) 1 = 1 := by omega
    rw [h1, one_mul] at hrel
    rcases (show (r' 0 = 1 ∧ r' 2 = 0) ∨ (r' 0 = 0 ∧ r' 2 = 1) by omega) with ⟨h0, h2⟩ | ⟨h0, h2⟩
    · rw [h0, h2] at hrel; simp at hrel; exact absurd (hS.injective hrel) (by decide)
    · rw [h0, h2] at hrel; simp at hrel; exact absurd (hS.injective hrel) (by decide)
  rcases (show (r' 0 = 1 ∧ r' 2 = 0) ∨ (r' 0 = 0 ∧ r' 2 = 1) by omega) with ⟨h0, h2⟩ | ⟨h0, h2⟩
  · rw [h0, h2] at hrel; simp at hrel
    have hat := hS.gen_atom 0
    rcases hat.2.2 (g 2) (hS.gen_mem 2) ((minMult3 (gDn g) 1 - 1) * g 2)
      (H.nsmul_mem (hS.gen_mem 2) _) (by
        have : minMult3 (gDn g) 1 * g 2 = g 2 + (minMult3 (gDn g) 1 - 1) * g 2 := by
          have : minMult3 (gDn g) 1 = 1 + (minMult3 (gDn g) 1 - 1) := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega) with hL | hR
    · have := hS.gen_pos 2; omega
    · have := Nat.mul_pos (show 0 < minMult3 (gDn g) 1 - 1 by omega) (hS.gen_pos 2); omega
  · rw [h0, h2] at hrel; simp at hrel
    have hat := hS.gen_atom 4
    rcases hat.2.2 (g 2) (hS.gen_mem 2) ((minMult3 (gDn g) 1 - 1) * g 2)
      (H.nsmul_mem (hS.gen_mem 2) _) (by
        have : minMult3 (gDn g) 1 * g 2 = g 2 + (minMult3 (gDn g) 1 - 1) * g 2 := by
          have : minMult3 (gDn g) 1 = 1 + (minMult3 (gDn g) 1 - 1) := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega) with hL | hR
    · have := hS.gen_pos 2; omega
    · have := Nat.mul_pos (show 0 < minMult3 (gDn g) 1 - 1 by omega) (hS.gen_pos 2); omega

/-- `BB` Case 1 (with `X`-jump): helper ruling out `K₁ ≥ 3` when `b₁ = 1`. -/
private theorem bb_jump_K1_le2 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K r₀ : ℕ}
    (hS : SixConstantStep H g F δ) (hK : 3 ≤ K)
    (hwalk : IsMaximalWalk (B0145 g) δ h₁ K)
    (hloB : lowerStopType H g δ h₁ 0 2 = StopType.B)
    (hj : HasXJumpAt g F δ h₁ K r₀)
    {a₁ b₁ c₁ d₁ : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hb1 : b₁ = 1) : r₀ ≤ 2 := by
  have hr0_pos : 1 ≤ r₀ := hj.1
  have hr0K : r₀ < K := hj.2.1
  by_contra hgt
  have hcont := hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  have hhr : h₁ + (r₀ - 1) * δ ∈ B0145 g := hcont.2 (r₀ - 1) (by omega)
  obtain ⟨aK, bK, hrepK_0, _, _⟩ := (B0145_reps hS hhK).1
  obtain ⟨cK, dK, hrepK_2, _, _⟩ := (B0145_reps hS hhK).2.1
  obtain ⟨x₁, γ₁, η₁, hx1, hrepX1⟩ := (B0145_reps hS hh1).2.2
  obtain ⟨xK, γK, ηK, hxK, hrepXK⟩ := (B0145_reps hS hhK).2.2
  obtain ⟨xr, γr, ηr, hxr, hrepXr⟩ := (B0145_reps hS hhr).2.2
  obtain ⟨hno3_h0, hnc_h0, _⟩ := lower_stopB_spec hS hwalk hloB hrep1_0 hrep1_2
  obtain ⟨_, _, u'₀, v'₀, w'₀, _, hPbot, hv0_le, hu0_zero⟩ :=
    ba_step1_v0_le_gamma1 hS hh1 hrep1_0 hrep1_2 hx1 hrepX1 hb1 hno3_h0 hnc_h0
  have huniq_j := ((corollary_2_3_nowrap_x_proved hS).2.2.1 h₁ K hcont).1
  have hnoj : ∀ r', 0 < r' → r' ≤ r₀ - 1 → ¬ HasXJumpAt g F δ h₁ K r' := fun r' _ hle hj' => by
    have := huniq_j r' r₀ hj' hj; omega
  obtain ⟨hγ_lin, _⟩ := X_segment_linear hS hcont (r₁ := 0) (r₂ := r₀ - 1) (by omega) (by omega) hnoj
    (by simpa using hx1) hrepX1 hxr hrepXr
  have h61 := lemma_6_1_6axis_proved hS (by omega) hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK
  have hD := (h61.2.2.1.2 0 (r₀ - 1) (by omega) (by omega) hnoj x₁ γ₁ η₁ xr γr ηr
    (by simpa using hx1) hrepX1 hxr hrepXr).2
  obtain ⟨Q, hQZ, hQle⟩ := hD
  have hv_gt : v'₀ < Q 1 := by have := hQle 1; simp at this; omega
  have hm2_le := dn_corner_above_v0_gives_m2' hS hh1 hrep1_0 hrep1_2 hb1 hPbot hu0_zero hQZ hv_gt
  have hM2'_in := ((proposition_2_4_z3dual_proved hS).2.2.2 h₁ K hcont ⟨r₀, hj⟩).2
  have hI : ![0, minMult3 (gDn g) 1, 0] ∈ I_DN H g δ := by
    simpa [I_DN, W_DN, dot3, gDn] using hM2'_in
  have hnotD := ((proposition_2_4_z3dual_proved hS).1.2 _).mp hI
  apply hnotD
  refine ⟨Q, hQZ, fun i => ?_⟩
  fin_cases i <;> simp <;> omega

/-- `BB` Case 1 (with `X`-jump): helper ruling out `K₂ ≥ 3` when `aK = 1`. -/
private theorem bb_jump_K2_le2 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K r₀ : ℕ}
    (hS : SixConstantStep H g F δ) (hK : 3 ≤ K)
    (hwalk : IsMaximalWalk (B0145 g) δ h₁ K)
    (hhiB : upperStopType H g δ h₁ K 0 2 = StopType.B)
    (hj : HasXJumpAt g F δ h₁ K r₀)
    {aK bK cK dK : ℕ}
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK)
    (haK : aK = 1) : K - r₀ ≤ 2 := by
  have hr0_pos : 1 ≤ r₀ := hj.1
  have hr0K : r₀ < K := hj.2.1
  by_contra hgt
  have hcont := hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  have hhr : h₁ + r₀ * δ ∈ B0145 g := hcont.2 r₀ (by omega)
  obtain ⟨a₁, b₁, hrep1_0, _, _⟩ := (B0145_reps hS hh1).1
  obtain ⟨c₁, d₁, hrep1_2, _, _⟩ := (B0145_reps hS hh1).2.1
  obtain ⟨x₁, γ₁, η₁, hx1, hrepX1⟩ := (B0145_reps hS hh1).2.2
  obtain ⟨xK, γK, ηK, hxK, hrepXK⟩ := (B0145_reps hS hhK).2.2
  obtain ⟨xr, γr, ηr, hxr, hrepXr⟩ := (B0145_reps hS hhr).2.2
  obtain ⟨hno2_hK1, hnc_hK1, _⟩ := upper_stopB_spec hS hwalk hhiB hrepK_0 hrepK_2
  obtain ⟨_, _, u₀, v₀, w₀, _, hPtop, hv0_le, hu0_zero⟩ :=
    ab_step1_v0_le_etaK hS (by omega) hhK hrepK_0 hrepK_2 hxK hrepXK haK hno2_hK1 hnc_hK1
  have huniq_j := ((corollary_2_3_nowrap_x_proved hS).2.2.1 h₁ K hcont).1
  have hnoj : ∀ r', r₀ < r' → r' ≤ K - 1 → ¬ HasXJumpAt g F δ h₁ K r' := fun r' hlt _ hj' => by
    have := huniq_j r' r₀ hj' hj; omega
  obtain ⟨_, hη_lin⟩ := X_segment_linear hS hcont (r₁ := r₀) (r₂ := K - 1) (by omega) (by omega) hnoj
    hxr hrepXr hxK hrepXK
  have h61 := lemma_6_1_6axis_proved hS (by omega) hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK
  have hD := (h61.2.2.1.2 r₀ (K - 1) (by omega) (by omega) hnoj xr γr ηr xK γK ηK
    hxr hrepXr hxK hrepXK).1
  obtain ⟨P, hPZ, hPle⟩ := hD
  have hv_gt : v₀ < P 1 := by have := hPle 1; simp at this; omega
  have hm3_le := up_corner_above_v0_gives_m3 hS (by omega) hhK hrepK_0 hrepK_2 haK hPtop hu0_zero hPZ hv_gt
  have hM3_in := ((proposition_2_4_z3dual_proved hS).2.2.2 h₁ K hcont ⟨r₀, hj⟩).1
  have hI : ![0, minMult3 (gUp g) 1, 0] ∈ I_UP H g δ := by
    refine ⟨minMult3 (gUp g) 1 * g 3 + δ, hM3_in, ?_⟩
    simp [W_UP, dot3, gUp]
  have hnotD := ((proposition_2_4_z3dual_proved hS).1.1 _).mp hI
  apply hnotD
  refine ⟨P, hPZ, fun i => ?_⟩
  fin_cases i <;> simp <;> omega

/-- `BB` Case 1 (`K₂ = 2`, `aK = 1`): kills `r₀ = K - 2`. -/
private theorem bb_jump_K2_eq2_contra {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K r₀ : ℕ}
    (hS : SixConstantStep H g F δ) (hK : 3 ≤ K)
    (hwalk : IsMaximalWalk (B0145 g) δ h₁ K)
    (hhiB : upperStopType H g δ h₁ K 0 2 = StopType.B)
    (hj : HasXJumpAt g F δ h₁ K r₀) (hK2 : K - r₀ = 2)
    {aK bK cK dK : ℕ}
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK)
    (haK : aK = 1) : False := by
  have hr0_pos : 1 ≤ r₀ := hj.1
  have hr0K : r₀ < K := hj.2.1
  have hcont := hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  have hhr : h₁ + r₀ * δ ∈ B0145 g := hcont.2 r₀ (by omega)
  have hhrm1 : h₁ + (r₀ - 1) * δ ∈ B0145 g := hcont.2 (r₀ - 1) (by omega)
  obtain ⟨a₁, b₁, hrep1_0, _, _⟩ := (B0145_reps hS hh1).1
  obtain ⟨c₁, d₁, hrep1_2, _, _⟩ := (B0145_reps hS hh1).2.1
  obtain ⟨x₁, γ₁, η₁, hx1, hrepX1⟩ := (B0145_reps hS hh1).2.2
  obtain ⟨xK, γK, ηK, hxK, hrepXK⟩ := (B0145_reps hS hhK).2.2
  obtain ⟨xr, γr, ηr, hxr, hrepXr⟩ := (B0145_reps hS hhr).2.2
  obtain ⟨xrm1, γrm1, ηrm1, hxrm1, hrepXrm1⟩ := (B0145_reps hS hhrm1).2.2
  have h61 := lemma_6_1_6axis_proved hS (by omega) hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK
  have hcHi1 : 4 ≤ cHi6 g 1 := by have := h61.1.2.1; omega
  have hcLo1 : 5 ≤ cLo6 g 1 := by have : cHi6 g 1 < cLo6 g 1 := cHi_lt_cLo (k := 3) hS 1; omega
  have huniq_j := ((corollary_2_3_nowrap_x_proved hS).2.2.1 h₁ K hcont).1
  have hnoj : ∀ r', r₀ < r' → r' ≤ K - 1 → ¬ HasXJumpAt g F δ h₁ K r' := fun r' hlt _ hj' => by
    have := huniq_j r' r₀ hj' hj; omega
  -- Identify `xr = (cHi6 g 1 - 1) g 3`, so `γr = 0, ηr = cHi6 g 1 - 1`
  have hxr_val : xr = (cHi6 g 1 - 1) * g 3 := by
    have : (xr : ℤ) = ((cHi6 g 1 - 1) * g 3 : ℕ) := hxr.trans hj.2.2.2
    exact_mod_cast this
  have hrep_r_std : IsUnwrappedRep6 g 1 xr 0 (cHi6 g 1 - 1) :=
    ⟨show 0 < cLo6 g 1 by omega, show cHi6 g 1 - 1 < cHi6 g 1 by omega, by simp [hxr_val]⟩
  have hur := unwrapped_unique (k := 3) hS 1 hrepXr hrep_r_std
  obtain ⟨hγ_lin, hη_lin⟩ := X_segment_linear hS hcont (r₁ := r₀) (r₂ := K - 1) (by omega) (by omega) hnoj
    hxr hrepXr hxK hrepXK
  have hγK1 : γK = 1 := by omega
  have hηK_eq : ηK = ηr - 1 := by omega
  obtain ⟨hno2_hK1, hnc_hK1, _⟩ := upper_stopB_spec hS hwalk hhiB hrepK_0 hrepK_2
  obtain ⟨_, _, u₀, v₀, w₀, hY_z, hPtop, hv0_le, hu0_zero⟩ :=
    ab_step1_v0_le_etaK hS (by omega) hhK hrepK_0 hrepK_2 hxK hrepXK haK hno2_hK1 hnc_hK1
  -- Force `v₀ = ηK` (else `v₀ < ηr - 1` contradicts `m₃ g 3 + δ ∈ H`)
  have hv0_eq : v₀ = ηK := by
    by_contra hne
    have hD := (h61.2.2.1.2 r₀ (K - 1) (by omega) (by omega) hnoj xr γr ηr xK γK ηK
      hxr hrepXr hxK hrepXK).1
    obtain ⟨P, hPZ, hPle⟩ := hD
    have hv_gt : v₀ < P 1 := by have := hPle 1; simp at this; omega
    have hm3_le := up_corner_above_v0_gives_m3 hS (by omega) hhK hrepK_0 hrepK_2 haK hPtop hu0_zero hPZ hv_gt
    have hM3_in := ((proposition_2_4_z3dual_proved hS).2.2.2 h₁ K hcont ⟨r₀, hj⟩).1
    have hI : ![0, minMult3 (gUp g) 1, 0] ∈ I_UP H g δ :=
      ⟨minMult3 (gUp g) 1 * g 3 + δ, hM3_in, by simp [W_UP, dot3, gUp]⟩
    exact ((proposition_2_4_z3dual_proved hS).1.1 _).mp hI
      ⟨P, hPZ, fun i => by fin_cases i <;> simp <;> omega⟩
  -- Plug `v₀ = ηK, γK = 1` into `Y_top + g 5 = X_K - δ`: `g 2 = u₀ g 1 + (w₀ + 1) g 5 + δ`!
  have hg2_eq : g 2 = u₀ * g 1 + (w₀ + 1) * g 5 + δ := by
    have hXKz : (γK : ℤ) * g 2 + (ηK : ℤ) * g 3 = (xK : ℤ) := by exact_mod_cast hrepXK.2.2
    have hKstep : (K - 1) * δ + δ = K * δ := by
      have : K = (K - 1) + 1 := by omega
      conv_rhs => rw [this, add_mul, one_mul]
    have hKs_z : ((h₁ + K * δ : ℕ) : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) + δ := by
      exact_mod_cast (show h₁ + (K - 1) * δ + δ = h₁ + K * δ by omega).symm
    rw [hv0_eq] at hY_z; rw [hγK1] at hXKz; unfold W05 at hxK
    have hZ : (g 2 : ℤ) = (u₀ * g 1 + (w₀ + 1) * g 5 + δ : ℕ) := by
      push_cast at hXKz ⊢; linarith only [hY_z, hXKz, hxK, hKs_z]
    exact_mod_cast hZ
  -- Substitute into `xrm1 = (cLo6 g 1 - 1) g 2` -> `xrm1 - g 5 ∈ H`, contradiction!
  have hxrm1_val : xrm1 = (cLo6 g 1 - 1) * g 2 := by
    have : (xrm1 : ℤ) = ((cLo6 g 1 - 1) * g 2 : ℕ) := hxrm1.trans hj.2.2.1
    exact_mod_cast this
  have hno5 := (X_excludes_outside hS hhrm1 hxrm1).2.2.2
  apply hno5
  refine ⟨u₀ * g 1 + (cLo6 g 1 - 3) * g 2 + 1 * g 3 + w₀ * g 5,
    by simpa only [zero_mul, add_zero, zero_add] using
      linComb_mem hS 0 u₀ (cLo6 g 1 - 3) 1 0 w₀, ?_⟩
  have hs1 := g_step1 hS
  have hmul : (cLo6 g 1 - 1) * g 2 = (cLo6 g 1 - 3) * g 2 + g 2 + g 2 := by
    have : cLo6 g 1 - 1 = (cLo6 g 1 - 3) + 1 + 1 := by omega
    conv_lhs => rw [this, add_mul, add_mul, one_mul]
  have hw' : (w₀ + 1) * g 5 = w₀ * g 5 + g 5 := by ring
  omega

/-- `BB` Case 1 (`K₁ = 2`, `b₁ = 1`): kills `r₀ = 2`. -/
private theorem bb_jump_K1_eq2_contra {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K r₀ : ℕ}
    (hS : SixConstantStep H g F δ) (hK : 3 ≤ K)
    (hwalk : IsMaximalWalk (B0145 g) δ h₁ K)
    (hloB : lowerStopType H g δ h₁ 0 2 = StopType.B)
    (hj : HasXJumpAt g F δ h₁ K r₀) (hK1 : r₀ = 2)
    {a₁ b₁ c₁ d₁ : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hb1 : b₁ = 1) : False := by
  have hr0_pos : 1 ≤ r₀ := hj.1
  have hr0K : r₀ < K := hj.2.1
  have hcont := hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  have hhr : h₁ + r₀ * δ ∈ B0145 g := hcont.2 r₀ (by omega)
  have hhrm1 : h₁ + (r₀ - 1) * δ ∈ B0145 g := hcont.2 (r₀ - 1) (by omega)
  obtain ⟨aK, bK, hrepK_0, _, _⟩ := (B0145_reps hS hhK).1
  obtain ⟨cK, dK, hrepK_2, _, _⟩ := (B0145_reps hS hhK).2.1
  obtain ⟨x₁, γ₁, η₁, hx1, hrepX1⟩ := (B0145_reps hS hh1).2.2
  obtain ⟨xK, γK, ηK, hxK, hrepXK⟩ := (B0145_reps hS hhK).2.2
  obtain ⟨xr, γr, ηr, hxr, hrepXr⟩ := (B0145_reps hS hhr).2.2
  obtain ⟨xrm1, γrm1, ηrm1, hxrm1, hrepXrm1⟩ := (B0145_reps hS hhrm1).2.2
  have h61 := lemma_6_1_6axis_proved hS (by omega) hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK
  have hcHi1 : 4 ≤ cHi6 g 1 := by have := h61.1.2.1; omega
  have hcLo1 : 5 ≤ cLo6 g 1 := by have : cHi6 g 1 < cLo6 g 1 := cHi_lt_cLo (k := 3) hS 1; omega
  have huniq_j := ((corollary_2_3_nowrap_x_proved hS).2.2.1 h₁ K hcont).1
  have hnoj : ∀ r', 0 < r' → r' ≤ r₀ - 1 → ¬ HasXJumpAt g F δ h₁ K r' := fun r' _ hle hj' => by
    have := huniq_j r' r₀ hj' hj; omega
  have hxrm1_val : xrm1 = (cLo6 g 1 - 1) * g 2 := by
    have : (xrm1 : ℤ) = ((cLo6 g 1 - 1) * g 2 : ℕ) := hxrm1.trans hj.2.2.1
    exact_mod_cast this
  have hrep_rm1_std : IsUnwrappedRep6 g 1 xrm1 (cLo6 g 1 - 1) 0 :=
    ⟨show cLo6 g 1 - 1 < cLo6 g 1 by omega, show 0 < cHi6 g 1 by omega, by simp [hxrm1_val]⟩
  have hur := unwrapped_unique (k := 3) hS 1 hrepXrm1 hrep_rm1_std
  obtain ⟨hγ_lin, hη_lin⟩ := X_segment_linear hS hcont (r₁ := 0) (r₂ := r₀ - 1) (by omega) (by omega) hnoj
    (by simpa using hx1) hrepX1 hxrm1 hrepXrm1
  have hη1_1 : η₁ = 1 := by omega
  have hγ1_eq : γ₁ = γrm1 - 1 := by omega
  obtain ⟨hno3_h0, hnc_h0, _⟩ := lower_stopB_spec hS hwalk hloB hrep1_0 hrep1_2
  obtain ⟨_, _, u'₀, v'₀, w'₀, hY_z, hPbot, hv0_le, hu0_zero⟩ :=
    ba_step1_v0_le_gamma1 hS hh1 hrep1_0 hrep1_2 hx1 hrepX1 hb1 hno3_h0 hnc_h0
  have hv0_eq : v'₀ = γ₁ := by
    by_contra hne
    have hD := (h61.2.2.1.2 0 (r₀ - 1) (by omega) (by omega) hnoj x₁ γ₁ η₁ xrm1 γrm1 ηrm1
      (by simpa using hx1) hrepX1 hxrm1 hrepXrm1).2
    obtain ⟨Q, hQZ, hQle⟩ := hD
    have hv_gt : v'₀ < Q 1 := by have := hQle 1; simp at this; omega
    have hm2_le := dn_corner_above_v0_gives_m2' hS hh1 hrep1_0 hrep1_2 hb1 hPbot hu0_zero hQZ hv_gt
    have hM2'_in := ((proposition_2_4_z3dual_proved hS).2.2.2 h₁ K hcont ⟨r₀, hj⟩).2
    have hI : ![0, minMult3 (gDn g) 1, 0] ∈ I_DN H g δ := by simpa [I_DN, W_DN, dot3, gDn] using hM2'_in
    exact ((proposition_2_4_z3dual_proved hS).1.2 _).mp hI
      ⟨Q, hQZ, fun i => by fin_cases i <;> simp <;> omega⟩
  -- Plug `v'₀ = γ₁, η₁ = 1` into `Y_bot + g 4 = X_1 + δ`: `u'₀ g 0 + (w'₀ + 1) g 4 = g 3 + δ`!
  have hg3_eq : u'₀ * g 0 + (w'₀ + 1) * g 4 = g 3 + δ := by
    have hX1z : (γ₁ : ℤ) * g 2 + (η₁ : ℤ) * g 3 = (x₁ : ℤ) := by exact_mod_cast hrepX1.2.2
    have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast g_step0 hS
    have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast g_step2 hS
    rw [hv0_eq] at hY_z; rw [hη1_1] at hX1z; unfold W05 at hx1
    have hZ : ((u'₀ * g 0 + (w'₀ + 1) * g 4 : ℕ) : ℤ) = ((g 3 + δ : ℕ) : ℤ) := by
      push_cast at hX1z ⊢; linarith only [hY_z, hX1z, hx1, hs0z, hs2z]
    exact_mod_cast hZ
  -- Substitute `2 g 3 = g 2 + (g 3 + δ) = g 2 + u'₀ g 0 + (w'₀ + 1) g 4` into `xr = (cHi6 g 1 - 1) g 3`!
  have hxr_val : xr = (cHi6 g 1 - 1) * g 3 := by
    have : (xr : ℤ) = ((cHi6 g 1 - 1) * g 3 : ℕ) := hxr.trans hj.2.2.2
    exact_mod_cast this
  have hno4 := (X_excludes_outside hS hhr hxr).2.2.1
  apply hno4
  refine ⟨u'₀ * g 0 + 1 * g 2 + (cHi6 g 1 - 3) * g 3 + w'₀ * g 4,
    by simpa only [zero_mul, add_zero, zero_add] using
      linComb_mem hS u'₀ 0 1 (cHi6 g 1 - 3) w'₀ 0, ?_⟩
  have hs1 := g_step1 hS
  have hmul : (cHi6 g 1 - 1) * g 3 = (cHi6 g 1 - 3) * g 3 + g 3 + g 3 := by
    have : cHi6 g 1 - 1 = (cHi6 g 1 - 3) + 1 + 1 := by omega
    conv_lhs => rw [this, add_mul, add_mul, one_mul]
  have hw' : (w'₀ + 1) * g 4 = w'₀ * g 4 + g 4 := by ring
  omega

set_option maxHeartbeats 600000 in
/-- `BB` Case 2A (jump-free, `aK = 1` and `2 ≤ cK`). -/
private theorem bb_jumpfree_aK1_cKge2 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (hK : 3 ≤ K)
    (hwalk : IsMaximalWalk (B0145 g) δ h₁ K)
    (hloB : lowerStopType H g δ h₁ 0 2 = StopType.B)
    (hhiB : upperStopType H g δ h₁ K 0 2 = StopType.B)
    (hjf : IsJumpFree g F δ h₁ K)
    {a₁ b₁ c₁ d₁ aK bK cK dK : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK)
    (haK : aK = 1) (hcK2 : 2 ≤ cK) : False := by
  have hcont := hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  obtain ⟨x₁, γ₁, η₁, hx1, hrepX1⟩ := (B0145_reps hS hh1).2.2
  obtain ⟨xK, γK, ηK, hxK, hrepXK⟩ := (B0145_reps hS hhK).2.2
  obtain ⟨hshift_a, hshift_b, hshift_c, hshift_d⟩ :=
    walk_linear_shift hS hcont hrep1_0 hrep1_2 (K - 1) (by omega) aK bK cK dK hrepK_0 hrepK_2
  have hnoj : ∀ r₀, 0 < r₀ → r₀ ≤ K - 1 → ¬ HasXJumpAt g F δ h₁ K r₀ := fun r₀ _ _ hj => hjf ⟨r₀, hj⟩
  obtain ⟨hγ_lin, hη_lin⟩ := X_segment_linear hS hcont (r₁ := 0) (r₂ := K - 1) (by omega) (by omega) hnoj
    (by simpa using hx1) hrepX1 hxK hrepXK
  have h61 := lemma_6_1_6axis_proved hS (by omega) hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK
  obtain ⟨hno3_h0, hnc_h0, hb1_or_d1⟩ := lower_stopB_spec hS hwalk hloB hrep1_0 hrep1_2
  obtain ⟨hno2_hK1, hnc_hK1, _⟩ := upper_stopB_spec hS hwalk hhiB hrepK_0 hrepK_2
  obtain ⟨hno0_hK1, hv_all_top, u₀_init, v₀_init, w₀_init, _, hPtop_init, hv0_init_le, hu0_init_z⟩ :=
    ab_step1_v0_le_etaK hS (by omega) hhK hrepK_0 hrepK_2 hxK hrepXK haK hno2_hK1 hnc_hK1
  have hu0_iz : u₀_init = 0 := hu0_init_z hcK2
  have hPtop_init' : ![bK, v₀_init, w₀_init] ∈ Z_UP g (F - δ) := by
    simpa [hu0_iz] using hPtop_init
  -- Maximize `v₀ ≤ ηK` with `∃ w₀, ![bK, v₀, w₀] ∈ Z_UP g (F - δ)`
  classical
  let S_v := (Finset.range (ηK + 1)).filter (fun v => ∃ w, ![bK, v, w] ∈ Z_UP g (F - δ))
  have hSv_ne : S_v.Nonempty := ⟨v₀_init, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), ⟨w₀_init, hPtop_init'⟩⟩⟩
  set v₀ := S_v.max' hSv_ne
  have hv0_mem := Finset.mem_filter.mp (Finset.max'_mem S_v hSv_ne)
  have hv0_le : v₀ ≤ ηK := by have := Finset.mem_range.mp hv0_mem.1; omega
  obtain ⟨w₀, hPtop⟩ := hv0_mem.2
  have hv0_max : ∀ v ≤ ηK, (∃ w, ![bK, v, w] ∈ Z_UP g (F - δ)) → v ≤ v₀ := fun v hv hex =>
    Finset.le_max' S_v v (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hex⟩)
  set j_hi := ηK - v₀
  have hKstep : (K - 1) * δ + δ = K * δ := by
    have : K = (K - 1) + 1 := by omega
    conv_rhs => rw [this, add_mul, one_mul]
  obtain ⟨hK1_eq0, hK1_eq2, hhK1_mem, _, _, _⟩ := B0145_hK1_basics hS (by omega) hhK hrepK_0 hrepK_2
  have hK1_pure : (bK + 1) * g 1 = h₁ + K * δ := by
    rw [haK, Nat.sub_self, zero_mul, zero_add] at hK1_eq0; exact hK1_eq0
  have hs0 := g_step0 hS; have hs1 := g_step1 hS; have hs2 := g_step2 hS
  -- Every `P ∈ Z_UP(F - δ)` satisfies `P 0 ≤ bK` (since `h_{K+2} ∈ H`)
  have hUP_P0_le : ∀ P ∈ Z_UP g (F - δ), P 0 ≤ bK := by
    intro P hPZ; by_contra hgt
    have hI : ![bK + 1, 0, 0] ∈ I_UP H g δ := by
      refine ⟨(cK - 2) * g 4 + (dK + 2) * g 5, pair_lin_mem hS 4 5 _ _, ?_⟩
      simp only [W_UP, dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
      have hc' : (cK - 1) * g 4 = (cK - 2) * g 4 + g 4 := by
        have : cK - 1 = (cK - 2) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hd' : (dK + 2) * g 5 = (dK + 1) * g 5 + g 5 := by ring
      omega
    exact ((proposition_2_4_z3dual_proved hS).1.1 _).mp hI
      ⟨P, hPZ, fun i => by fin_cases i <;> simp <;> omega⟩
  -- `m₃ g 3 + δ ∉ H` (from `![0, η₁ - 1, 0] ∈ D_UP` and `η₁ - 1 ≥ ηK + 1 > v₀`)
  have hm3_not_H : ¬ IntMem H ((minMult3 (gUp g) 1 * g 3 : ℕ) + (δ : ℤ)) := by
    intro hm
    have hD := (h61.2.2.1.2 0 (K - 1) (by omega) (by omega) hnoj x₁ γ₁ η₁ xK γK ηK
      (by simpa using hx1) hrepX1 hxK hrepXK).1
    obtain ⟨P, hPZ, hPle⟩ := hD
    have hv_gt : v₀ < P 1 := by have := hPle 1; simp at this; omega
    have hm3_le := up_corner_above_v0_gives_m3 hS (by omega) hhK hrepK_0 hrepK_2 haK
      (u₀ := 0) (by simpa using hPtop) (fun _ => rfl) hPZ hv_gt
    have hI : ![0, minMult3 (gUp g) 1, 0] ∈ I_UP H g δ := by simpa [I_UP, W_UP, dot3, gUp] using hm
    exact ((proposition_2_4_z3dual_proved hS).1.1 _).mp hI
      ⟨P, hPZ, fun i => by fin_cases i <;> simp <;> omega⟩
  -- `m'₂ g 2 - δ ∉ H` (from bottom Type-B, handling `b₁ = 1` or `d₁ = 1` via `swap02`)
  have hm2'_not_H : ¬ IntMem H ((minMult3 (gDn g) 1 * g 2 : ℕ) - (δ : ℤ)) := by
    intro hm
    have hD := (h61.2.2.1.2 0 (K - 1) (by omega) (by omega) hnoj x₁ γ₁ η₁ xK γK ηK
      (by simpa using hx1) hrepX1 hxK hrepXK).2
    obtain ⟨Q, hQZ, hQle⟩ := hD
    have hI : ![0, minMult3 (gDn g) 1, 0] ∈ I_DN H g δ := by simpa [I_DN, W_DN, dot3, gDn] using hm
    rcases hb1_or_d1 with hb1 | hd1
    · obtain ⟨_, _, u'₀, v'₀, w'₀, _, hPbot, hv0'_le, hu0'_z⟩ :=
        ba_step1_v0_le_gamma1 hS hh1 hrep1_0 hrep1_2 hx1 hrepX1 hb1 hno3_h0 hnc_h0
      have hv_gt : v'₀ < Q 1 := by have := hQle 1; simp at this; omega
      have hm2_le := dn_corner_above_v0_gives_m2' hS hh1 hrep1_0 hrep1_2 hb1 hPbot hu0'_z hQZ hv_gt
      exact ((proposition_2_4_z3dual_proved hS).1.2 _).mp hI
        ⟨Q, hQZ, fun i => by fin_cases i <;> simp <;> omega⟩
    · let g' := g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false
      have hS' := sixConstantStep_swap02 hS
      have hwalk' := maximalWalk_swap02 hS hwalk
      have hh1' : h₁ ∈ B0145 g' := (mem_B0145_swap02_iff hS).mpr hh1
      have hloB' : lowerStopType H g' δ h₁ 0 2 = StopType.B := by rw [lowerStopType_swap02]; exact hloB
      have hrep0' : IsUnwrappedRep6 g' 0 h₁ c₁ d₁ :=
        ⟨by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_2.1,
         by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_2.2.1,
         by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_2.2.2⟩
      have hrep2' : IsUnwrappedRep6 g' 2 h₁ a₁ b₁ :=
        ⟨by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_0.1,
         by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_0.2.1,
         by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_0.2.2⟩
      have hrepX1' : IsUnwrappedRep6 g' 1 x₁ γ₁ η₁ :=
        ⟨by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepX1.1,
         by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepX1.2.1,
         by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepX1.2.2⟩
      obtain ⟨hno3', hnc', _⟩ := lower_stopB_spec hS' hwalk' hloB' hrep0' hrep2'
      obtain ⟨_, _, u'₀, v'₀, w'₀, _, hPbot', hv0'_le, hu0'_z⟩ :=
        ba_step1_v0_le_gamma1 hS' hh1' hrep0' hrep2' (by rw [W05_swap02 hS]; exact hx1) hrepX1' hd1 hno3' hnc'
      have hQ' : ![Q 2, Q 1, Q 0] ∈ Z_DN g' (F + δ) := by
        have hsw0 : g' 0 = g 4 := rfl
        have hsw2 : g' 2 = g 2 := rfl
        have hsw4 : g' 4 = g 0 := rfl
        change (dot3 ![Q 2, Q 1, Q 0] (gDn g') : ℤ) = F + δ
        have h1 : (dot3 Q (gDn g) : ℤ) = F + δ := hQZ
        simp only [dot3, gDn, hsw0, hsw2, hsw4, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h1 ⊢
        push_cast at h1 ⊢
        linarith only [h1]
      have hv_gt : v'₀ < (![Q 2, Q 1, Q 0] : Fin 3 → ℕ) 1 := by have := hQle 1; simp at this ⊢; omega
      have hm2_le := dn_corner_above_v0_gives_m2' hS' hh1' hrep0' hrep2' hd1 hPbot' hu0'_z hQ' hv_gt
      rw [minMult3_gDn_1_swap02] at hm2_le; simp at hm2_le
      exact ((proposition_2_4_z3dual_proved hS).1.2 _).mp hI
        ⟨Q, hQZ, fun i => by fin_cases i <;> simp <;> omega⟩
  -- Prove `j_hi ≥ 3` and `w₀ ≥ 1`
  have hYtop_eq : (v₀ * g 3 + w₀ * g 5 : ℤ) = F - ((h₁ + K * δ : ℕ) : ℤ) + g 0 := by
    have h1 : (bK * g 1 + v₀ * g 3 + w₀ * g 5 : ℤ) = F - δ := by simpa [Z_UP, dot3, gUp] using hPtop
    have h2 : ((bK + 1 : ℕ) : ℤ) * g 1 = ((h₁ + K * δ : ℕ) : ℤ) := by exact_mod_cast hK1_pure
    push_cast at h2 ⊢; linarith only [h1, h2, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0]
  have hw_rel : (w₀ + 1) * g 5 + δ = γK * g 2 + j_hi * g 3 := by
    have hXKz : (γK : ℤ) * g 2 + (ηK : ℤ) * g 3 = (xK : ℤ) := by exact_mod_cast hrepXK.2.2
    have hKs_z : ((h₁ + K * δ : ℕ) : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) + δ := by
      exact_mod_cast (show h₁ + (K - 1) * δ + δ = h₁ + K * δ by omega).symm
    have hZ : (((w₀ + 1) * g 5 + δ : ℕ) : ℤ) = ((γK * g 2 + j_hi * g 3 : ℕ) : ℤ) := by
      have _cj : (j_hi : ℤ) = (ηK : ℤ) - v₀ := by omega
      unfold W05 at hxK; push_cast; rw [_cj]; linarith only [hYtop_eq, hXKz, hxK, hKs_z]
    exact_mod_cast hZ
  have hgDn_pos : ∀ i : Fin 3, 0 < gDn g i := fun i => by fin_cases i <;> exact hS.gen_pos _
  obtain ⟨_, r', hr'1, hr'rel⟩ := minMult3_spec (gDn g) hgDn_pos 1
  have hr'_sum : 2 ≤ r' 0 + r' 2 := herzog_rel_sum_ge2_dn hS ⟨hr'1, hr'rel⟩
  have hm2'_bd : γK + min ηK (r' 0 + r' 2) + 1 ≤ minMult3 (gDn g) 1 :=
    h61.2.1.2.2.2.2.2.2 r' ⟨hr'1, hr'rel⟩
  have hjhi_ge3 : 3 ≤ j_hi := by
    by_contra hlt
    have hj_cases : j_hi = 0 ∨ j_hi = 1 ∨ j_hi = 2 := by omega
    rcases hj_cases with hj0 | hj1 | hj2
    · rw [hj0, zero_mul, add_zero] at hw_rel
      apply hm2'_not_H
      refine ⟨(w₀ + 1) * g 5 + (minMult3 (gDn g) 1 - γK) * g 2,
        pair_lin_mem hS 5 2 _ _, ?_⟩
      have hmul : minMult3 (gDn g) 1 * g 2 = γK * g 2 + (minMult3 (gDn g) 1 - γK) * g 2 := by
        have : minMult3 (gDn g) 1 = γK + (minMult3 (gDn g) 1 - γK) := by omega
        conv_lhs => rw [this, add_mul]
      omega
    · rw [hj1, one_mul] at hw_rel
      have hrel1 : (w₀ + 1) * g 5 = (γK + 1) * g 2 := by
        have : (γK + 1) * g 2 = γK * g 2 + g 2 := by ring
        omega
      have hw0_pos : 1 ≤ w₀ := by
        by_contra hz; have hw0 : w₀ = 0 := by omega
        rw [hw0, zero_add, one_mul] at hrel1
        by_cases hγ0 : γK = 0
        · rw [hγ0, zero_add, one_mul] at hrel1; exact absurd (hS.injective hrel1) (by decide)
        · have hat := hS.gen_atom 5
          rcases hat.2.2 (g 2) (hS.gen_mem 2) (γK * g 2) (H.nsmul_mem (hS.gen_mem 2) _)
            (by linarith only [hrel1]) with hL | hR
          · have := hS.gen_pos 2; omega
          · have := Nat.mul_pos (show 0 < γK by omega) (hS.gen_pos 2); omega
      apply hm2'_not_H
      refine ⟨g 4 + w₀ * g 5 + (minMult3 (gDn g) 1 - (γK + 1)) * g 2,
        H.add_mem (H.add_mem (hS.gen_mem 4) (H.nsmul_mem (hS.gen_mem 5) _))
          (H.nsmul_mem (hS.gen_mem 2) _), ?_⟩
      have hmul : minMult3 (gDn g) 1 * g 2 = (γK + 1) * g 2 + (minMult3 (gDn g) 1 - (γK + 1)) * g 2 := by
        have : minMult3 (gDn g) 1 = (γK + 1) + (minMult3 (gDn g) 1 - (γK + 1)) := by omega
        conv_lhs => rw [this, add_mul]
      have hw' : (w₀ + 1) * g 5 = w₀ * g 5 + g 5 := by ring
      omega
    · rw [hj2] at hw_rel
      have hrel2 : (w₀ + 1) * g 5 = (γK + 2) * g 2 + δ := by
        have : (γK + 2) * g 2 = γK * g 2 + 2 * g 2 := by ring
        omega
      have hw0_pos : 1 ≤ w₀ := by
        by_contra hz; have hw0 : w₀ = 0 := by omega
        rw [hw0, zero_add, one_mul] at hrel2
        have hg4eq : g 4 = (γK + 2) * g 2 := by omega
        have hat := hS.gen_atom 4
        rcases hat.2.2 (g 2) (hS.gen_mem 2) ((γK + 1) * g 2) (H.nsmul_mem (hS.gen_mem 2) _)
          (by linarith only [hg4eq]) with hL | hR
        · have := hS.gen_pos 2; omega
        · have := Nat.mul_pos (show 0 < γK + 1 by omega) (hS.gen_pos 2); omega
      apply hm2'_not_H
      refine ⟨2 * g 4 + (w₀ - 1) * g 5 + (minMult3 (gDn g) 1 - (γK + 2)) * g 2,
        H.add_mem (H.add_mem (H.nsmul_mem (hS.gen_mem 4) 2) (H.nsmul_mem (hS.gen_mem 5) _))
          (H.nsmul_mem (hS.gen_mem 2) _), ?_⟩
      have hmul : minMult3 (gDn g) 1 * g 2 = (γK + 2) * g 2 + (minMult3 (gDn g) 1 - (γK + 2)) * g 2 := by
        have : minMult3 (gDn g) 1 = (γK + 2) + (minMult3 (gDn g) 1 - (γK + 2)) := by omega
        conv_lhs => rw [this, add_mul]
      have hw' : (w₀ + 1) * g 5 = (w₀ - 1) * g 5 + 2 * g 5 := by
        have : w₀ + 1 = (w₀ - 1) + 2 := by omega
        conv_lhs => rw [this, add_mul]
      omega
  have hw0_pos : 1 ≤ w₀ := by
    by_contra hz; have hw0 : w₀ = 0 := by omega
    rw [hw0, zero_add, one_mul] at hw_rel
    have hg5_eq : g 5 = (γK + 1) * g 2 + (j_hi - 1) * g 3 := by
      have hj' : j_hi * g 3 = (j_hi - 1) * g 3 + g 3 := by
        have : j_hi = (j_hi - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hγ' : (γK + 1) * g 2 = γK * g 2 + g 2 := by ring
      omega
    have hat := hS.gen_atom 5
    rcases hat.2.2 ((γK + 1) * g 2) (H.nsmul_mem (hS.gen_mem 2) _)
      ((j_hi - 1) * g 3) (H.nsmul_mem (hS.gen_mem 3) _) hg5_eq with hL | hR
    · have := Nat.mul_pos (show 0 < γK + 1 by omega) (hS.gen_pos 2); omega
    · have := Nat.mul_pos (show 0 < j_hi - 1 by omega) (hS.gen_pos 3); omega
  -- Construct `Z_hi := h_{K+1} - g 0 + (v₀ + 1) g 3 ∈ H`
  have hY_sub_not : ¬ IntMem H (F - (((h₁ + K * δ : ℕ) : ℤ) - g 0 + ((v₀ + 1 : ℕ) : ℤ) * g 3)) := by
    intro ⟨m, hmH, hmeq⟩
    have hm_no (j : Fin 3) : ¬ IntMem H ((m : ℤ) - g ⟨2 * j.val, by omega⟩) := by
      intro ⟨w, hwH, hweq⟩
      have hst := hS.step j
      have hY_no_ev : ¬ IntMem H ((F - ((h₁ + K * δ : ℕ) : ℤ) + g 0) - g ⟨2 * j.val, by omega⟩) := by
        intro hm'
        apply (hS.symmetric _).mp hm'
        refine ⟨bK * g 1 + g ⟨2 * j.val + 1, by omega⟩,
          H.add_mem (H.nsmul_mem (hS.gen_mem 1) bK) (hS.gen_mem _), ?_⟩
        have hb' : (bK + 1) * g 1 = bK * g 1 + g 1 := by ring
        omega
      apply hY_no_ev
      refine ⟨w + (v₀ + 1) * g 3, H.add_mem hwH (H.nsmul_mem (hS.gen_mem 3) _), by push_cast at hmeq ⊢; omega⟩
    obtain ⟨ym, hym⟩ := mem_S_UP_of_excludes_even hS hmH (hm_no 0) (hm_no 1) (hm_no 2)
    have hP' : ![bK + ym 0, v₀ + 1 + ym 1, ym 2] ∈ Z_UP g (F - δ) := by
      change (dot3 ![bK + ym 0, v₀ + 1 + ym 1, ym 2] (gUp g) : ℤ) = F - δ
      simp only [dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have h1 : (ym 0 * g 1 + ym 1 * g 3 + ym 2 * g 5 : ℤ) = m := by
        have : ym 0 * g 1 + ym 1 * g 3 + ym 2 * g 5 = m := by simpa [dot3, gUp] using hym
        exact_mod_cast this
      have h2 : ((bK + 1 : ℕ) : ℤ) * g 1 = ((h₁ + K * δ : ℕ) : ℤ) := by exact_mod_cast hK1_pure
      push_cast at hmeq h2 ⊢; linarith only [h1, h2, hmeq, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0]
    have hym0 : ym 0 = 0 := by have := hUP_P0_le _ hP'; simp at this; omega
    have hY_alt : (ym 0 * g 1 + (v₀ + 1 + ym 1) * g 3 + ym 2 * g 5 : ℤ) =
        F - ((h₁ + K * δ : ℕ) : ℤ) + g 0 := by
      have h1 : (ym 0 * g 1 + ym 1 * g 3 + ym 2 * g 5 : ℤ) = m := by
        have : ym 0 * g 1 + ym 1 * g 3 + ym 2 * g 5 = m := by simpa [dot3, gUp] using hym
        exact_mod_cast this
      push_cast at hmeq ⊢; linarith only [h1, hmeq]
    have hv'_le : v₀ + 1 + ym 1 ≤ ηK := hv_all_top (ym 0) (v₀ + 1 + ym 1) (ym 2) hY_alt
    have hv'_le_v0 := hv0_max (v₀ + 1 + ym 1) hv'_le ⟨ym 2, by simpa [hym0] using hP'⟩
    omega
  obtain ⟨Zhi, hZhiH, hZhi_eq⟩ := hS.symmetric.complement_of_gap hY_sub_not
  have hZhi_val : (Zhi : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) - g 0 + ((v₀ + 1 : ℕ) : ℤ) * g 3 := by
    linarith only [hZhi_eq]
  have hZhi_F : (Zhi : ℤ) + γK * g 2 + ((j_hi - 1 : ℕ) : ℤ) * g 3 = F + g 5 + δ := by
    have hXKz : (γK : ℤ) * g 2 + (ηK : ℤ) * g 3 = (xK : ℤ) := by exact_mod_cast hrepXK.2.2
    have hKs_z : ((h₁ + K * δ : ℕ) : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) + δ := by
      exact_mod_cast (show h₁ + (K - 1) * δ + δ = h₁ + K * δ by omega).symm
    have _cj : ((j_hi - 1 : ℕ) : ℤ) = (ηK : ℤ) - v₀ - 1 := by omega
    unfold W05 at hxK; push_cast at hZhi_val hKs_z hxK ⊢; rw [_cj]; linarith only [hZhi_val, hXKz, hxK, hKs_z]
  -- `Zhi` excludes `g 2, g 3, g 4, g 5`, so `Zhi ∈ pairSubmonoid6 g 0`
  have hZhi_no : ∀ j : Fin 6, j ∉ matchedPairK (k := 3) 0 → ¬ IntMem H ((Zhi : ℤ) - g j) := by
    intro j hj hm
    have hjc : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
      fin_cases j <;> simp [matchedPair, matchedPairK] at hj ⊢
    rcases hjc with rfl | rfl | rfl | rfl
    · apply (hS.symmetric _).mp hm
      refine ⟨g 4 + (w₀ - 1) * g 5, H.add_mem (hS.gen_mem 4) (H.nsmul_mem (hS.gen_mem 5) _), ?_⟩
      have hw' : w₀ * g 5 = (w₀ - 1) * g 5 + g 5 := by
        have : w₀ = (w₀ - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hw1 : ((w₀ - 1 : ℕ) : ℤ) = (w₀ : ℤ) - 1 := by omega
      push_cast [hw1] at hZhi_val hYtop_eq ⊢
      linarith only [hZhi_val, hYtop_eq,
        show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1, show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2]
    · apply (hS.symmetric _).mp hm
      refine ⟨w₀ * g 5, H.nsmul_mem (hS.gen_mem 5) _, ?_⟩
      push_cast at hZhi_val hYtop_eq ⊢; linarith only [hZhi_val, hYtop_eq]
    · obtain ⟨w, hwH, hweq⟩ := hm
      apply hS.symmetric.greatest_gap.1
      refine ⟨w + (γK + 2) * g 2 + (j_hi - 3) * g 3,
        by rw [add_assoc]; exact H.add_mem hwH (pair_lin_mem hS 2 3 _ _), ?_⟩
      have _c1 : ((j_hi - 1 : ℕ) : ℤ) = ((j_hi - 3 : ℕ) : ℤ) + 2 := by omega
      push_cast; rw [_c1] at hZhi_F
      linarith only [hZhi_F, hweq, show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1,
        show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2]
    · obtain ⟨w, hwH, hweq⟩ := hm
      apply hS.symmetric.greatest_gap.1
      refine ⟨w + (γK + 1) * g 2 + (j_hi - 2) * g 3,
        by rw [add_assoc]; exact H.add_mem hwH (pair_lin_mem hS 2 3 _ _), ?_⟩
      have _c1 : ((j_hi - 1 : ℕ) : ℤ) = ((j_hi - 2 : ℕ) : ℤ) + 1 := by omega
      push_cast; rw [_c1] at hZhi_F
      linarith only [hZhi_F, hweq, show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1]
  obtain ⟨y₀, y₁, hy_eq⟩ := (mem_pairSubmonoid_iff (k := 3) g 0).mp
    (mem_pairSubmonoid_of_excludes_outside (k := 3) hS 0 hZhiH hZhi_no)
  change y₀ * g 0 + y₁ * g 1 = Zhi at hy_eq
  have hy1_le : y₁ ≤ bK := by
    by_contra hgt
    -- `(v₀ + 1) g 3 = (y₀ + 1) g 0 + (y₁ - (bK + 1)) g 1` -> `X_K - g 0 ∈ H`, contradiction!
    have hXK_no0 := (X_excludes_outside hS hhK hxK).1
    apply hXK_no0
    refine ⟨y₀ * g 0 + (y₁ - (bK + 1)) * g 1 + γK * g 2 + (ηK - (v₀ + 1)) * g 3,
      by simpa only [zero_mul, add_zero, zero_add] using
        linComb_mem hS y₀ (y₁ - (bK + 1)) γK (ηK - (v₀ + 1)) 0 0, ?_⟩
    have eXK : γK * g 2 + ηK * g 3 = xK := hrepXK.2.2
    have hη' : ηK * g 3 = (ηK - (v₀ + 1)) * g 3 + (v₀ + 1) * g 3 := by
      have : ηK = (ηK - (v₀ + 1)) + (v₀ + 1) := by omega
      conv_lhs => rw [this, add_mul]
    have hy1' : y₁ * g 1 = (bK + 1) * g 1 + (y₁ - (bK + 1)) * g 1 := by
      have : y₁ = (bK + 1) + (y₁ - (bK + 1)) := by omega
      conv_lhs => rw [this, add_mul]
    have hZhi_nat : (bK + 1) * g 1 + (v₀ + 1) * g 3 = y₀ * g 0 + y₁ * g 1 + g 0 := by omega
    omega
  set s'₀ := bK - y₁
  have hy_rel : (y₀ + 1) * g 0 = (s'₀ + 1) * g 1 + (v₀ + 1) * g 3 := by
    have hb' : (bK + 1) * g 1 = y₁ * g 1 + (s'₀ + 1) * g 1 := by
      have : bK + 1 = y₁ + (s'₀ + 1) := by omega
      conv_lhs => rw [this, add_mul]
    have hy0' : (y₀ + 1) * g 0 = y₀ * g 0 + g 0 := by ring
    omega
  have hy0_ge : s'₀ + 1 ≤ y₀ := by
    by_contra hlt
    have h1 : (y₀ + 1) * g 0 ≤ (s'₀ + 1) * g 0 := Nat.mul_le_mul_right _ (by omega)
    have h2 : (s'₀ + 1) * g 1 = (s'₀ + 1) * g 0 + (s'₀ + 1) * δ := by rw [hs0, mul_add]
    have h3 : 0 < (v₀ + 1) * g 3 := Nat.mul_pos (by omega) (hS.gen_pos 3)
    omega
  -- `s'₀ ≥ dK + j_hi - 2 ≥ dK + 1` (else `F ∈ H`)
  have hs'0_ge : dK + 1 ≤ s'₀ := by
    by_contra hlt
    have hle : s'₀ + 1 ≤ (dK - 1) + (j_hi - 1) := by omega
    set k5 := min (s'₀ + 1) (dK - 1)
    set k3 := (s'₀ + 1) - k5
    have hk5 : k5 ≤ dK - 1 := by omega
    have hk3 : k3 ≤ j_hi - 1 := by omega
    have hksum : k5 + k3 = s'₀ + 1 := by omega
    apply hS.symmetric.greatest_gap.1
    refine ⟨(y₀ - (s'₀ + 1)) * g 0 + (γK + k3) * g 2 + (j_hi - 1 - k3) * g 3 +
        (cK + k5) * g 4 + (dK - 1 - k5) * g 5,
      by simpa only [zero_mul, add_zero, zero_add] using
        linComb_mem hS (y₀ - (s'₀ + 1)) 0 (γK + k3) (j_hi - 1 - k3) (cK + k5) (dK - 1 - k5), ?_⟩
    have hK0z : (g 0 : ℤ) + (bK : ℤ) * g 1 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by
      have : 1 * g 0 + bK * g 1 = h₁ + (K - 1) * δ := by have hraw := hrepK_0.2.2; rw [haK] at hraw; exact hraw
      exact_mod_cast (show g 0 + bK * g 1 = h₁ + (K - 1) * δ by linarith only [this])
    have hK2z : (cK : ℤ) * g 4 + (dK : ℤ) * g 5 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_2.2.2
    have hyz : (y₀ : ℤ) * g 0 + (y₁ : ℤ) * g 1 = (Zhi : ℤ) := by exact_mod_cast hy_eq
    have _c0 : ((y₀ - (s'₀ + 1) : ℕ) : ℤ) = (y₀ : ℤ) - (s'₀ : ℤ) - 1 := by omega
    have _c1 : ((j_hi - 1 - k3 : ℕ) : ℤ) = ((j_hi - 1 : ℕ) : ℤ) - k3 := by omega
    have _c2 : ((dK - 1 - k5 : ℕ) : ℤ) = (dK : ℤ) - 1 - k5 := by omega
    have _cs : (s'₀ : ℤ) = (bK : ℤ) - y₁ := by omega
    have _ck : (k3 : ℤ) = (bK : ℤ) - y₁ + 1 - k5 := by omega
    have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
    have hs1z : (g 3 : ℤ) = g 2 + δ := by exact_mod_cast hs1
    have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
    push_cast; simp only [_c0, _c1, _c2, _cs, _ck]
    simp only [hs0z, hs1z, hs2z] at hK0z hK2z hyz hZhi_F ⊢
    ring_nf at hK0z hK2z hyz hZhi_F ⊢
    linarith only [hK0z, hK2z, hyz, hZhi_F]
  -- Now finish on `b₁ = 1` vs `d₁ = 1 ∧ b₁ ≥ 2`!
  rcases hb1_or_d1 with hb1 | hd1
  · -- `b₁ = 1`: `K = bK ≥ s'₀ ≥ dK + 1 ≥ K + 1`!
    have hd1_pos := (B0145_rep_pos hS hh1).2 c₁ d₁ hrep1_2
    omega
  · by_cases hb1 : b₁ = 1
    · have hd1_pos := (B0145_rep_pos hS hh1).2 c₁ d₁ hrep1_2; omega
    · -- `d₁ = 1` and `b₁ ≥ 2`!
      have hb1_2 : 2 ≤ b₁ := by have := (B0145_rep_pos hS hh1).1 a₁ b₁ hrep1_0; omega
      let g' := g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false
      have hS' := sixConstantStep_swap02 hS
      have hwalk' := maximalWalk_swap02 hS hwalk
      have hh1' : h₁ ∈ B0145 g' := (mem_B0145_swap02_iff hS).mpr hh1
      have hloB' : lowerStopType H g' δ h₁ 0 2 = StopType.B := by rw [lowerStopType_swap02]; exact hloB
      have hrep0' : IsUnwrappedRep6 g' 0 h₁ c₁ d₁ :=
        ⟨by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_2.1,
         by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_2.2.1,
         by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_2.2.2⟩
      have hrep2' : IsUnwrappedRep6 g' 2 h₁ a₁ b₁ :=
        ⟨by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_0.1,
         by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_0.2.1,
         by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_0.2.2⟩
      have hrepX1' : IsUnwrappedRep6 g' 1 x₁ γ₁ η₁ :=
        ⟨by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepX1.1,
         by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepX1.2.1,
         by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepX1.2.2⟩
      obtain ⟨hno3', hnc', _⟩ := lower_stopB_spec hS' hwalk' hloB' hrep0' hrep2'
      obtain ⟨_, _, u'₀, v'₀, w'₀, hYbot'_z, hPbot', hv0'_le, hu0'_z⟩ :=
        ba_step1_v0_le_gamma1 hS' hh1' hrep0' hrep2' (by rw [W05_swap02 hS]; exact hx1) hrepX1' hd1 hno3' hnc'
      have hu'0 : u'₀ = 0 := hu0'_z hb1_2
      rw [hu'0] at hYbot'_z hPbot'
      -- `![w'₀, v'₀, c₁] ∈ Z_DN g (F + δ)` and `y₀ g 0 - δ = s'₀ g 1 + (v₀ + 1) g 3 ∈ H` -> `w'₀ ≤ y₀ - 1`!
      have hPbot_g : ![w'₀, v'₀, c₁] ∈ Z_DN g (F + δ) := by
        have hsw0 : g' 0 = g 4 := rfl
        have hsw2 : g' 2 = g 2 := rfl
        have hsw4 : g' 4 = g 0 := rfl
        change (dot3 ![w'₀, v'₀, c₁] (gDn g) : ℤ) = F + δ
        have h1 : (dot3 ![c₁, v'₀, w'₀] (gDn g') : ℤ) = F + δ := hPbot'
        simp only [dot3, gDn, hsw0, hsw2, hsw4, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h1 ⊢
        push_cast at h1 ⊢
        linarith only [h1]
      have hw'0_lt : w'₀ < y₀ := by
        by_contra hge
        have hI : ![y₀, 0, 0] ∈ I_DN H g δ := by
          refine ⟨s'₀ * g 1 + (v₀ + 1) * g 3, pair_lin_mem hS 1 3 _ _, ?_⟩
          simp only [W_DN, dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
          have : (y₀ + 1) * g 0 = y₀ * g 0 + g 0 := by ring
          have : (s'₀ + 1) * g 1 = s'₀ * g 1 + g 1 := by ring
          omega
        exact ((proposition_2_4_z3dual_proved hS).1.2 _).mp hI
          ⟨![w'₀, v'₀, c₁], hPbot_g, fun i => by fin_cases i <;> simp <;> omega⟩
      -- Prove `j_lo := γ₁ - v'₀ ≥ 3` (using `hm3_not_H`)
      set j_lo := γ₁ - v'₀
      have hbot_rel : (w'₀ + 1) * g 0 = j_lo * g 2 + η₁ * g 3 + δ := by
        have hX1z : (γ₁ : ℤ) * g 2 + (η₁ : ℤ) * g 3 = (x₁ : ℤ) := by exact_mod_cast hrepX1.2.2
        have hsy1 : g' 1 = g 5 := rfl
        have hsy2 : g' 2 = g 2 := rfl
        have hsy4 : g' 4 = g 0 := rfl
        change (((0 : ℕ) : ℤ) * g' 0 + (v'₀ : ℤ) * g' 2 + (w'₀ : ℤ) * g' 4) = F - ((h₁ : ℤ) - δ) + g' 1 at hYbot'_z
        simp only [hsy1, hsy2, hsy4, Nat.cast_zero, zero_mul, zero_add] at hYbot'_z
        unfold W05 at hx1
        have hZ : (((w'₀ + 1) * g 0 : ℕ) : ℤ) = ((j_lo * g 2 + η₁ * g 3 + δ : ℕ) : ℤ) := by
          have _cj : (j_lo : ℤ) = (γ₁ : ℤ) - v'₀ := by omega
          push_cast; rw [_cj]; linarith only [hYbot'_z, hX1z, hx1]
        exact_mod_cast hZ
      have hgUp_pos : ∀ i : Fin 3, 0 < gUp g i := fun i => by fin_cases i <;> exact hS.gen_pos _
      obtain ⟨_, r, hr1, hrrel⟩ := minMult3_spec (gUp g) hgUp_pos 1
      have hr_sum : 2 ≤ r 0 + r 2 := herzog_rel_sum_ge2_up hS ⟨hr1, hrrel⟩
      have hm3_bd : η₁ + min γ₁ (r 0 + r 2) + 1 ≤ minMult3 (gUp g) 1 :=
        h61.2.1.2.2.2.2.2.1 r ⟨hr1, hrrel⟩
      have hjlo_ge3 : 3 ≤ j_lo := by
        by_contra hlt
        have hj_cases : j_lo = 0 ∨ j_lo = 1 ∨ j_lo = 2 := by omega
        rcases hj_cases with hj0 | hj1 | hj2
        · rw [hj0, zero_mul, zero_add] at hbot_rel
          apply hm3_not_H
          refine ⟨(w'₀ + 1) * g 0 + (minMult3 (gUp g) 1 - η₁) * g 3, pair_lin_mem hS 0 3 _ _, ?_⟩
          have hmul : minMult3 (gUp g) 1 * g 3 = η₁ * g 3 + (minMult3 (gUp g) 1 - η₁) * g 3 := by
            have : minMult3 (gUp g) 1 = η₁ + (minMult3 (gUp g) 1 - η₁) := by omega
            conv_lhs => rw [this, add_mul]
          omega
        · rw [hj1, one_mul] at hbot_rel
          have hrel1 : (w'₀ + 1) * g 0 = (η₁ + 1) * g 3 := by
            have : (η₁ + 1) * g 3 = η₁ * g 3 + g 3 := by ring
            omega
          have hw'0_pos : 1 ≤ w'₀ := by
            by_contra hz; have hw0 : w'₀ = 0 := by omega
            rw [hw0, zero_add, one_mul] at hrel1
            by_cases hη0 : η₁ = 0
            · rw [hη0, zero_add, one_mul] at hrel1; exact absurd (hS.injective hrel1) (by decide)
            · have hat := hS.gen_atom 0
              rcases hat.2.2 (g 3) (hS.gen_mem 3) (η₁ * g 3) (H.nsmul_mem (hS.gen_mem 3) _)
                (by linarith only [hrel1]) with hL | hR
              · have := hS.gen_pos 3; omega
              · have := Nat.mul_pos (show 0 < η₁ by omega) (hS.gen_pos 3); omega
          apply hm3_not_H
          refine ⟨w'₀ * g 0 + g 1 + (minMult3 (gUp g) 1 - (η₁ + 1)) * g 3,
            H.add_mem (H.add_mem (H.nsmul_mem (hS.gen_mem 0) _) (hS.gen_mem 1))
              (H.nsmul_mem (hS.gen_mem 3) _), ?_⟩
          have hmul : minMult3 (gUp g) 1 * g 3 = (η₁ + 1) * g 3 + (minMult3 (gUp g) 1 - (η₁ + 1)) * g 3 := by
            have : minMult3 (gUp g) 1 = (η₁ + 1) + (minMult3 (gUp g) 1 - (η₁ + 1)) := by omega
            conv_lhs => rw [this, add_mul]
          have hw' : (w'₀ + 1) * g 0 = w'₀ * g 0 + g 0 := by ring
          omega
        · rw [hj2] at hbot_rel
          have hrel2 : (w'₀ + 1) * g 0 + δ = (η₁ + 2) * g 3 := by
            have : (η₁ + 2) * g 3 = η₁ * g 3 + 2 * g 3 := by ring
            omega
          have hw'0_pos : 1 ≤ w'₀ := by
            by_contra hz; have hw0 : w'₀ = 0 := by omega
            rw [hw0, zero_add, one_mul] at hrel2
            have hg1eq : g 1 = (η₁ + 2) * g 3 := by omega
            have hat := hS.gen_atom 1
            rcases hat.2.2 (g 3) (hS.gen_mem 3) ((η₁ + 1) * g 3) (H.nsmul_mem (hS.gen_mem 3) _)
              (by linarith only [hg1eq]) with hL | hR
            · have := hS.gen_pos 3; omega
            · have := Nat.mul_pos (show 0 < η₁ + 1 by omega) (hS.gen_pos 3); omega
          apply hm3_not_H
          refine ⟨(w'₀ - 1) * g 0 + 2 * g 1 + (minMult3 (gUp g) 1 - (η₁ + 2)) * g 3,
            H.add_mem (H.add_mem (H.nsmul_mem (hS.gen_mem 0) _) (H.nsmul_mem (hS.gen_mem 1) 2))
              (H.nsmul_mem (hS.gen_mem 3) _), ?_⟩
          have hmul : minMult3 (gUp g) 1 * g 3 = (η₁ + 2) * g 3 + (minMult3 (gUp g) 1 - (η₁ + 2)) * g 3 := by
            have : minMult3 (gUp g) 1 = (η₁ + 2) + (minMult3 (gUp g) 1 - (η₁ + 2)) := by omega
            conv_lhs => rw [this, add_mul]
          have hw' : (w'₀ + 1) * g 0 = (w'₀ - 1) * g 0 + 2 * g 0 := by
            have : w'₀ + 1 = (w'₀ - 1) + 2 := by omega
            conv_lhs => rw [this, add_mul]
          omega
      -- Subtract `(w'₀ + 1) g 0 = (j_lo - 1) g 2 + (η₁ + 1) g 3` from `(y₀ + 1) g 0 = (s'₀ + 1) g 1 + (v₀ + 1) g 3`!
      have hfinal : (s'₀ + 1) * g 1 = (y₀ - w'₀) * g 0 + (j_lo - 1) * g 2 + (η₁ - v₀) * g 3 := by
        have hZ : (((s'₀ + 1) * g 1 : ℕ) : ℤ) = (((y₀ - w'₀) * g 0 + (j_lo - 1) * g 2 + (η₁ - v₀) * g 3 : ℕ) : ℤ) := by
          have _c0 : ((y₀ - w'₀ : ℕ) : ℤ) = (y₀ : ℤ) - w'₀ := by omega
          have _c1 : ((j_lo - 1 : ℕ) : ℤ) = (j_lo : ℤ) - 1 := by omega
          have _c2 : ((η₁ - v₀ : ℕ) : ℤ) = (η₁ : ℤ) - v₀ := by omega
          have h1 : ((y₀ + 1 : ℕ) : ℤ) * g 0 = ((s'₀ + 1 : ℕ) : ℤ) * g 1 + ((v₀ + 1 : ℕ) : ℤ) * g 3 := by
            exact_mod_cast hy_rel
          have h2 : ((w'₀ + 1 : ℕ) : ℤ) * g 0 = (j_lo : ℤ) * g 2 + (η₁ : ℤ) * g 3 + δ := by
            exact_mod_cast hbot_rel
          push_cast at h1 h2 ⊢; simp only [_c0, _c1, _c2]
          linarith only [h1, h2, show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1]
        exact_mod_cast hZ
      by_cases hy1_pos : 1 ≤ y₁
      · -- `s'₀ + 1 ≤ bK`: substitute into `h_K = g 0 + bK g 1` -> `h_K - g 2 ∈ H`!
        have hK_no2 := (B0145_spec hS hhK).2.2.2.2.2.1
        apply hK_no2
        refine ⟨(1 + (y₀ - w'₀)) * g 0 + (bK - (s'₀ + 1)) * g 1 + (j_lo - 2) * g 2 + (η₁ - v₀) * g 3,
          by simpa only [zero_mul, add_zero, zero_add] using
            linComb_mem hS (1 + (y₀ - w'₀)) (bK - (s'₀ + 1)) (j_lo - 2) (η₁ - v₀) 0 0, ?_⟩
        have eK : 1 * g 0 + bK * g 1 = h₁ + (K - 1) * δ := by
          have hraw := hrepK_0.2.2; rw [haK] at hraw; exact hraw
        have hb' : bK * g 1 = (bK - (s'₀ + 1)) * g 1 + (s'₀ + 1) * g 1 := by
          have : bK = (bK - (s'₀ + 1)) + (s'₀ + 1) := by omega
          conv_lhs => rw [this, add_mul]
        have hj' : (j_lo - 1) * g 2 = (j_lo - 2) * g 2 + g 2 := by
          have : j_lo - 1 = (j_lo - 2) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have h0' : (1 + (y₀ - w'₀)) * g 0 = g 0 + (y₀ - w'₀) * g 0 := by ring
        omega
      · -- `y₁ = 0`: `s'₀ + 1 = bK + 1` -> `h_{K+1} - g 2 ∈ H`, contradicting upper Type-B!
        have hy1_0 : y₁ = 0 := by omega
        have hs_eq : s'₀ + 1 = bK + 1 := by omega
        rw [hs_eq, hK1_pure] at hfinal
        apply hno2_hK1
        refine ⟨(y₀ - w'₀) * g 0 + (j_lo - 2) * g 2 + (η₁ - v₀) * g 3,
          by simpa only [zero_mul, add_zero, zero_add] using
            linComb_mem hS (y₀ - w'₀) 0 (j_lo - 2) (η₁ - v₀) 0 0, ?_⟩
        have hj' : (j_lo - 1) * g 2 = (j_lo - 2) * g 2 + g 2 := by
          have : j_lo - 1 = (j_lo - 2) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega

set_option maxHeartbeats 600000 in
/-- `BB` Case 2B (jump-free, `b₁ = 1, 2 ≤ d₁, aK = 1, cK = 1`). -/
private theorem bb_jumpfree_b11_d1ge2_aK1_cK1 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (hK : 3 ≤ K)
    (hwalk : IsMaximalWalk (B0145 g) δ h₁ K)
    (hloB : lowerStopType H g δ h₁ 0 2 = StopType.B)
    (hhiB : upperStopType H g δ h₁ K 0 2 = StopType.B)
    (hjf : IsJumpFree g F δ h₁ K)
    {a₁ b₁ c₁ d₁ aK bK cK dK : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK)
    (hb1 : b₁ = 1) (hd12 : 2 ≤ d₁) (haK : aK = 1) (hcK : cK = 1) : False := by
  have hcont := hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  obtain ⟨x₁, γ₁, η₁, hx1, hrepX1⟩ := (B0145_reps hS hh1).2.2
  obtain ⟨xK, γK, ηK, hxK, hrepXK⟩ := (B0145_reps hS hhK).2.2
  obtain ⟨hshift_a, hshift_b, hshift_c, hshift_d⟩ :=
    walk_linear_shift hS hcont hrep1_0 hrep1_2 (K - 1) (by omega) aK bK cK dK hrepK_0 hrepK_2
  have ha1_eq : a₁ = K := by omega
  have hc1_eq : c₁ = K := by omega
  have hbK_eq : bK = K := by omega
  have hnoj : ∀ r₀, 0 < r₀ → r₀ ≤ K - 1 → ¬ HasXJumpAt g F δ h₁ K r₀ := fun r₀ _ _ hj => hjf ⟨r₀, hj⟩
  obtain ⟨hγ_lin, hη_lin⟩ := X_segment_linear hS hcont (r₁ := 0) (r₂ := K - 1) (by omega) (by omega) hnoj
    (by simpa using hx1) hrepX1 hxK hrepXK
  have h61 := lemma_6_1_6axis_proved hS (by omega) hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK
  obtain ⟨hno3_h0, hnc_h0, _⟩ := lower_stopB_spec hS hwalk hloB hrep1_0 hrep1_2
  obtain ⟨hno2_hK1, hnc_hK1, _⟩ := upper_stopB_spec hS hwalk hhiB hrepK_0 hrepK_2
  obtain ⟨hno1_h0, hv_all_bot, u'₀_init, v'₀_init, w'₀_init, _, hPbot_init, hv0'_init_le, hu0'_init_z⟩ :=
    ba_step1_v0_le_gamma1 hS hh1 hrep1_0 hrep1_2 hx1 hrepX1 hb1 hno3_h0 hnc_h0
  have hu0'_iz : u'₀_init = 0 := hu0'_init_z hd12
  have hPbot_init' : ![a₁, v'₀_init, w'₀_init] ∈ Z_DN g (F + δ) := by simpa [hu0'_iz] using hPbot_init
  -- Maximize `v'₀ ≤ γ₁` with `∃ w'₀, ![a₁, v'₀, w'₀] ∈ Z_DN g (F + δ)`
  classical
  let S_v := (Finset.range (γ₁ + 1)).filter (fun v => ∃ w, ![a₁, v, w] ∈ Z_DN g (F + δ))
  have hSv_ne : S_v.Nonempty := ⟨v'₀_init, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), ⟨w'₀_init, hPbot_init'⟩⟩⟩
  set v'₀ := S_v.max' hSv_ne
  have hv0'_mem := Finset.mem_filter.mp (Finset.max'_mem S_v hSv_ne)
  have hv0'_le : v'₀ ≤ γ₁ := by have := Finset.mem_range.mp hv0'_mem.1; omega
  obtain ⟨w'₀, hPbot⟩ := hv0'_mem.2
  have hv0'_max : ∀ v ≤ γ₁, (∃ w, ![a₁, v, w] ∈ Z_DN g (F + δ)) → v ≤ v'₀ := fun v hv hex =>
    Finset.le_max' S_v v (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hex⟩)
  set j_lo := γ₁ - v'₀
  obtain ⟨hδle, h0_eq0, h0_eq2, hh0_mem, _, _, _⟩ := B0145_h0_basics hS hh1 hrep1_0 hrep1_2
  have h0_pure : (a₁ + 1) * g 0 = h₁ - δ := by
    rw [hb1, Nat.sub_self, zero_mul, add_zero] at h0_eq0; exact h0_eq0
  obtain ⟨hK1_eq0, _, _, _, _, _⟩ := B0145_hK1_basics hS (by omega) hhK hrepK_0 hrepK_2
  have hK1_pure : (bK + 1) * g 1 = h₁ + K * δ := by
    rw [haK, Nat.sub_self, zero_mul, zero_add] at hK1_eq0; exact hK1_eq0
  have hs0 := g_step0 hS; have hs1 := g_step1 hS; have hs2 := g_step2 hS
  -- Every `Q ∈ Z_DN(F + δ)` satisfies `Q 0 ≤ a₁` (since `h_{-1} ∈ H`)
  have hDN_Q0_le : ∀ Q ∈ Z_DN g (F + δ), Q 0 ≤ a₁ := by
    intro Q hQZ; by_contra hgt
    have hI : ![a₁ + 1, 0, 0] ∈ I_DN H g δ := by
      refine ⟨(c₁ + 2) * g 4 + (d₁ - 2) * g 5, pair_lin_mem hS 4 5 _ _, ?_⟩
      simp only [W_DN, dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
      have hd' : (d₁ - 1) * g 5 = (d₁ - 2) * g 5 + g 5 := by
        have : d₁ - 1 = (d₁ - 2) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hc' : (c₁ + 2) * g 4 = (c₁ + 1) * g 4 + g 4 := by ring
      omega
    exact ((proposition_2_4_z3dual_proved hS).1.2 _).mp hI
      ⟨Q, hQZ, fun i => by fin_cases i <;> simp <;> omega⟩
  -- `m₃ g 3 + δ ∉ H` (from upper Type-B with `aK = 1`)
  have hm3_not_H : ¬ IntMem H ((minMult3 (gUp g) 1 * g 3 : ℕ) + (δ : ℤ)) := by
    intro hm
    obtain ⟨_, _, u₀, v₀, w₀, _, hPtop, hv0_le, hu0_z⟩ :=
      ab_step1_v0_le_etaK hS (by omega) hhK hrepK_0 hrepK_2 hxK hrepXK haK hno2_hK1 hnc_hK1
    have hD := (h61.2.2.1.2 0 (K - 1) (by omega) (by omega) hnoj x₁ γ₁ η₁ xK γK ηK
      (by simpa using hx1) hrepX1 hxK hrepXK).1
    obtain ⟨P, hPZ, hPle⟩ := hD
    have hv_gt : v₀ < P 1 := by have := hPle 1; simp at this; omega
    have hm3_le := up_corner_above_v0_gives_m3 hS (by omega) hhK hrepK_0 hrepK_2 haK hPtop hu0_z hPZ hv_gt
    have hI : ![0, minMult3 (gUp g) 1, 0] ∈ I_UP H g δ := by simpa [I_UP, W_UP, dot3, gUp] using hm
    exact ((proposition_2_4_z3dual_proved hS).1.1 _).mp hI
      ⟨P, hPZ, fun i => by fin_cases i <;> simp <;> omega⟩
  -- Prove `j_lo ≥ 3` and `w'₀ ≥ 1`
  have hYbot_eq : (v'₀ * g 2 + w'₀ * g 4 : ℤ) = F - ((h₁ : ℤ) - δ) + g 1 := by
    have h1 : (a₁ * g 0 + v'₀ * g 2 + w'₀ * g 4 : ℤ) = F + δ := by simpa [Z_DN, dot3, gDn] using hPbot
    have h0z : ((h₁ - δ : ℕ) : ℤ) = (h₁ : ℤ) - δ := by omega
    have h2 : ((a₁ + 1 : ℕ) : ℤ) * g 0 = (h₁ : ℤ) - δ := by rw [← h0z]; exact_mod_cast h0_pure
    push_cast at h2; linarith only [h1, h2, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0]
  have hw'_rel : (w'₀ + 1) * g 4 = j_lo * g 2 + η₁ * g 3 + δ := by
    have hX1z : (γ₁ : ℤ) * g 2 + (η₁ : ℤ) * g 3 = (x₁ : ℤ) := by exact_mod_cast hrepX1.2.2
    have hZ : (((w'₀ + 1) * g 4 : ℕ) : ℤ) = ((j_lo * g 2 + η₁ * g 3 + δ : ℕ) : ℤ) := by
      have _cj : (j_lo : ℤ) = (γ₁ : ℤ) - v'₀ := by omega
      unfold W05 at hx1; push_cast; rw [_cj]
      linarith only [hYbot_eq, hX1z, hx1, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
        show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2]
    exact_mod_cast hZ
  have hgUp_pos : ∀ i : Fin 3, 0 < gUp g i := fun i => by fin_cases i <;> exact hS.gen_pos _
  obtain ⟨_, r, hr1, hrrel⟩ := minMult3_spec (gUp g) hgUp_pos 1
  have hr_sum : 2 ≤ r 0 + r 2 := herzog_rel_sum_ge2_up hS ⟨hr1, hrrel⟩
  have hm3_bd : η₁ + min γ₁ (r 0 + r 2) + 1 ≤ minMult3 (gUp g) 1 :=
    h61.2.1.2.2.2.2.2.1 r ⟨hr1, hrrel⟩
  have hjlo_ge3 : 3 ≤ j_lo := by
    by_contra hlt
    have hj_cases : j_lo = 0 ∨ j_lo = 1 ∨ j_lo = 2 := by omega
    rcases hj_cases with hj0 | hj1 | hj2
    · rw [hj0, zero_mul, zero_add] at hw'_rel
      apply hm3_not_H
      refine ⟨(w'₀ + 1) * g 4 + (minMult3 (gUp g) 1 - η₁) * g 3, pair_lin_mem hS 4 3 _ _, ?_⟩
      have hmul : minMult3 (gUp g) 1 * g 3 = η₁ * g 3 + (minMult3 (gUp g) 1 - η₁) * g 3 := by
        have : minMult3 (gUp g) 1 = η₁ + (minMult3 (gUp g) 1 - η₁) := by omega
        conv_lhs => rw [this, add_mul]
      omega
    · rw [hj1, one_mul] at hw'_rel
      have hrel1 : (w'₀ + 1) * g 4 = (η₁ + 1) * g 3 := by
        have : (η₁ + 1) * g 3 = η₁ * g 3 + g 3 := by ring
        omega
      have hw'0_pos : 1 ≤ w'₀ := by
        by_contra hz; have hw0 : w'₀ = 0 := by omega
        rw [hw0, zero_add, one_mul] at hrel1
        by_cases hη0 : η₁ = 0
        · rw [hη0, zero_add, one_mul] at hrel1; exact absurd (hS.injective hrel1) (by decide)
        · have hat := hS.gen_atom 4
          rcases hat.2.2 (g 3) (hS.gen_mem 3) (η₁ * g 3) (H.nsmul_mem (hS.gen_mem 3) _)
            (by linarith only [hrel1]) with hL | hR
          · have := hS.gen_pos 3; omega
          · have := Nat.mul_pos (show 0 < η₁ by omega) (hS.gen_pos 3); omega
      apply hm3_not_H
      refine ⟨w'₀ * g 4 + g 5 + (minMult3 (gUp g) 1 - (η₁ + 1)) * g 3,
        H.add_mem (H.add_mem (H.nsmul_mem (hS.gen_mem 4) _) (hS.gen_mem 5))
          (H.nsmul_mem (hS.gen_mem 3) _), ?_⟩
      have hmul : minMult3 (gUp g) 1 * g 3 = (η₁ + 1) * g 3 + (minMult3 (gUp g) 1 - (η₁ + 1)) * g 3 := by
        have : minMult3 (gUp g) 1 = (η₁ + 1) + (minMult3 (gUp g) 1 - (η₁ + 1)) := by omega
        conv_lhs => rw [this, add_mul]
      have hw' : (w'₀ + 1) * g 4 = w'₀ * g 4 + g 4 := by ring
      omega
    · rw [hj2] at hw'_rel
      have hrel2 : (w'₀ + 1) * g 4 + δ = (η₁ + 2) * g 3 := by
        have : (η₁ + 2) * g 3 = η₁ * g 3 + 2 * g 3 := by ring
        omega
      have hw'0_pos : 1 ≤ w'₀ := by
        by_contra hz; have hw0 : w'₀ = 0 := by omega
        rw [hw0, zero_add, one_mul] at hrel2
        have hg5eq : g 5 = (η₁ + 2) * g 3 := by omega
        have hat := hS.gen_atom 5
        rcases hat.2.2 (g 3) (hS.gen_mem 3) ((η₁ + 1) * g 3) (H.nsmul_mem (hS.gen_mem 3) _)
          (by linarith only [hg5eq]) with hL | hR
        · have := hS.gen_pos 3; omega
        · have := Nat.mul_pos (show 0 < η₁ + 1 by omega) (hS.gen_pos 3); omega
      apply hm3_not_H
      refine ⟨(w'₀ - 1) * g 4 + 2 * g 5 + (minMult3 (gUp g) 1 - (η₁ + 2)) * g 3,
        H.add_mem (H.add_mem (H.nsmul_mem (hS.gen_mem 4) _) (H.nsmul_mem (hS.gen_mem 5) 2))
          (H.nsmul_mem (hS.gen_mem 3) _), ?_⟩
      have hmul : minMult3 (gUp g) 1 * g 3 = (η₁ + 2) * g 3 + (minMult3 (gUp g) 1 - (η₁ + 2)) * g 3 := by
        have : minMult3 (gUp g) 1 = (η₁ + 2) + (minMult3 (gUp g) 1 - (η₁ + 2)) := by omega
        conv_lhs => rw [this, add_mul]
      have hw' : (w'₀ + 1) * g 4 = (w'₀ - 1) * g 4 + 2 * g 4 := by
        have : w'₀ + 1 = (w'₀ - 1) + 2 := by omega
        conv_lhs => rw [this, add_mul]
      omega
  have hw'0_pos : 1 ≤ w'₀ := by
    by_contra hz; have hw0 : w'₀ = 0 := by omega
    rw [hw0, zero_add, one_mul] at hw'_rel
    have hg4_eq : g 4 = (j_lo - 1) * g 2 + (η₁ + 1) * g 3 := by
      have hj' : j_lo * g 2 = (j_lo - 1) * g 2 + g 2 := by
        have : j_lo = (j_lo - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hη' : (η₁ + 1) * g 3 = η₁ * g 3 + g 3 := by ring
      omega
    have hat := hS.gen_atom 4
    rcases hat.2.2 ((j_lo - 1) * g 2) (H.nsmul_mem (hS.gen_mem 2) _)
      ((η₁ + 1) * g 3) (H.nsmul_mem (hS.gen_mem 3) _) hg4_eq with hL | hR
    · have := Nat.mul_pos (show 0 < j_lo - 1 by omega) (hS.gen_pos 2); omega
    · have := Nat.mul_pos (show 0 < η₁ + 1 by omega) (hS.gen_pos 3); omega
  -- Construct `Z_lo := h₀ - g 1 + (v'₀ + 1) g 2 ∈ H`
  have hY_sub_not : ¬ IntMem H (F - (((h₁ : ℤ) - δ) - g 1 + ((v'₀ + 1 : ℕ) : ℤ) * g 2)) := by
    intro ⟨m, hmH, hmeq⟩
    have hm_no (j : Fin 3) : ¬ IntMem H ((m : ℤ) - g ⟨2 * j.val + 1, by omega⟩) := by
      intro ⟨w, hwH, hweq⟩
      have hst := hS.step j
      have hY_no_odd : ¬ IntMem H ((F - ((h₁ : ℤ) - δ) + g 1) - g ⟨2 * j.val + 1, by omega⟩) := by
        intro hm'
        apply (hS.symmetric _).mp hm'
        refine ⟨a₁ * g 0 + g ⟨2 * j.val, by omega⟩,
          H.add_mem (H.nsmul_mem (hS.gen_mem 0) a₁) (hS.gen_mem _), ?_⟩
        have ha' : (a₁ + 1) * g 0 = a₁ * g 0 + g 0 := by ring
        omega
      apply hY_no_odd
      refine ⟨w + (v'₀ + 1) * g 2, H.add_mem hwH (H.nsmul_mem (hS.gen_mem 2) _), by push_cast at hmeq ⊢; omega⟩
    obtain ⟨ym, hym⟩ := mem_S_DN_of_excludes_odd hS hmH (hm_no 0) (hm_no 1) (hm_no 2)
    have hQ' : ![a₁ + ym 0, v'₀ + 1 + ym 1, ym 2] ∈ Z_DN g (F + δ) := by
      change (dot3 ![a₁ + ym 0, v'₀ + 1 + ym 1, ym 2] (gDn g) : ℤ) = F + δ
      simp only [dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have h1 : (ym 0 * g 0 + ym 1 * g 2 + ym 2 * g 4 : ℤ) = m := by
        have : ym 0 * g 0 + ym 1 * g 2 + ym 2 * g 4 = m := by simpa [dot3, gDn] using hym
        exact_mod_cast this
      have h0z : ((h₁ - δ : ℕ) : ℤ) = (h₁ : ℤ) - δ := by omega
      have h2 : ((a₁ + 1 : ℕ) : ℤ) * g 0 = (h₁ : ℤ) - δ := by rw [← h0z]; exact_mod_cast h0_pure
      push_cast at hmeq h2 ⊢; linarith only [h1, h2, hmeq, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0]
    have hym0 : ym 0 = 0 := by have := hDN_Q0_le _ hQ'; simp at this; omega
    have hY_alt : (ym 0 * g 0 + (v'₀ + 1 + ym 1) * g 2 + ym 2 * g 4 : ℤ) =
        F - ((h₁ : ℤ) - δ) + g 1 := by
      have h1 : (ym 0 * g 0 + ym 1 * g 2 + ym 2 * g 4 : ℤ) = m := by
        have : ym 0 * g 0 + ym 1 * g 2 + ym 2 * g 4 = m := by simpa [dot3, gDn] using hym
        exact_mod_cast this
      push_cast at hmeq ⊢; linarith only [h1, hmeq]
    have hv'_le : v'₀ + 1 + ym 1 ≤ γ₁ := hv_all_bot (ym 0) (v'₀ + 1 + ym 1) (ym 2) hY_alt
    have hv'_le_v0 := hv0'_max (v'₀ + 1 + ym 1) hv'_le ⟨ym 2, by simpa [hym0] using hQ'⟩
    omega
  obtain ⟨Zlo, hZloH, hZlo_eq⟩ := hS.symmetric.complement_of_gap hY_sub_not
  have hZlo_val : (Zlo : ℤ) = ((h₁ : ℤ) - δ) - g 1 + ((v'₀ + 1 : ℕ) : ℤ) * g 2 := by linarith only [hZlo_eq]
  have hZlo_F : (Zlo : ℤ) + ((j_lo - 1 : ℕ) : ℤ) * g 2 + η₁ * g 3 = F + g 4 - δ := by
    have hX1z : (γ₁ : ℤ) * g 2 + (η₁ : ℤ) * g 3 = (x₁ : ℤ) := by exact_mod_cast hrepX1.2.2
    have _cj : ((j_lo - 1 : ℕ) : ℤ) = (γ₁ : ℤ) - v'₀ - 1 := by omega
    unfold W05 at hx1; push_cast at hZlo_val ⊢; rw [_cj]
    linarith only [hZlo_val, hX1z, hx1, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
      show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2]
  -- `Zlo` excludes `g 2, g 3, g 4, g 5`, so `Zlo = y₀ g 0 + y₁ g 1`
  have hZlo_no : ∀ j : Fin 6, j ∉ matchedPairK (k := 3) 0 → ¬ IntMem H ((Zlo : ℤ) - g j) := by
    intro j hj hm
    have hjc : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
      fin_cases j <;> simp [matchedPair, matchedPairK] at hj ⊢
    rcases hjc with rfl | rfl | rfl | rfl
    · apply (hS.symmetric _).mp hm
      refine ⟨w'₀ * g 4, H.nsmul_mem (hS.gen_mem 4) _, ?_⟩
      push_cast at hZlo_val ⊢; linarith only [hZlo_val, hYbot_eq]
    · apply (hS.symmetric _).mp hm
      refine ⟨(w'₀ - 1) * g 4 + g 5, H.add_mem (H.nsmul_mem (hS.gen_mem 4) _) (hS.gen_mem 5), ?_⟩
      have hw' : w'₀ * g 4 = (w'₀ - 1) * g 4 + g 4 := by
        have : w'₀ = (w'₀ - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      push_cast at hZlo_val ⊢
      linarith only [hZlo_val, hYbot_eq, show (w'₀ : ℤ) * g 4 = ((w'₀ - 1 : ℕ) : ℤ) * g 4 + g 4 by exact_mod_cast hw',
        show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1, show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2]
    · obtain ⟨w, hwH, hweq⟩ := hm
      apply hS.symmetric.greatest_gap.1
      refine ⟨w + (j_lo - 2) * g 2 + (η₁ + 1) * g 3,
        by rw [add_assoc]; exact H.add_mem hwH (pair_lin_mem hS 2 3 _ _), ?_⟩
      have _c1 : ((j_lo - 1 : ℕ) : ℤ) = ((j_lo - 2 : ℕ) : ℤ) + 1 := by omega
      push_cast; rw [_c1] at hZlo_F
      linarith only [hZlo_F, hweq, show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1]
    · obtain ⟨w, hwH, hweq⟩ := hm
      apply hS.symmetric.greatest_gap.1
      refine ⟨w + (j_lo - 3) * g 2 + (η₁ + 2) * g 3,
        by rw [add_assoc]; exact H.add_mem hwH (pair_lin_mem hS 2 3 _ _), ?_⟩
      have _c1 : ((j_lo - 1 : ℕ) : ℤ) = ((j_lo - 3 : ℕ) : ℤ) + 2 := by omega
      push_cast; rw [_c1] at hZlo_F
      linarith only [hZlo_F, hweq, show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1,
        show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2]
  obtain ⟨y₀, y₁, hy_eq⟩ := (mem_pairSubmonoid_iff (k := 3) g 0).mp
    (mem_pairSubmonoid_of_excludes_outside (k := 3) hS 0 hZloH hZlo_no)
  change y₀ * g 0 + y₁ * g 1 = Zlo at hy_eq
  have hy0_le : y₀ ≤ a₁ := by
    by_contra hgt
    have hX1_no1 := (X_excludes_outside hS hh1 hx1).2.1
    apply hX1_no1
    refine ⟨(y₀ - (a₁ + 1)) * g 0 + y₁ * g 1 + (γ₁ - (v'₀ + 1)) * g 2 + η₁ * g 3,
      by simpa only [zero_mul, add_zero, zero_add] using
        linComb_mem hS (y₀ - (a₁ + 1)) y₁ (γ₁ - (v'₀ + 1)) η₁ 0 0, ?_⟩
    have eX1 : γ₁ * g 2 + η₁ * g 3 = x₁ := hrepX1.2.2
    have hγ' : γ₁ * g 2 = (γ₁ - (v'₀ + 1)) * g 2 + (v'₀ + 1) * g 2 := by
      have : γ₁ = (γ₁ - (v'₀ + 1)) + (v'₀ + 1) := by omega
      conv_lhs => rw [this, add_mul]
    have hy0' : y₀ * g 0 = (a₁ + 1) * g 0 + (y₀ - (a₁ + 1)) * g 0 := by
      have : y₀ = (a₁ + 1) + (y₀ - (a₁ + 1)) := by omega
      conv_lhs => rw [this, add_mul]
    have hZlo_nat : (a₁ + 1) * g 0 + (v'₀ + 1) * g 2 = y₀ * g 0 + y₁ * g 1 + g 1 := by omega
    omega
  set s₀ := a₁ - y₀
  have hy_rel : (y₁ + 1) * g 1 = (s₀ + 1) * g 0 + (v'₀ + 1) * g 2 := by
    have ha' : (a₁ + 1) * g 0 = y₀ * g 0 + (s₀ + 1) * g 0 := by
      have : a₁ + 1 = y₀ + (s₀ + 1) := by omega
      conv_lhs => rw [this, add_mul]
    have hy1' : (y₁ + 1) * g 1 = y₁ * g 1 + g 1 := by ring
    omega
  -- Three-way knockout on `y₁`:
  by_cases hy1_lt : y₁ < K
  · -- `y₁ ≤ K - 1`: `h_{y₁ + 1} = (K - y₁) g 0 + (y₁ + 1) g 1` has `g 2`!
    have hhr := hcont.2 y₁ hy1_lt
    have hr_no2 := (B0145_spec hS hhr).2.2.2.2.2.1
    apply hr_no2
    refine ⟨(K - y₁ + (s₀ + 1)) * g 0 + v'₀ * g 2, pair_lin_mem hS 0 2 _ _, ?_⟩
    have e1 : K * g 0 + 1 * g 1 = h₁ := by rw [← ha1_eq, ← hb1]; exact hrep1_0.2.2
    have hK' : K * g 0 = (K - y₁) * g 0 + y₁ * g 0 := by
      have : K = (K - y₁) + y₁ := by omega
      conv_lhs => rw [this, add_mul]
    have hy1_step : y₁ * g 0 + y₁ * δ = y₁ * g 1 := by rw [hs0, mul_add]
    have hy1' : (y₁ + 1) * g 1 = y₁ * g 1 + g 1 := by ring
    have hv' : (v'₀ + 1) * g 2 = v'₀ * g 2 + g 2 := by ring
    have h0' : (K - y₁ + (s₀ + 1)) * g 0 = (K - y₁) * g 0 + (s₀ + 1) * g 0 := add_mul _ _ _
    omega
  · by_cases hy1_eqK : y₁ = K
    · -- `y₁ = K`: `h_{K+1} = (K + 1) g 1 = (s₀ + 1) g 0 + (v'₀ + 1) g 2` -> `h_{K+1} - g 2 ∈ H`!
      apply hno2_hK1
      refine ⟨(s₀ + 1) * g 0 + v'₀ * g 2, pair_lin_mem hS 0 2 _ _, ?_⟩
      rw [hy1_eqK, ← hbK_eq, hK1_pure] at hy_rel
      have hv' : (v'₀ + 1) * g 2 = v'₀ * g 2 + g 2 := by ring
      omega
    · -- `y₁ ≥ K + 1 ≥ s₀ + 1`: `F ∈ H` since `s₀ + 1 ≤ K + 1 ≤ (c₁ - 1) + (j_lo - 1)`!
      have hy1_ge : s₀ + 1 ≤ y₁ := by omega
      have hle : s₀ + 1 ≤ (c₁ - 1) + (j_lo - 1) := by omega
      set k4 := min (s₀ + 1) (c₁ - 1)
      set k2 := (s₀ + 1) - k4
      have hk4 : k4 ≤ c₁ - 1 := by omega
      have hk2 : k2 ≤ j_lo - 1 := by omega
      have hksum : k4 + k2 = s₀ + 1 := by omega
      apply hS.symmetric.greatest_gap.1
      refine ⟨(y₁ - (s₀ + 1)) * g 1 + (j_lo - 1 - k2) * g 2 + (η₁ + k2) * g 3 +
          (c₁ - 1 - k4) * g 4 + (d₁ + k4) * g 5,
        by simpa only [zero_mul, zero_add] using
          linComb_mem hS 0 (y₁ - (s₀ + 1)) (j_lo - 1 - k2) (η₁ + k2) (c₁ - 1 - k4) (d₁ + k4), ?_⟩
      have h10z : (a₁ : ℤ) * g 0 + g 1 = (h₁ : ℤ) := by
        have : a₁ * g 0 + 1 * g 1 = h₁ := by rw [← hb1]; exact hrep1_0.2.2
        exact_mod_cast (show a₁ * g 0 + g 1 = h₁ by linarith only [this])
      have h12z : (c₁ : ℤ) * g 4 + (d₁ : ℤ) * g 5 = (h₁ : ℤ) := by exact_mod_cast hrep1_2.2.2
      have hyz : (y₀ : ℤ) * g 0 + (y₁ : ℤ) * g 1 = (Zlo : ℤ) := by exact_mod_cast hy_eq
      have _c0 : ((y₁ - (s₀ + 1) : ℕ) : ℤ) = (y₁ : ℤ) - (s₀ : ℤ) - 1 := by omega
      have _c1 : ((j_lo - 1 - k2 : ℕ) : ℤ) = ((j_lo - 1 : ℕ) : ℤ) - k2 := by omega
      have _c2 : ((c₁ - 1 - k4 : ℕ) : ℤ) = (c₁ : ℤ) - 1 - k4 := by omega
      have _cs : (s₀ : ℤ) = (a₁ : ℤ) - y₀ := by omega
      have _ck : (k2 : ℤ) = (a₁ : ℤ) - y₀ + 1 - k4 := by omega
      have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
      have hs1z : (g 3 : ℤ) = g 2 + δ := by exact_mod_cast hs1
      have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
      push_cast; simp only [_c0, _c1, _c2, _cs, _ck]
      simp only [hs0z, hs1z, hs2z] at h10z h12z hyz hZlo_F ⊢
      ring_nf at h10z h12z hyz hZlo_F ⊢
      linarith only [h10z, h12z, hyz, hZlo_F]

/-- Proposition 6.5 (`prop:bb_sharp`, universal upper bound): every `BB`
maximal two-pair walk in `B0145 g` satisfies `K ≤ 2`. -/
theorem proposition_6_5_bb_sharp_upper {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (hwalk : IsMaximalWalk (B0145 g) δ h₁ K)
    (hloB : lowerStopType H g δ h₁ 0 2 = StopType.B)
    (hhiB : upperStopType H g δ h₁ K 0 2 = StopType.B) :
    K ≤ 2 := by
  by_contra hK3
  have hK : 3 ≤ K := by omega
  have hcont := hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  obtain ⟨a₁, b₁, hrep1_0, ha1, hb1_pos⟩ := (B0145_reps hS hh1).1
  obtain ⟨c₁, d₁, hrep1_2, hc1, hd1_pos⟩ := (B0145_reps hS hh1).2.1
  obtain ⟨aK, bK, hrepK_0, haK_pos, hbK⟩ := (B0145_reps hS hhK).1
  obtain ⟨cK, dK, hrepK_2, hcK_pos, hdK⟩ := (B0145_reps hS hhK).2.1
  obtain ⟨hshift_a, hshift_b, hshift_c, hshift_d⟩ :=
    walk_linear_shift hS hcont hrep1_0 hrep1_2 (K - 1) (by omega) aK bK cK dK hrepK_0 hrepK_2
  obtain ⟨_, _, hb1_or_d1⟩ := lower_stopB_spec hS hwalk hloB hrep1_0 hrep1_2
  obtain ⟨_, _, haK_or_cK⟩ := upper_stopB_spec hS hwalk hhiB hrepK_0 hrepK_2
  -- Cannot have all four `b₁ = d₁ = aK = cK = 1` (`(K+1) g 0 = (K+1) g 4`)
  have hnot_all4 : ¬ (b₁ = 1 ∧ d₁ = 1 ∧ aK = 1 ∧ cK = 1) := by
    rintro ⟨hb1, hd1, haK, hcK⟩
    obtain ⟨_, h0_eq0, h0_eq2, _, _, _, _⟩ := B0145_h0_basics hS hh1 hrep1_0 hrep1_2
    rw [hb1, Nat.sub_self, zero_mul, add_zero] at h0_eq0
    rw [hd1, Nat.sub_self, zero_mul, add_zero] at h0_eq2
    have hmul : (K + 1) * g 0 = (K + 1) * g 4 := by
      have ha1K : a₁ = K := by omega
      have hc1K : c₁ = K := by omega
      rw [ha1K] at h0_eq0; rw [hc1K] at h0_eq2; omega
    have hg04 : g 0 = g 4 := Nat.eq_of_mul_eq_mul_left (by omega) hmul
    exact absurd (hS.injective hg04) (by decide)
  -- Swap02 helper package
  let g' := g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false
  have hS' := sixConstantStep_swap02 hS
  have hwalk' := maximalWalk_swap02 hS hwalk
  have hloB' : lowerStopType H g' δ h₁ 0 2 = StopType.B := by rw [lowerStopType_swap02]; exact hloB
  have hhiB' : upperStopType H g' δ h₁ K 0 2 = StopType.B := by rw [upperStopType_swap02]; exact hhiB
  have hrep1_0' : IsUnwrappedRep6 g' 0 h₁ c₁ d₁ :=
    ⟨by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_2.1,
     by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_2.2.1,
     by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_2.2.2⟩
  have hrep1_2' : IsUnwrappedRep6 g' 2 h₁ a₁ b₁ :=
    ⟨by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_0.1,
     by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_0.2.1,
     by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrep1_0.2.2⟩
  have hrepK_0' : IsUnwrappedRep6 g' 0 (h₁ + (K - 1) * δ) cK dK :=
    ⟨by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepK_2.1,
     by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepK_2.2.1,
     by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepK_2.2.2⟩
  have hrepK_2' : IsUnwrappedRep6 g' 2 (h₁ + (K - 1) * δ) aK bK :=
    ⟨by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepK_0.1,
     by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepK_0.2.1,
     by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepK_0.2.2⟩
  by_cases hXjump : HasXJump g F δ h₁ K
  · -- Case 1: Walk has an `X`-jump at `r₀`
    obtain ⟨r₀, hj⟩ := hXjump
    have hj' : HasXJumpAt g' F δ h₁ K r₀ := (hasXJumpAt_swap02 hS).mpr hj
    have hK1_le2 : r₀ ≤ 2 := by
      rcases hb1_or_d1 with hb1 | hd1
      · exact bb_jump_K1_le2 hS hK hwalk hloB hj hrep1_0 hrep1_2 hb1
      · exact bb_jump_K1_le2 hS' hK hwalk' hloB' hj' hrep1_0' hrep1_2' hd1
    have hK2_le2 : K - r₀ ≤ 2 := by
      rcases haK_or_cK with haK | hcK
      · exact bb_jump_K2_le2 hS hK hwalk hhiB hj hrepK_0 hrepK_2 haK
      · exact bb_jump_K2_le2 hS' hK hwalk' hhiB' hj' hrepK_0' hrepK_2' hcK
    have hor : K - r₀ = 2 ∨ r₀ = 2 := by
      have := hj.1; have := hj.2.1; omega
    rcases hor with hK2_2 | hK1_2
    · rcases haK_or_cK with haK | hcK
      · exact bb_jump_K2_eq2_contra hS hK hwalk hhiB hj hK2_2 hrepK_0 hrepK_2 haK
      · exact bb_jump_K2_eq2_contra hS' hK hwalk' hhiB' hj' hK2_2 hrepK_0' hrepK_2' hcK
    · rcases hb1_or_d1 with hb1 | hd1
      · exact bb_jump_K1_eq2_contra hS hK hwalk hloB hj hK1_2 hrep1_0 hrep1_2 hb1
      · exact bb_jump_K1_eq2_contra hS' hK hwalk' hloB' hj' hK1_2 hrep1_0' hrep1_2' hd1
  · -- Case 2: Walk is `X`-jump-free
    have hjf : IsJumpFree g F δ h₁ K := hXjump
    have hjf' : IsJumpFree g' F δ h₁ K := fun ⟨r₀, hr₀⟩ => hjf ⟨r₀, (hasXJumpAt_swap02 hS).mp hr₀⟩
    by_cases htop1 : aK = 1 ∧ 2 ≤ cK
    · exact bb_jumpfree_aK1_cKge2 hS hK hwalk hloB hhiB hjf hrep1_0 hrep1_2 hrepK_0 hrepK_2 htop1.1 htop1.2
    · by_cases htop2 : cK = 1 ∧ 2 ≤ aK
      · exact bb_jumpfree_aK1_cKge2 hS' hK hwalk' hloB' hhiB' hjf' hrep1_0' hrep1_2' hrepK_0' hrepK_2' htop2.1 htop2.2
      · have haK1 : aK = 1 := by omega
        have hcK1 : cK = 1 := by omega
        rcases hb1_or_d1 with hb1 | hd1
        · have hd12 : 2 ≤ d₁ := by omega
          exact bb_jumpfree_b11_d1ge2_aK1_cK1 hS hK hwalk hloB hhiB hjf
            hrep1_0 hrep1_2 hrepK_0 hrepK_2 hb1 hd12 haK1 hcK1
        · by_cases hb1 : b₁ = 1
          · exact hnot_all4 ⟨hb1, hd1, haK1, hcK1⟩
          · have hb12 : 2 ≤ b₁ := by omega
            exact bb_jumpfree_b11_d1ge2_aK1_cK1 hS' hK hwalk' hloB' hhiB' hjf'
              hrep1_0' hrep1_2' hrepK_0' hrepK_2' hd1 hb12 hcK1 haK1

/-- Lemma 6.1 (`lem:6axis`): Part (3) holds unconditionally via jump-free Corollary 2.3,
and Part (2) includes the explicit consequences `m₃ ≥ η₁ + 2` (for `γ₁ ≥ 1`) and
`m₃ ≥ η₁ + 3` (for `γ₁ ≥ 2`). -/
theorem lemma_6_1_6axis_full_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h₁ K : ℕ} (hK : 2 ≤ K)
    (hwalk : IsContiguousWalk (B0145 g) δ h₁ K)
    {a₁ b₁ c₁ d₁ aK bK cK dK x₁ γ₁ η₁ xK γK ηK : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁)
    (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK)
    (hx1 : (x₁ : ℤ) = W05 g F h₁) (hrepX1 : IsUnwrappedRep6 g 1 x₁ γ₁ η₁)
    (hxK : (xK : ℤ) = W05 g F (h₁ + (K - 1) * δ)) (hrepXK : IsUnwrappedRep6 g 1 xK γK ηK) :
    (K + 1 ≤ cHi6 g 0 ∧ K + 1 ≤ cHi6 g 1 ∧ K + 1 ≤ cHi6 g 2) ∧
    (bK + 1 ≤ minMult3 (gUp g) 0 ∧ dK + 1 ≤ minMult3 (gUp g) 2 ∧
     a₁ + 1 ≤ minMult3 (gDn g) 0 ∧ c₁ + 1 ≤ minMult3 (gDn g) 2 ∧
     η₁ + 1 ≤ minMult3 (gUp g) 1 ∧
     (∀ r : Fin 3 → ℕ, IsHerzogRel3 (gUp g) 1 r →
       η₁ + min γ₁ (r 0 + r 2) + 1 ≤ minMult3 (gUp g) 1) ∧
     (1 ≤ γ₁ → η₁ + 2 ≤ minMult3 (gUp g) 1) ∧
     (2 ≤ γ₁ → η₁ + 3 ≤ minMult3 (gUp g) 1) ∧
     (∀ r' : Fin 3 → ℕ, IsHerzogRel3 (gDn g) 1 r' →
       γK + min ηK (r' 0 + r' 2) + 1 ≤ minMult3 (gDn g) 1)) ∧
    (![bK - 1, 0, 0] ∈ D_UP g F δ ∧ ![0, η₁ - 1, 0] ∈ D_UP g F δ ∧ ![0, 0, dK - 1] ∈ D_UP g F δ ∧
     ![a₁ - 1, 0, 0] ∈ D_DN g F δ ∧ ![0, γK - 1, 0] ∈ D_DN g F δ ∧ ![0, 0, c₁ - 1] ∈ D_DN g F δ) ∧
    (∀ r : ℕ, r < K →
      ∀ cr dr xr γr ηr A B C : ℕ,
        IsUnwrappedRep6 g 2 (h₁ + r * δ) cr dr →
        (xr : ℤ) = W05 g F (h₁ + r * δ) → IsUnwrappedRep6 g 1 xr γr ηr →
        1 ≤ A → A * g 1 = B * g 3 + C * g 5 →
        ¬ (B ≤ ηr ∧ C ≤ dr) ∧ ¬ (B = ηr + 1 ∧ C + 1 ≤ dr ∧ 1 ≤ γr)) := by
  have h61 := lemma_6_1_6axis_proved hS hK hwalk hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK
  have hjf : IsJumpFree g F δ h₁ K := (corollary_2_3_nowrap_x_full_proved hS).2.2.1 h₁ K hwalk |>.1
  have hmid := h61.2.2.1.2 0 (K - 1) (by omega) (by omega)
    (fun r₀ _ _ hj => hjf ⟨r₀, hj⟩) x₁ γ₁ η₁ xK γK ηK (by simpa using hx1) hrepX1 hxK hrepXK
  have hgUp_pos : ∀ i : Fin 3, 0 < gUp g i := fun i => by fin_cases i <;> exact hS.gen_pos _
  obtain ⟨_, r3, hr3⟩ := minMult3_spec (gUp g) hgUp_pos 1
  have hr3_ge2 : 2 ≤ r3 0 + r3 2 := herzog_rel_sum_ge2_up hS hr3
  have hm3_min := h61.2.1.2.2.2.2.2.1 r3 hr3
  refine ⟨h61.1,
    ⟨h61.2.1.1, h61.2.1.2.1, h61.2.1.2.2.1, h61.2.1.2.2.2.1, h61.2.1.2.2.2.2.1,
     h61.2.1.2.2.2.2.2.1,
     fun hγ1 => by omega,
     fun hγ2 => by omega,
     h61.2.1.2.2.2.2.2.2⟩,
    ⟨h61.2.2.1.1.1, hmid.1, h61.2.2.1.1.2.1, h61.2.2.1.1.2.2.1, hmid.2, h61.2.2.1.1.2.2.2⟩,
    h61.2.2.2⟩

/-- Lemma 6.3 (`lem:bot_compare`): Corner comparison at a lower Type-B stop (`b₁ = 1`)
and symmetrically at an upper Type-B stop (`cK = 1`), holding for every `S_DN`/`S_UP`
representation of `Y_bot`/`Y_top`. -/
theorem lemma_6_3_bot_compare_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h₁ K : ℕ} (hK : 2 ≤ K)
    (hwalk : IsMaximalWalk (B0145 g) δ h₁ K)
    {a₁ b₁ c₁ d₁ aK bK cK dK x₁ γ₁ η₁ xK γK ηK : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK)
    (hx1 : (x₁ : ℤ) = W05 g F h₁) (hrepX1 : IsUnwrappedRep6 g 1 x₁ γ₁ η₁)
    (hxK : (xK : ℤ) = W05 g F (h₁ + (K - 1) * δ)) (hrepXK : IsUnwrappedRep6 g 1 xK γK ηK) :
    (lowerStopType H g δ h₁ 0 2 = StopType.B → b₁ = 1 →
      (∃ u'₀ v'₀ w'₀ : ℕ,
        ((u'₀ * g 0 + v'₀ * g 2 + w'₀ * g 4 : ℕ) : ℤ) = F - ((h₁ : ℤ) - (δ : ℤ)) + (g 1 : ℤ)) ∧
      (∀ u'₀ v'₀ w'₀ : ℕ,
        ((u'₀ * g 0 + v'₀ * g 2 + w'₀ * g 4 : ℕ) : ℤ) = F - ((h₁ : ℤ) - (δ : ℤ)) + (g 1 : ℤ) →
        (2 ≤ d₁ → u'₀ = 0) ∧
        ![a₁ + u'₀, v'₀, w'₀] ∈ Z_DN g (F + δ) ∧
        ((u'₀ * g 0 + v'₀ * g 2 + w'₀ * g 4 + g 4 : ℕ) : ℤ) = (x₁ : ℤ) + (δ : ℤ) ∧
        v'₀ ≤ γ₁ ∧
        ∀ Q ∈ Z_DN g (F + δ), v'₀ < Q 1 →
          minMult3 (gDn g) 1 ≤ Q 1 - v'₀ ∧
          ¬ IntMem H ((minMult3 (gDn g) 1 * g 2 : ℕ) - (δ : ℤ)))) ∧
    (upperStopType H g δ h₁ K 0 2 = StopType.B → cK = 1 →
      (∃ u₀ v₀ w₀ : ℕ,
        ((u₀ * g 1 + v₀ * g 3 + w₀ * g 5 : ℕ) : ℤ) = F - ((h₁ + K * δ : ℕ) : ℤ) + (g 4 : ℤ)) ∧
      (∀ u₀ v₀ w₀ : ℕ,
        ((u₀ * g 1 + v₀ * g 3 + w₀ * g 5 : ℕ) : ℤ) = F - ((h₁ + K * δ : ℕ) : ℤ) + (g 4 : ℤ) →
        (2 ≤ aK → w₀ = 0) ∧
        ![u₀, v₀, dK + w₀] ∈ Z_UP g (F - δ) ∧
        ((u₀ * g 1 + v₀ * g 3 + w₀ * g 5 + g 1 : ℕ) : ℤ) = (xK : ℤ) - (δ : ℤ) ∧
        v₀ ≤ ηK ∧
        ∀ P ∈ Z_UP g (F - δ), v₀ < P 1 →
          minMult3 (gUp g) 1 ≤ P 1 - v₀ ∧
          minMult3 (gUp g) 1 * g 3 + δ ∉ H)) := by
  have hs0 : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hS.step 0
  have hs2 : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hS.step 2
  have hh1 : h₁ ∈ B0145 g := by simpa using hwalk.1.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hwalk.1.2 (K - 1) (by omega)
  constructor
  · intro hloB hb1
    have hnoA : ¬ IsLowerStopA H g δ h₁ 1 := by
      unfold lowerStopType at hloB; have ha : absentPair 0 2 = 1 := by decide
      rw [ha] at hloB; by_contra hA; simp [hA] at hloB
    have hnoC : ¬ IsLowerStopC H g δ h₁ 0 2 1 := by
      unfold lowerStopType at hloB; have ha : absentPair 0 2 = 1 := by decide
      rw [ha] at hloB; by_contra hC; simp [hnoA, hC] at hloB
    have hno3 : ¬ IntMem H ((h₁ : ℤ) - δ - g 3) := by simpa [IsLowerStopA] using hnoA
    have hnc0 : ∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair 2, ¬ IntMem H ((h₁ : ℤ) - δ - g u - g v) := by
      intro u hu v hv hm; exact hnoC ⟨hnoA, u, hu, v, hv, hm⟩
    obtain ⟨_, hv_all, u0, v0, w0, heq0, _, _, _⟩ :=
      ba_step1_v0_le_gamma1 hS hh1 hrep1_0 hrep1_2 hx1 hrepX1 hb1 hno3 hnc0
    refine ⟨⟨u0, v0, w0, by exact_mod_cast heq0⟩, fun u'₀ v'₀ w'₀ heq => ?_⟩
    have heq' : (u'₀ * g 0 + v'₀ * g 2 + w'₀ * g 4 : ℤ) = F - ((h₁ : ℤ) - δ) + g 1 := by exact_mod_cast heq
    have hu0_zero : 2 ≤ d₁ → u'₀ = 0 := by
      intro hd2
      by_contra hne
      have hu_pos : 1 ≤ u'₀ := by omega
      have hhm1 : IntMem H ((h₁ : ℤ) - 2 * δ) := by
        refine ⟨(c₁ + 2) * g 4 + (d₁ - 2) * g 5,
          H.add_mem (H.nsmul_mem (hS.gen_mem 4) _) (H.nsmul_mem (hS.gen_mem 5) _), ?_⟩
        have e2 : (c₁ : ℤ) * g 4 + d₁ * g 5 = h₁ := by exact_mod_cast hrep1_2.2.2
        have _cd : ((d₁ - 2 : ℕ) : ℤ) = (d₁ : ℤ) - 2 := by omega
        push_cast; rw [_cd]; linarith only [e2, hs2]
      have hsym := (hS.symmetric _).mp hhm1
      apply hsym
      refine ⟨(u'₀ - 1) * g 0 + v'₀ * g 2 + w'₀ * g 4,
        H.add_mem (H.add_mem (H.nsmul_mem (hS.gen_mem 0) _) (H.nsmul_mem (hS.gen_mem 2) _))
          (H.nsmul_mem (hS.gen_mem 4) _), ?_⟩
      have _cu : ((u'₀ - 1 : ℕ) : ℤ) = (u'₀ : ℤ) - 1 := by omega
      push_cast; rw [_cu]; linarith only [heq', hs0]
    have hPbot : ![a₁ + u'₀, v'₀, w'₀] ∈ Z_DN g (F + δ) := by
      change (((a₁ + u'₀) * g 0 + v'₀ * g 2 + w'₀ * g 4 : ℕ) : ℤ) = F + δ
      have e0 : (a₁ : ℤ) * g 0 + g 1 = h₁ := by
        have := hrep1_0.2.2; rw [hb1, one_mul] at this; exact_mod_cast this
      push_cast; linarith only [e0, heq', hs0]
    have hX1eq : ((u'₀ * g 0 + v'₀ * g 2 + w'₀ * g 4 + g 4 : ℕ) : ℤ) = (x₁ : ℤ) + (δ : ℤ) := by
      simp only [W05] at hx1; push_cast; linarith only [heq', hx1, hs0, hs2]
    have hv_le : v'₀ ≤ γ₁ := hv_all u'₀ v'₀ w'₀ heq'
    refine ⟨hu0_zero, hPbot, hX1eq, hv_le, fun Q hQ hv_gt => ?_⟩
    have hm2' := dn_corner_above_v0_gives_m2' hS hh1 hrep1_0 hrep1_2 hb1 hPbot hu0_zero hQ hv_gt
    refine ⟨hm2', ?_⟩
    have hmemD : ![0, minMult3 (gDn g) 1, 0] ∈ D_DN g F δ := by
      refine ⟨Q, hQ, fun t => ?_⟩
      fin_cases t <;> simp <;> omega
    have hnotI : ![0, minMult3 (gDn g) 1, 0] ∉ I_DN H g δ :=
      fun hI => ((proposition_2_4_z3dual_proved hS).1.2 _).mp hI hmemD
    simpa [I_DN, W_DN, dot3, gDn, Fin.sum_univ_three] using hnotI
  · intro hhiB hcK
    -- Swap pairs `{0, 1} ↔ {4, 5}` so `cK = 1` becomes `aK' = 1`!
    let g' := g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false
    have hS' : SixConstantStep H g' F δ := sixConstantStep_swap02 hS
    have hwalk' : IsMaximalWalk (B0145 g') δ h₁ K := maximalWalk_swap02 hS hwalk
    have hhiB' : upperStopType H g' δ h₁ K 0 2 = StopType.B := by rw [upperStopType_swap02]; exact hhiB
    have hhK' : h₁ + (K - 1) * δ ∈ B0145 g' := hwalk'.1.2 (K - 1) (by omega)
    have hrepK_0' : IsUnwrappedRep6 g' 0 (h₁ + (K - 1) * δ) cK dK :=
      ⟨by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepK_2.1,
       by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepK_2.2.1,
       by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepK_2.2.2⟩
    have hrepK_2' : IsUnwrappedRep6 g' 2 (h₁ + (K - 1) * δ) aK bK :=
      ⟨by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepK_0.1,
       by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepK_0.2.1,
       by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepK_0.2.2⟩
    have hxK' : (xK : ℤ) = W05 g' F (h₁ + (K - 1) * δ) := by rw [W05_swap02 hS]; exact hxK
    have hrepXK' : IsUnwrappedRep6 g' 1 xK γK ηK :=
      ⟨by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepXK.1,
       by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepXK.2.1,
       by simpa [cLo6, cLo, cHi6, cHi, pairGcd, g', symPerm, Equiv.swap_apply_def] using hrepXK.2.2⟩
    have hnoA' : ¬ IsUpperStopA H g' δ h₁ K 1 := by
      unfold upperStopType at hhiB'; have ha : absentPair 0 2 = 1 := by decide
      rw [ha] at hhiB'; by_contra hA; simp [hA] at hhiB'
    have hnoC' : ¬ IsUpperStopC H g' δ h₁ K 0 2 1 := by
      unfold upperStopType at hhiB'; have ha : absentPair 0 2 = 1 := by decide
      rw [ha] at hhiB'; by_contra hC; simp [hnoA', hC] at hhiB'
    have hno2' : ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g' 2) := by simpa [IsUpperStopA] using hnoA'
    have hncK1' : ∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair 2, ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g' u - g' v) := by
      intro u hu v hv hm; exact hnoC' ⟨hnoA', u, hu, v, hv, hm⟩
    obtain ⟨_, hv_all', u0', v0', w0', heq0', _, _, _⟩ :=
      ab_step1_v0_le_etaK hS' (by omega) hhK' hrepK_0' hrepK_2' hxK' hrepXK' hcK hno2' hncK1'
    have hg'0 : g' 0 = g 4 := by simp [g', symPerm, Equiv.swap_apply_def]
    have hg'1 : g' 1 = g 5 := by simp [g', symPerm, Equiv.swap_apply_def]
    have hg'2 : g' 2 = g 2 := by simp [g', symPerm, Equiv.swap_apply_def]
    have hg'3 : g' 3 = g 3 := by simp [g', symPerm, Equiv.swap_apply_def]
    have hg'4 : g' 4 = g 0 := by simp [g', symPerm, Equiv.swap_apply_def]
    have hg'5 : g' 5 = g 1 := by simp [g', symPerm, Equiv.swap_apply_def]
    refine ⟨⟨w0', v0', u0', ?_⟩, fun u₀ v₀ w₀ heq => ?_⟩
    · rw [hg'0, hg'1, hg'3, hg'5] at heq0'; push_cast at heq0' ⊢; linarith only [heq0']
    · have heq' : (w₀ * g' 1 + v₀ * g' 3 + u₀ * g' 5 : ℤ) = F - ((h₁ + K * δ : ℕ) : ℤ) + g' 0 := by
        rw [hg'0, hg'1, hg'3, hg'5]; push_cast at heq ⊢; linarith only [heq]
      have hw0_zero : 2 ≤ aK → w₀ = 0 := by
        intro ha2
        by_contra hne
        have hw_pos : 1 ≤ w₀ := by omega
        have hhK2 : h₁ + (K + 1) * δ ∈ H := by
          have e0 : aK * g 0 + bK * g 1 = h₁ + (K - 1) * δ := hrepK_0.2.2
          have hstepK : (K + 1) * δ = (K - 1) * δ + 2 * δ := by
            have : K + 1 = (K - 1) + 2 := by omega
            rw [this, add_mul]
          have hsum : h₁ + (K + 1) * δ = (aK - 2) * g 0 + (bK + 2) * g 1 := by
            have _ca : ((aK - 2 : ℕ) : ℤ) = (aK : ℤ) - 2 := by omega
            have e0z : (aK : ℤ) * g 0 + bK * g 1 = (h₁ : ℤ) + ((K - 1 : ℕ) : ℤ) * δ := by exact_mod_cast e0
            have hk : ((K + 1 : ℕ) : ℤ) * δ = ((K - 1 : ℕ) : ℤ) * δ + 2 * δ := by exact_mod_cast hstepK
            have : ((h₁ + (K + 1) * δ : ℕ) : ℤ) = (((aK - 2) * g 0 + (bK + 2) * g 1 : ℕ) : ℤ) := by
              push_cast at hk ⊢; rw [_ca]; linarith only [e0z, hk, hs0]
            exact_mod_cast this
          rw [hsum]
          exact H.add_mem (H.nsmul_mem (hS.gen_mem 0) _) (H.nsmul_mem (hS.gen_mem 1) _)
        have hsym := (hS.symmetric (h₁ + (K + 1) * δ : ℕ)).mp ⟨_, hhK2, rfl⟩
        apply hsym
        refine ⟨u₀ * g 1 + v₀ * g 3 + (w₀ - 1) * g 5,
          H.add_mem (H.add_mem (H.nsmul_mem (hS.gen_mem 1) _) (H.nsmul_mem (hS.gen_mem 3) _))
            (H.nsmul_mem (hS.gen_mem 5) _), ?_⟩
        have _cw : ((w₀ - 1 : ℕ) : ℤ) = (w₀ : ℤ) - 1 := by omega
        have hk : ((K + 1) * δ : ℤ) = (K * δ : ℕ) + δ := by push_cast; ring
        push_cast at heq ⊢; rw [_cw]; linarith only [heq, hk, hs2]
      have hPtop' : ![dK + w₀, v₀, u₀] ∈ Z_UP g' (F - δ) := by
        change (((dK + w₀) * g' 1 + v₀ * g' 3 + u₀ * g' 5 : ℕ) : ℤ) = F - δ
        rw [hg'1, hg'3, hg'5]
        have e2 : (g 4 : ℤ) + (dK : ℤ) * g 5 = (h₁ : ℤ) + ((K - 1 : ℕ) : ℤ) * δ := by
          have := hrepK_2.2.2; rw [hcK, one_mul] at this
          have h2 : g 4 + dK * g 5 = h₁ + (K - 1) * δ := this
          exact_mod_cast h2
        have hk : ((K - 1 : ℕ) : ℤ) * δ + δ = ((K * δ : ℕ) : ℤ) := by
          have : (K - 1) * δ + δ = K * δ := by
            have h1 : K = (K - 1) + 1 := by omega
            conv_rhs => rw [h1, add_mul, one_mul]
          exact_mod_cast this
        push_cast at heq hk ⊢; linarith only [e2, heq, hk, hs2]
      have hPtop : ![u₀, v₀, dK + w₀] ∈ Z_UP g (F - δ) := by
        change ((u₀ * g 1 + v₀ * g 3 + (dK + w₀) * g 5 : ℕ) : ℤ) = F - δ
        change (((dK + w₀) * g' 1 + v₀ * g' 3 + u₀ * g' 5 : ℕ) : ℤ) = F - δ at hPtop'
        rw [hg'1, hg'3, hg'5] at hPtop'
        push_cast at hPtop' ⊢; linarith only [hPtop']
      have hXKeq : ((u₀ * g 1 + v₀ * g 3 + w₀ * g 5 + g 1 : ℕ) : ℤ) = (xK : ℤ) - (δ : ℤ) := by
        simp only [W05] at hxK
        have hk : ((K - 1 : ℕ) : ℤ) * δ + δ = ((K * δ : ℕ) : ℤ) := by
          have : (K - 1) * δ + δ = K * δ := by
            have h1 : K = (K - 1) + 1 := by omega
            conv_rhs => rw [h1, add_mul, one_mul]
          exact_mod_cast this
        push_cast at heq hxK hk ⊢; linarith only [heq, hxK, hk, hs0, hs2]
      have hv_le : v₀ ≤ ηK := hv_all' w₀ v₀ u₀ heq'
      refine ⟨hw0_zero, hPtop, hXKeq, hv_le, fun P hP hv_gt => ?_⟩
      have hP' : ![P 2, P 1, P 0] ∈ Z_UP g' (F - δ) := by
        change ((P 2 * g' 1 + P 1 * g' 3 + P 0 * g' 5 : ℕ) : ℤ) = F - δ
        change ((P 0 * g 1 + P 1 * g 3 + P 2 * g 5 : ℕ) : ℤ) = F - δ at hP
        rw [hg'1, hg'3, hg'5]
        push_cast at hP ⊢; linarith only [hP]
      have hm3' := up_corner_above_v0_gives_m3 hS' (by omega) hhK' hrepK_0' hrepK_2' hcK hPtop' hw0_zero hP' hv_gt
      have hm3 : minMult3 (gUp g) 1 ≤ P 1 - v₀ := by
        rw [minMult3_gUp_1_swap02] at hm3'; exact hm3'
      refine ⟨hm3, ?_⟩
      have hmemD : ![0, minMult3 (gUp g) 1, 0] ∈ D_UP g F δ := by
        refine ⟨P, hP, fun t => ?_⟩
        fin_cases t <;> simp <;> omega
      have hnotI : ![0, minMult3 (gUp g) 1, 0] ∉ I_UP H g δ :=
        fun hI => ((proposition_2_4_z3dual_proved hS).1.1 _).mp hI hmemD
      intro hmem
      apply hnotI
      change IntMem H (((0 * g 1 + minMult3 (gUp g) 1 * g 3 + 0 * g 5 : ℕ) : ℤ) + δ)
      exact ⟨minMult3 (gUp g) 1 * g 3 + δ, hmem, by push_cast; ring⟩

/-- Section 6 opening: linear shifts along any contiguous walk `h₁, ..., h_K` in `B0145 g`
(giving `a₁, bK, c₁, dK ≥ K`) and automatic endpoint exclusions (`h₀ - g₂ ∉ H`, `h_{K+1} - g₃ ∉ H`,
and no mixed inter-pair edges at `h₀` or `h_{K+1}`). -/
theorem sec6_walk_shift_and_endpoints_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h₁ K : ℕ}
    (hwalk : IsContiguousWalk (B0145 g) δ h₁ K)
    {a₁ b₁ c₁ d₁ aK bK cK dK : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK) :
    (∀ r < K, ∀ ar br cr dr : ℕ,
      IsUnwrappedRep6 g 0 (h₁ + r * δ) ar br → IsUnwrappedRep6 g 2 (h₁ + r * δ) cr dr →
      ar = aK + (K - 1 - r) ∧ br = b₁ + r ∧ cr = cK + (K - 1 - r) ∧ dr = d₁ + r) ∧
    (K ≤ a₁ ∧ K ≤ bK ∧ K ≤ c₁ ∧ K ≤ dK) ∧
    (¬ IntMem H ((h₁ : ℤ) - δ - g 2) ∧
     ¬ IntMem H ((h₁ : ℤ) - δ - g 0 - g 5) ∧
     ¬ IntMem H ((h₁ : ℤ) - δ - g 1 - g 4)) ∧
    (¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 3) ∧
     ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 0 - g 5) ∧
     ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 1 - g 4)) := by
  have hK1 := hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hwalk.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hwalk.2 (K - 1) (by omega)
  have hlin := walk_linear_shift hS hwalk hrep1_0 hrep1_2
  have hKshift := hlin (K - 1) (by omega) aK bK cK dK hrepK_0 hrepK_2
  obtain ⟨_, hb1⟩ := (B0145_rep_pos hS hh1).1 a₁ b₁ hrep1_0
  obtain ⟨_, hd1⟩ := (B0145_rep_pos hS hh1).2 c₁ d₁ hrep1_2
  obtain ⟨haK, _⟩ := (B0145_rep_pos hS hhK).1 aK bK hrepK_0
  obtain ⟨hcK, _⟩ := (B0145_rep_pos hS hhK).2 cK dK hrepK_2
  have h0b := B0145_h0_basics hS hh1 hrep1_0 hrep1_2
  have hK1b := B0145_hK1_basics hS hK1 hhK hrepK_0 hrepK_2
  refine ⟨fun r hr ar br cr dr hr0 hr2 => ?_, ⟨by omega, by omega, by omega, by omega⟩,
    ⟨h0b.2.2.2.2.1, h0b.2.2.2.2.2.1, h0b.2.2.2.2.2.2⟩,
    ⟨hK1b.2.2.2.1, hK1b.2.2.2.2.1, hK1b.2.2.2.2.2⟩⟩
  have hrshift := hlin r hr ar br cr dr hr0 hr2
  omega

/-- Section 6 Type-B stop consequence: a lower Type-B stop forces `b₁ = 1 ∨ d₁ = 1`,
and an upper Type-B stop forces `aK = 1 ∨ cK = 1`. -/
theorem sec6_type_b_forces_boundary_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (hwalk : IsMaximalWalk (B0145 g) δ h₁ K)
    {a₁ b₁ c₁ d₁ aK bK cK dK : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK) :
    (lowerStopType H g δ h₁ 0 2 = StopType.B → b₁ = 1 ∨ d₁ = 1) ∧
    (upperStopType H g δ h₁ K 0 2 = StopType.B → aK = 1 ∨ cK = 1) :=
  ⟨fun hB => (lower_stopB_spec hS hwalk hB hrep1_0 hrep1_2).2.2,
   fun hB => (upper_stopB_spec hS hwalk hB hrepK_0 hrepK_2).2.2⟩

/-- Section 7 opening: for every maximal `AA` two-pair walk (`K ≥ 2`) in `B0145 g`,
every factorization of `h₀ - g₃` lies in `S_UP`, every factorization of `h_{K+1} - g₂`
lies in `S_DN`, and there exists `D : AAWalkData H g F δ h₁ K` with `D.q < m₃` and
`D.q' < m'₂`. -/
theorem sec7_aa_walk_data_exists_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (hK2 : 2 ≤ K)
    (hwalk : IsMaximalWalk (B0145 g) δ h₁ K)
    (hloA : lowerStopType H g δ h₁ 0 2 = StopType.A)
    (hhiA : upperStopType H g δ h₁ K 0 2 = StopType.A) :
    (∀ x : Fin 6 → ℕ, (weightedDegree g x : ℤ) = (h₁ : ℤ) - δ - g 3 →
      x 0 = 0 ∧ x 2 = 0 ∧ x 4 = 0) ∧
    (∀ x : Fin 6 → ℕ, (weightedDegree g x : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) - g 2 →
      x 1 = 0 ∧ x 3 = 0 ∧ x 5 = 0) ∧
    (∃ D : AAWalkData H g F δ h₁ K, D.q < minMult3 (gUp g) 1 ∧ D.q' < minMult3 (gDn g) 1) := by
  have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by omega)
  have hcont := hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  have habs : absentPair 0 2 = 1 := by decide
  have hloA_mem : IsLowerStopA H g δ h₁ 1 := by
    unfold lowerStopType at hloA; rw [habs] at hloA
    by_cases hA : IsLowerStopA H g δ h₁ 1
    · exact hA
    · by_cases hC : IsLowerStopC H g δ h₁ 0 2 1 <;> simp [hA, hC] at hloA
  have hhiA_mem : IsUpperStopA H g δ h₁ K 1 := by
    unfold upperStopType at hhiA; rw [habs] at hhiA
    by_cases hA : IsUpperStopA H g δ h₁ K 1
    · exact hA
    · by_cases hC : IsUpperStopC H g δ h₁ K 0 2 1 <;> simp [hA, hC] at hhiA
  have hs0 : g 1 = g 0 + δ := hS.step 0
  have hs1 : g 3 = g 2 + δ := hS.step 1
  have hs2 : g 5 = g 4 + δ := hS.step 2
  obtain ⟨_, _, _, _, _, _, h1_no3, _⟩ := B0145_spec hS hh1
  obtain ⟨_, _, _, _, _, hK_no2, _, _⟩ := B0145_spec hS hhK
  have hKs : (K - 1) * δ + δ = K * δ := by conv_rhs => rw [← hK1, add_mul, one_mul]
  have hfac_up : ∀ x : Fin 6 → ℕ, (weightedDegree g x : ℤ) = (h₁ : ℤ) - δ - g 3 →
      x 0 = 0 ∧ x 2 = 0 ∧ x 4 = 0 := by
    intro x hx
    have hno : ∀ (j : Fin 6) (k : Fin 6), g k = g j + δ → x j = 0 := by
      intro j k hjk
      by_contra hne
      obtain ⟨w, hwH, hwe⟩ := sub_gen_of_weightedDegree_pos hS rfl (Nat.pos_of_ne_zero hne)
      exact h1_no3 ⟨w + g k, H.add_mem hwH (hS.gen_mem k), by omega⟩
    exact ⟨hno 0 1 hs0, hno 2 3 hs1, hno 4 5 hs2⟩
  have hfac_dn : ∀ x : Fin 6 → ℕ, (weightedDegree g x : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) - g 2 →
      x 1 = 0 ∧ x 3 = 0 ∧ x 5 = 0 := by
    intro x hx
    have hno : ∀ (j : Fin 6) (k : Fin 6), g j = g k + δ → x j = 0 := by
      intro j k hjk
      by_contra hne
      obtain ⟨w, hwH, hwe⟩ := sub_gen_of_weightedDegree_pos hS rfl (Nat.pos_of_ne_zero hne)
      exact hK_no2 ⟨w + g k, H.add_mem hwH (hS.gen_mem k), by omega⟩
    exact ⟨hno 1 0 hs0, hno 3 2 hs1, hno 5 4 hs2⟩
  have hSup_ex : ∃ q, ∃ p s, ![p, q, s] ∈ Z_UP g ((h₁ : ℤ) - δ - g 3) := by
    have hloA' : IntMem H ((h₁ : ℤ) - δ - g 3) := hloA_mem
    obtain ⟨m0, hm0H, hm0eq⟩ := hloA'
    have hno0 : ¬ IntMem H ((m0 : ℤ) - g 0) := fun ⟨w, hwH, hwe⟩ =>
      h1_no3 ⟨w + g 1, H.add_mem hwH (hS.gen_mem 1), by omega⟩
    have hno2 : ¬ IntMem H ((m0 : ℤ) - g 2) := fun ⟨w, hwH, hwe⟩ =>
      h1_no3 ⟨w + g 3, H.add_mem hwH (hS.gen_mem 3), by omega⟩
    have hno4 : ¬ IntMem H ((m0 : ℤ) - g 4) := fun ⟨w, hwH, hwe⟩ =>
      h1_no3 ⟨w + g 5, H.add_mem hwH (hS.gen_mem 5), by omega⟩
    obtain ⟨y, hy⟩ := mem_S_UP_of_excludes_even hS hm0H hno0 hno2 hno4
    refine ⟨y 1, y 0, y 2, ?_⟩
    change ((y 0 * g 1 + y 1 * g 3 + y 2 * g 5 : ℕ) : ℤ) = (h₁ : ℤ) - δ - g 3
    have hy' : y 0 * g 1 + y 1 * g 3 + y 2 * g 5 = m0 := by simpa [dot3, gUp] using hy
    omega
  have hSdn_ex : ∃ q', ∃ p' s', ![p', q', s'] ∈ Z_DN g (((h₁ + K * δ : ℕ) : ℤ) - g 2) := by
    have hhiA' : IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 2) := hhiA_mem
    obtain ⟨mK, hmKH, hmKeq⟩ := hhiA'
    have hno1 : ¬ IntMem H ((mK : ℤ) - g 1) := fun ⟨w, hwH, hwe⟩ =>
      hK_no2 ⟨w + g 0, H.add_mem hwH (hS.gen_mem 0), by omega⟩
    have hno3 : ¬ IntMem H ((mK : ℤ) - g 3) := fun ⟨w, hwH, hwe⟩ =>
      hK_no2 ⟨w + g 2, H.add_mem hwH (hS.gen_mem 2), by omega⟩
    have hno5 : ¬ IntMem H ((mK : ℤ) - g 5) := fun ⟨w, hwH, hwe⟩ =>
      hK_no2 ⟨w + g 4, H.add_mem hwH (hS.gen_mem 4), by omega⟩
    obtain ⟨y, hy⟩ := mem_S_DN_of_excludes_odd hS hmKH hno1 hno3 hno5
    refine ⟨y 1, y 0, y 2, ?_⟩
    change ((y 0 * g 0 + y 1 * g 2 + y 2 * g 4 : ℕ) : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) - g 2
    have hy' : y 0 * g 0 + y 1 * g 2 + y 2 * g 4 = mK := by simpa [dot3, gDn] using hy
    omega
  classical
  let q := Nat.find hSup_ex
  have hq_spec := Nat.find_spec hSup_ex
  let p := hq_spec.choose
  let s := hq_spec.choose_spec.choose
  have hpqs : ![p, q, s] ∈ Z_UP g ((h₁ : ℤ) - δ - g 3) := hq_spec.choose_spec.choose_spec
  have hq_min : ∀ x ∈ Z_UP g ((h₁ : ℤ) - δ - g 3), q ≤ x 1 := fun x hx =>
    Nat.find_min' hSup_ex ⟨x 0, x 2, by
      have : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
      rwa [this]⟩
  let q' := Nat.find hSdn_ex
  have hq'_spec := Nat.find_spec hSdn_ex
  let p' := hq'_spec.choose
  let s' := hq'_spec.choose_spec.choose
  have hpqs' : ![p', q', s'] ∈ Z_DN g (((h₁ + K * δ : ℕ) : ℤ) - g 2) := hq'_spec.choose_spec.choose_spec
  have hq'_min : ∀ x ∈ Z_DN g (((h₁ + K * δ : ℕ) : ℤ) - g 2), q' ≤ x 1 := fun x hx =>
    Nat.find_min' hSdn_ex ⟨x 0, x 2, by
      have : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
      rwa [this]⟩
  have hq_lt : q < minMult3 (gUp g) 1 := by
    by_contra hge
    have hgUp_pos : ∀ i : Fin 3, 0 < gUp g i := fun i => by fin_cases i <;> exact hS.gen_pos _
    obtain ⟨hm3_pos, r3, hr3⟩ := minMult3_spec (gUp g) hgUp_pos 1
    have hrel := hr3.2
    change minMult3 (gUp g) 1 * g 3 = r3 0 * g 1 + r3 1 * g 3 + r3 2 * g 5 at hrel
    rw [hr3.1, zero_mul, add_zero] at hrel
    have hmem : ![p + r3 0, q - minMult3 (gUp g) 1, s + r3 2] ∈ Z_UP g ((h₁ : ℤ) - δ - g 3) := by
      change (((p + r3 0) * g 1 + (q - minMult3 (gUp g) 1) * g 3 + (s + r3 2) * g 5 : ℕ) : ℤ) =
        (h₁ : ℤ) - δ - g 3
      have hpqs' : ((p * g 1 + q * g 3 + s * g 5 : ℕ) : ℤ) = (h₁ : ℤ) - δ - g 3 := hpqs
      have hsub : (q - minMult3 (gUp g) 1) * g 3 + minMult3 (gUp g) 1 * g 3 = q * g 3 := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have hnat : (p + r3 0) * g 1 + (q - minMult3 (gUp g) 1) * g 3 + (s + r3 2) * g 5 =
          p * g 1 + q * g 3 + s * g 5 := by linarith only [hrel, hsub]
      rw [hnat]; exact hpqs'
    have := hq_min _ hmem
    simp at this; omega
  have hq'_lt : q' < minMult3 (gDn g) 1 := by
    by_contra hge
    have hgDn_pos : ∀ i : Fin 3, 0 < gDn g i := fun i => by fin_cases i <;> exact hS.gen_pos _
    obtain ⟨hm2_pos, r2, hr2⟩ := minMult3_spec (gDn g) hgDn_pos 1
    have hrel := hr2.2
    change minMult3 (gDn g) 1 * g 2 = r2 0 * g 0 + r2 1 * g 2 + r2 2 * g 4 at hrel
    rw [hr2.1, zero_mul, add_zero] at hrel
    have hmem : ![p' + r2 0, q' - minMult3 (gDn g) 1, s' + r2 2] ∈
        Z_DN g (((h₁ + K * δ : ℕ) : ℤ) - g 2) := by
      change (((p' + r2 0) * g 0 + (q' - minMult3 (gDn g) 1) * g 2 + (s' + r2 2) * g 4 : ℕ) : ℤ) =
        ((h₁ + K * δ : ℕ) : ℤ) - g 2
      have hpqs'' : ((p' * g 0 + q' * g 2 + s' * g 4 : ℕ) : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) - g 2 := hpqs'
      have hsub : (q' - minMult3 (gDn g) 1) * g 2 + minMult3 (gDn g) 1 * g 2 = q' * g 2 := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have hnat : (p' + r2 0) * g 0 + (q' - minMult3 (gDn g) 1) * g 2 + (s' + r2 2) * g 4 =
          p' * g 0 + q' * g 2 + s' * g 4 := by linarith only [hrel, hsub]
      rw [hnat]; exact hpqs''
    have := hq'_min _ hmem
    simp at this; omega
  exact ⟨hfac_up, hfac_dn,
    ⟨⟨hK2, hwalk, hloA_mem, hhiA_mem, p, q, s, hpqs, hq_min, p', q', s', hpqs', hq'_min⟩,
     hq_lt, hq'_lt⟩⟩

end BresinskyB.Proofs.Sec6
