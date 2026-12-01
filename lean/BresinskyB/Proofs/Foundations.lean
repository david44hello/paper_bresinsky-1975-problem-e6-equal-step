/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import BresinskyB.Defs.Walks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD

/-!
# Foundations: Rosales bridge, basic constant-step lemmas, Sylvester binary symmetry, and `K_max`

Proves the Rosales minimal-presentation formula from the reused Paper A modules,
basic consequences of minimal constant-step generation (`δ ∉ H`, four-sum
identities, conductor), binary Sylvester symmetry and unwrapped uniqueness on
each matched pair, and `S₃ × ℤ₂` partition equivariance.
-/

@[expose] public section

namespace BresinskyB.Proofs

open Bresinsky BresinskyB

/-! ### Rosales minimal-presentation bridge -/

/-- Every disconnected degree of `presentationFiberGraph g ∅` is strictly positive
when all generators are positive. -/
theorem pos_of_not_preconnected {e : ℕ} {g : Fin e → ℕ} (hg : ∀ i, 0 < g i) {h : ℕ}
    (hd : ¬ (presentationFiberGraph g ∅ h).Preconnected) : 0 < h := by
  by_contra h0
  have hh : h = 0 := by omega
  subst hh
  apply hd
  intro x y
  have hx : x.val = 0 := by
    funext i
    have hle : x.val i * g i ≤ 0 := by
      calc x.val i * g i ≤ weightedDegree g x.val :=
            Finset.single_le_sum (f := fun j => x.val j * g j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = 0 := x.property
    have hgi := hg i
    have h0 : x.val i * g i = 0 := Nat.eq_zero_of_le_zero hle
    rcases Nat.mul_eq_zero.mp h0 with h | h <;> omega
  have hy : y.val = 0 := by
    funext i
    have hle : y.val i * g i ≤ 0 := by
      calc y.val i * g i ≤ weightedDegree g y.val :=
            Finset.single_le_sum (f := fun j => y.val j * g j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = 0 := y.property
    have hgi := hg i
    have h0 : y.val i * g i = 0 := Nat.eq_zero_of_le_zero hle
    rcases Nat.mul_eq_zero.mp h0 with h | h <;> omega
  have hxy : x = y := Subtype.ext (hx.trans hy.symm)
  subst hxy
  exact SimpleGraph.Reachable.rfl

/-- Rosales minimal-presentation formula: `ρ(H) = ∑_{h ∈ Betti(H)} (c(h) - 1)`. -/
theorem rosales_presentation_formula_proved {e : ℕ} {g : Fin e → ℕ}
    (hg : ∀ i, 0 < g i)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    presentationNumber g = ∑ h ∈ bettiFinset g hc, (compCount g h - 1) := by
  rw [presentationNumber_eq_disconnected_component_sum hg hc]
  unfold bettiFinset compCount
  refine Finset.sum_congr rfl fun h hh => ?_
  have hd : ¬ (presentationFiberGraph g ∅ h).Preconnected :=
    (finite_disconnected_degrees g hc).mem_toFinset.mp hh
  have hpos : 0 < h := pos_of_not_preconnected hg hd
  rw [Nat.card_congr (GeneratorGraph.componentEquiv g hpos)]

/-- Membership in `bettiFinset g hc` is equivalent to `IsBetti g h`. -/
theorem mem_bettiFinset_iff {e : ℕ} {g : Fin e → ℕ} (hg : ∀ i, 0 < g i)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) {h : ℕ} :
    h ∈ bettiFinset g hc ↔ IsBetti g h := by
  unfold bettiFinset IsBetti compCount
  rw [(finite_disconnected_degrees g hc).mem_toFinset]
  constructor
  · intro hd
    have hpos : 0 < h := pos_of_not_preconnected hg hd
    refine ⟨hpos, ?_⟩
    rw [← Nat.card_congr (GeneratorGraph.componentEquiv g hpos)]
    by_contra hlt
    push Not at hlt
    have hle1 : Nat.card (presentationFiberGraph g ∅ h).ConnectedComponent ≤ 1 := by omega
    apply hd
    intro x y
    letI : Finite {a : Fin e → ℕ // weightedDegree g a = h} := finite_weightedDegree_fiber hg h
    letI : Finite (presentationFiberGraph g ∅ h).ConnectedComponent := Finite.of_surjective (presentationFiberGraph g ∅ h).connectedComponentMk (fun c => c.exists_rep)
    have hsub : Subsingleton (presentationFiberGraph g ∅ h).ConnectedComponent :=
      (Finite.card_le_one_iff_subsingleton).mp hle1
    exact SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)
  · rintro ⟨hpos, h2⟩ hpre
    rw [← Nat.card_congr (GeneratorGraph.componentEquiv g hpos)] at h2
    have hsub : Subsingleton (presentationFiberGraph g ∅ h).ConnectedComponent := by
      refine ⟨fun c d => ?_⟩
      obtain ⟨x, rfl⟩ := c.exists_rep
      obtain ⟨y, rfl⟩ := d.exists_rep
      exact SimpleGraph.ConnectedComponent.sound (hpre x y)
    letI : Finite {a : Fin e → ℕ // weightedDegree g a = h} := finite_weightedDegree_fiber hg h
    letI : Finite (presentationFiberGraph g ∅ h).ConnectedComponent :=
      Finite.of_surjective _ (fun c => c.exists_rep)
    have hle1 : Nat.card (presentationFiberGraph g ∅ h).ConnectedComponent ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr hsub
    omega

/-- `compVertices` is injective on connected components, so `(compPartition g h).card = compCount g h`. -/
theorem compVertices_injective {e : ℕ} (g : Fin e → ℕ) (h : ℕ) :
    Function.Injective (compVertices g h) := by
  intro C₁ C₂ heq
  obtain ⟨v, hv⟩ := C₁.exists_rep
  have hmem : v.val ∈ compVertices g h C₁ := by
    classical
    simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨v.property, hv⟩
  rw [heq] at hmem
  classical
  simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  obtain ⟨hvf, hmk⟩ := hmem
  have hv' : (⟨v.val, hvf⟩ : GeneratorGraph.Vertex g h) = v := Subtype.ext rfl
  rw [hv'] at hmk
  exact hv.symm.trans hmk

theorem compPartition_card_eq_compCount {e : ℕ} (g : Fin e → ℕ) (h : ℕ) :
    (compPartition g h).card = compCount g h := by
  classical
  unfold compPartition compCount
  let _ : Fintype (GeneratorGraph.graph g h).ConnectedComponent := Fintype.ofFinite _
  rw [Finset.card_image_of_injective _ (compVertices_injective g h), Finset.card_univ,
    Nat.card_eq_fintype_card]

/-! ### Basic properties of `ConstantStepSystem` -/

theorem _root_.BresinskyB.ConstantStepSystem.gen_mem {k : ℕ} {H : AddSubmonoid ℕ}
    {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) (i : Fin (2 * k)) : g i ∈ H := by
  rw [← hS.generates]
  exact AddSubmonoid.subset_closure ⟨i, rfl⟩

theorem _root_.BresinskyB.ConstantStepSystem.gen_atom {k : ℕ} {H : AddSubmonoid ℕ}
    {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) (i : Fin (2 * k)) : g i ∈ atoms H := by
  rw [hS.minimal]
  exact ⟨i, rfl⟩

theorem _root_.BresinskyB.ConstantStepSystem.gen_pos {k : ℕ} {H : AddSubmonoid ℕ}
    {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) (i : Fin (2 * k)) : 0 < g i := by
  have ha := hS.gen_atom i
  exact Nat.pos_of_ne_zero ha.2.1

theorem _root_.BresinskyB.ConstantStepSystem.hasConductor {k : ℕ} {H : AddSubmonoid ℕ}
    {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) : HasConductor H :=
  hasConductor_of_finite_complement hS.finite_complement

theorem _root_.BresinskyB.ConstantStepSystem.delta_not_mem {k : ℕ} {H : AddSubmonoid ℕ}
    {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) : δ ∉ H := by
  intro hmem
  have h0lt : 0 < k := by have := hS.hk; omega
  let i0 : Fin (2 * k) := ⟨0, by omega⟩
  let i1 : Fin (2 * k) := ⟨1, by omega⟩
  have hstep : g i1 = g i0 + δ := hS.step ⟨0, h0lt⟩
  have hat := hS.gen_atom i1
  have hsplit := hat.2.2 (g i0) (hS.gen_mem i0) δ hmem hstep
  have hpos0 := hS.gen_pos i0
  have hδ := hS.hδ
  omega

theorem _root_.BresinskyB.ConstantStepSystem.gen_not_mem_others {k : ℕ} {H : AddSubmonoid ℕ}
    {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) (i : Fin (2 * k)) :
    g i ∉ AddSubmonoid.closure (g '' {j : Fin (2 * k) | j ≠ i}) := by
  intro hmem
  have hat := hS.gen_atom i
  have hsub : AddSubmonoid.closure (g '' {j : Fin (2 * k) | j ≠ i}) ≤ H := by
    rw [← hS.generates]
    exact AddSubmonoid.closure_mono (by rintro _ ⟨j, _, rfl⟩; exact ⟨j, rfl⟩)
  -- Express g i as a weighted sum over j ≠ i
  have hrec : ∀ x ∈ AddSubmonoid.closure (g '' {j : Fin (2 * k) | j ≠ i}),
      x ≠ g i := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      exact fun heq => hj (hS.injective heq)
    | zero =>
      exact (Nat.ne_of_gt (hS.gen_pos i)).symm
    | add y z hy hz ihy ihz =>
      intro heq
      rcases hat.2.2 y (hsub hy) z (hsub hz) heq.symm with rfl | rfl
      · exact ihz (by omega)
      · exact ihy (by omega)
  exact hrec (g i) hmem rfl

theorem delta_not_mem_and_foursums_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
    δ ∉ H ∧
    g 0 + g 3 = g 1 + g 2 ∧
    g 0 + g 5 = g 1 + g 4 ∧
    g 2 + g 5 = g 3 + g 4 := by
  have h0 : g 1 = g 0 + δ := hS.step 0
  have h1 : g 3 = g 2 + δ := hS.step 1
  have h2 : g 5 = g 4 + δ := hS.step 2
  refine ⟨hS.delta_not_mem, by omega, by omega, by omega⟩

/-! ### Binary pair submonoids, unwrapped uniqueness, and Sylvester symmetry -/

theorem pairGcd_pos {k : ℕ} {H : AddSubmonoid ℕ} {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) (i : Fin k) : 0 < pairGcd g i := by
  unfold pairGcd
  exact Nat.gcd_pos_of_pos_left _ (hS.gen_pos ⟨2 * i.val, by omega⟩)

theorem pairGcd_eq_gcd_delta {k : ℕ} {H : AddSubmonoid ℕ} {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) (i : Fin k) :
    pairGcd g i = Nat.gcd (g ⟨2 * i.val, by omega⟩) δ := by
  unfold pairGcd
  rw [hS.step i, Nat.gcd_self_add_right]

theorem cLo_mul_eq_cHi_mul {k : ℕ} (g : Fin (2 * k) → ℕ) (i : Fin k) :
    cLo g i * g ⟨2 * i.val, by omega⟩ = cHi g i * g ⟨2 * i.val + 1, by omega⟩ := by
  unfold cLo cHi pairGcd
  set a := g ⟨2 * i.val, by omega⟩
  set b := g ⟨2 * i.val + 1, by omega⟩
  set d := Nat.gcd a b
  have ha : d ∣ a := Nat.gcd_dvd_left a b
  have hb : d ∣ b := Nat.gcd_dvd_right a b
  calc (b / d) * a = (b / d) * (d * (a / d)) := by rw [Nat.mul_div_cancel' ha]
    _ = ((b / d) * d) * (a / d) := by ring
    _ = b * (a / d) := by rw [Nat.div_mul_cancel hb]
    _ = (a / d) * b := by ring

theorem cHi_coprime_cLo {k : ℕ} {H : AddSubmonoid ℕ} {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) (i : Fin k) :
    Nat.Coprime (cHi g i) (cLo g i) :=
  Nat.coprime_div_gcd_div_gcd (pairGcd_pos hS i)

theorem cHi_lt_cLo {k : ℕ} {H : AddSubmonoid ℕ} {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) (i : Fin k) :
    cHi g i < cLo g i := by
  have hd := pairGcd_pos hS i
  have ha : pairGcd g i ∣ g ⟨2 * i.val, by omega⟩ := Nat.gcd_dvd_left _ _
  have hb : pairGcd g i ∣ g ⟨2 * i.val + 1, by omega⟩ := Nat.gcd_dvd_right _ _
  have hstep := hS.step i
  have hδ := hS.hδ
  have hmul1 : cHi g i * pairGcd g i = g ⟨2 * i.val, by omega⟩ := Nat.div_mul_cancel ha
  have hmul2 : cLo g i * pairGcd g i = g ⟨2 * i.val + 1, by omega⟩ := Nat.div_mul_cancel hb
  nlinarith

theorem cHi_pos {k : ℕ} {H : AddSubmonoid ℕ} {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) (i : Fin k) : 0 < cHi g i := by
  have ha : pairGcd g i ∣ g ⟨2 * i.val, by omega⟩ := Nat.gcd_dvd_left _ _
  have hmul : cHi g i * pairGcd g i = g ⟨2 * i.val, by omega⟩ := Nat.div_mul_cancel ha
  have hpos := hS.gen_pos ⟨2 * i.val, by omega⟩
  nlinarith

theorem unwrapped_unique {k : ℕ} {H : AddSubmonoid ℕ} {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) (i : Fin k) {x a₁ b₁ a₂ b₂ : ℕ}
    (h1 : IsUnwrappedRep g i x a₁ b₁) (h2 : IsUnwrappedRep g i x a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hd := pairGcd_pos hS i
  have ha : pairGcd g i ∣ g ⟨2 * i.val, by omega⟩ := Nat.gcd_dvd_left _ _
  have hb : pairGcd g i ∣ g ⟨2 * i.val + 1, by omega⟩ := Nat.gcd_dvd_right _ _
  have hmul1 : cHi g i * pairGcd g i = g ⟨2 * i.val, by omega⟩ := Nat.div_mul_cancel ha
  have hmul2 : cLo g i * pairGcd g i = g ⟨2 * i.val + 1, by omega⟩ := Nat.div_mul_cancel hb
  have heq : a₁ * cHi g i + b₁ * cLo g i = a₂ * cHi g i + b₂ * cLo g i := by
    have hraw : a₁ * g ⟨2 * i.val, by omega⟩ + b₁ * g ⟨2 * i.val + 1, by omega⟩ =
        a₂ * g ⟨2 * i.val, by omega⟩ + b₂ * g ⟨2 * i.val + 1, by omega⟩ :=
      h1.2.2.trans h2.2.2.symm
    nlinarith
  have hcop : Nat.Coprime (cHi g i) (cLo g i) := cHi_coprime_cLo hS i
  have hdiv : (cLo g i : ℤ) ∣ ((a₁ : ℤ) - (a₂ : ℤ)) * (cHi g i : ℤ) := by
    refine ⟨(b₂ : ℤ) - (b₁ : ℤ), ?_⟩
    linarith [show ((a₁ * cHi g i + b₁ * cLo g i : ℕ) : ℤ) =
      ((a₂ * cHi g i + b₂ * cLo g i : ℕ) : ℤ) by exact_mod_cast heq]
  have hcopZ : IsCoprime (cLo g i : ℤ) (cHi g i : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr hcop.symm)
  have hdiva : (cLo g i : ℤ) ∣ ((a₁ : ℤ) - (a₂ : ℤ)) :=
    hcopZ.dvd_of_dvd_mul_right hdiv
  obtain ⟨q, hq⟩ := hdiva
  have hq0 : q = 0 := by
    have hlt1 : a₁ < cLo g i := h1.1
    have hlt2 : a₂ < cLo g i := h2.1
    nlinarith
  rw [hq0, mul_zero] at hq
  have haeq : a₁ = a₂ := by omega
  have hpos := cLo_mul_eq_cHi_mul g i
  have hcLo_pos : 0 < cLo g i := by have := cHi_pos hS i; have := cHi_lt_cLo hS i; omega
  have hbeq : b₁ = b₂ := by nlinarith
  exact ⟨haeq, hbeq⟩

theorem mem_pairSubmonoid_iff {k : ℕ} (g : Fin (2 * k) → ℕ) (i : Fin k) {x : ℕ} :
    x ∈ pairSubmonoid g i ↔
      ∃ a b : ℕ, a * g ⟨2 * i.val, by omega⟩ + b * g ⟨2 * i.val + 1, by omega⟩ = x := by
  constructor
  · intro hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add y z _ _ ihy ihz =>
      obtain ⟨a₁, b₁, rfl⟩ := ihy
      obtain ⟨a₂, b₂, rfl⟩ := ihz
      exact ⟨a₁ + a₂, b₁ + b₂, by ring⟩
  · rintro ⟨a, b, rfl⟩
    refine AddSubmonoid.add_mem _ ?_ ?_
    · exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (by simp)) a
    · exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (by simp)) b

/-- Elementary binary Sylvester symmetry on coprime positive integers `p, q`. -/
theorem sylvester_coprime {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (z : ℤ) :
    (¬ ∃ a b : ℕ, (a : ℤ) * p + (b : ℤ) * q = z) ↔
    (∃ a b : ℕ, (a : ℤ) * p + (b : ℤ) * q = (p : ℤ) * q - p - q - z) := by
  have hbez : (p : ℤ) * Int.gcdA p q + (q : ℤ) * Int.gcdB p q = 1 := by
    have h := Int.gcd_eq_gcd_ab (p : ℤ) (q : ℤ)
    have hgcd : Int.gcd (p : ℤ) (q : ℤ) = 1 := by simpa using hcop
    rw [hgcd] at h
    push_cast at h
    linarith
  -- Find canonical representation z = a₀ * p + b₀ * q with 0 ≤ a₀ < q
  let u : ℤ := z * Int.gcdA p q
  let a₀ : ℤ := u % (q : ℤ)
  have ha0_nonneg : 0 ≤ a₀ := Int.emod_nonneg u (by omega)
  have ha0_lt : a₀ < q := Int.emod_lt_of_pos u (by omega)
  have hmod : (q : ℤ) ∣ (z - a₀ * p) := by
    have huq : (q : ℤ) ∣ (u - a₀) := by
      refine ⟨u / q, ?_⟩
      have := Int.mul_ediv_add_emod u (q : ℤ)
      linarith
    obtain ⟨t, ht⟩ := huq
    refine ⟨z * Int.gcdB p q + t * p, ?_⟩
    have hz1 : z = z * ((p : ℤ) * Int.gcdA p q + (q : ℤ) * Int.gcdB p q) := by
      rw [hbez, mul_one]
    have hup : u - a₀ = (q : ℤ) * t := ht
    nlinarith
  obtain ⟨b₀, hb0⟩ := hmod
  have hrep : a₀ * p + b₀ * q = z := by linarith
  -- Any representation a * p + b * q = z with a, b ≥ 0 has a ≥ a₀ (mod q) hence b ≤ b₀
  have hcanon : ∀ (a b : ℕ), (a : ℤ) * p + (b : ℤ) * q = z → 0 ≤ b₀ := by
    intro a b hab
    have hdiv : (q : ℤ) ∣ ((a : ℤ) - a₀) * p := by
      refine ⟨b₀ - b, ?_⟩
      linarith
    have hcopZ : IsCoprime (q : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
    obtain ⟨t, ht⟩ := hcopZ.dvd_of_dvd_mul_right hdiv
    have ht_nonneg : 0 ≤ t := by nlinarith
    have hle : a₀ ≤ a := by nlinarith
    nlinarith
  -- Conversely for F - z = (q - 1 - a₀) * p + (-1 - b₀) * q
  have hdual_rep : (q - 1 - a₀) * p + (-1 - b₀) * q = (p : ℤ) * q - p - q - z := by
    linarith
  have hdual_canon : ∀ (a b : ℕ), (a : ℤ) * p + (b : ℤ) * q = (p : ℤ) * q - p - q - z → b₀ < 0 := by
    intro a b hab
    have hdiv : (q : ℤ) ∣ ((a : ℤ) - (q - 1 - a₀)) * p := by
      refine ⟨(-1 - b₀) - b, ?_⟩
      linarith
    have hcopZ : IsCoprime (q : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
    obtain ⟨t, ht⟩ := hcopZ.dvd_of_dvd_mul_right hdiv
    have hrange : 0 ≤ q - 1 - a₀ ∧ q - 1 - a₀ < q := by omega
    have ht_nonneg : 0 ≤ t := by nlinarith
    have hle : q - 1 - a₀ ≤ a := by nlinarith
    nlinarith
  constructor
  · intro hnot
    have hb_neg : b₀ < 0 := by
      by_contra hge
      push Not at hge
      exact hnot ⟨a₀.toNat, b₀.toNat, by
        rw [Int.toNat_of_nonneg ha0_nonneg, Int.toNat_of_nonneg hge]; exact hrep⟩
    exact ⟨(q - 1 - a₀).toNat, (-1 - b₀).toNat, by
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; exact hdual_rep⟩
  · rintro ⟨a, b, hab⟩ ⟨a', b', hab'⟩
    have h1 := hcanon a' b' hab'
    have h2 := hdual_canon a b hab
    omega

/-- Sylvester symmetry on a scaled matched-pair submonoid `S_{2i, 2i+1} ⊆ Γ_i ℤ`. -/
theorem sylvester_pair_symm {k : ℕ} {H : AddSubmonoid ℕ}
    {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) (i : Fin k) {y : ℤ}
    (hdvd : (pairGcd g i : ℤ) ∣ y) :
    ¬ IntMem (pairSubmonoid g i) y ↔
    IntMem (pairSubmonoid g i)
      ((cLo g i * g ⟨2 * i.val, by omega⟩ : ℕ) - (g ⟨2 * i.val, by omega⟩ : ℤ) -
        (g ⟨2 * i.val + 1, by omega⟩ : ℤ) - y) := by
  set Γ := pairGcd g i
  have hΓ : 0 < Γ := pairGcd_pos hS i
  have ha : Γ ∣ g ⟨2 * i.val, by omega⟩ := Nat.gcd_dvd_left _ _
  have hb : Γ ∣ g ⟨2 * i.val + 1, by omega⟩ := Nat.gcd_dvd_right _ _
  have hmul1 : (cHi g i : ℤ) * Γ = g ⟨2 * i.val, by omega⟩ := by exact_mod_cast Nat.div_mul_cancel ha
  have hmul2 : (cLo g i : ℤ) * Γ = g ⟨2 * i.val + 1, by omega⟩ := by exact_mod_cast Nat.div_mul_cancel hb
  obtain ⟨z, rfl⟩ := hdvd
  have hiff : ∀ w : ℤ, IntMem (pairSubmonoid g i) ((Γ : ℤ) * w) ↔
      ∃ a b : ℕ, (a : ℤ) * cHi g i + (b : ℤ) * cLo g i = w := by
    intro w
    constructor
    · rintro ⟨n, hn, hnw⟩
      obtain ⟨a, b, hab⟩ := (mem_pairSubmonoid_iff g i).mp hn
      refine ⟨a, b, ?_⟩
      have habZ : (a : ℤ) * g ⟨2 * i.val, by omega⟩ + (b : ℤ) * g ⟨2 * i.val + 1, by omega⟩ =
          (Γ : ℤ) * w := by
        have : ((a * g ⟨2 * i.val, by omega⟩ + b * g ⟨2 * i.val + 1, by omega⟩ : ℕ) : ℤ) = (n : ℤ) := by
          exact_mod_cast hab
        linarith
      nlinarith
    · rintro ⟨a, b, hab⟩
      refine ⟨a * g ⟨2 * i.val, by omega⟩ + b * g ⟨2 * i.val + 1, by omega⟩,
        (mem_pairSubmonoid_iff g i).mpr ⟨a, b, rfl⟩, ?_⟩
      push_cast
      nlinarith
  have hF_eq : ((cLo g i * g ⟨2 * i.val, by omega⟩ : ℕ) : ℤ) - (g ⟨2 * i.val, by omega⟩ : ℤ) -
      (g ⟨2 * i.val + 1, by omega⟩ : ℤ) - (Γ : ℤ) * z =
      (Γ : ℤ) * ((cHi g i : ℤ) * cLo g i - cHi g i - cLo g i - z) := by
    push_cast
    nlinarith
  rw [hF_eq, hiff z, hiff]
  exact sylvester_coprime (cHi_pos hS i) (by have := cHi_pos hS i; have := cHi_lt_cLo hS i; omega)
    (cHi_coprime_cLo hS i) z

/-! ### `K_max` upper-bound soundness -/

/-- Every maximal walk length in a two-pair slot of a `SixConstantStep` semigroup
is bounded above by `Kmax g δ`. -/
theorem walk_len_le_Kmax {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {i j : Fin 3} (hij : i ≠ j) {h₁ K : ℕ}
    (hw : IsMaximalWalk (twoPairSlot g i j) δ h₁ K) :
    K ≤ Kmax g δ := by
  have hc : HasConductor (AddSubmonoid.closure (Set.range g)) := by
    rw [hS.generates]; exact hS.hasConductor
  have hbdd : BddAbove {K : ℕ | ∃ (i j : Fin 3) (h₁ : ℕ), i ≠ j ∧
      IsMaximalWalk (twoPairSlot g i j) δ h₁ K} := by
    refine ⟨(bettiFinset g hc).card, ?_⟩
    rintro K' ⟨i', j', h₁', hij', hw'⟩
    let img : Finset ℕ := (Finset.range K').image (fun r => h₁' + r * δ)
    have hinj : Set.InjOn (fun r => h₁' + r * δ) (Finset.range K' : Set ℕ) := by
      intro r₁ _ r₂ _ heq
      have hδ := hS.hδ
      dsimp only at heq
      have : r₁ * δ = r₂ * δ := by omega
      exact Nat.eq_of_mul_eq_mul_right hδ this
    have hsub : img ⊆ bettiFinset g hc := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      have hslot : h₁' + r * δ ∈ twoPairSlot g i' j' := hw'.1.2 r (Finset.mem_range.mp hr)
      rw [mem_bettiFinset_iff hS.gen_pos hc]
      have hpart : compPartition g (h₁' + r * δ) = {matchedPair i', matchedPair j'} := hslot
      have hne_pair : matchedPair i' ≠ matchedPair j' := by
        intro heq
        have hmem : (⟨2 * i'.val, by omega⟩ : Fin 6) ∈ matchedPair j' := by
          rw [← heq]; simp [matchedPair, matchedPairK]
        simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
        have := Fin.val_ne_of_ne hij'
        omega
      have hcard : compCount g (h₁' + r * δ) = 2 := by
        rw [← compPartition_card_eq_compCount, hpart, Finset.card_pair hne_pair]
      have hpos : 0 < h₁' + r * δ := by
        by_contra h0
        have hz : h₁' + r * δ = 0 := by omega
        rw [hz] at hpart
        have hmem : matchedPair i' ∈ compPartition g 0 := by rw [hpart]; simp
        unfold compPartition at hmem
        classical
        obtain ⟨C, _, hC⟩ := Finset.mem_image.mp hmem
        have hv : (⟨2 * i'.val, by omega⟩ : Fin 6) ∈ compVertices g 0 C := by
          rw [hC]; simp [matchedPair, matchedPairK]
        simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        obtain ⟨⟨n, _, hn⟩, _⟩ := hv
        have hgi := hS.gen_pos ⟨2 * i'.val, by omega⟩
        simp at hn
        omega
      exact ⟨hpos, by omega⟩
    calc K' = (Finset.range K').card := (Finset.card_range K').symm
      _ = img.card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (bettiFinset g hc).card := Finset.card_le_card hsub
  exact le_csSup hbdd ⟨i, j, h₁, hij, hw⟩

end BresinskyB.Proofs
