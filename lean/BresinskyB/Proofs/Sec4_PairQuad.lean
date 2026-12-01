/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import BresinskyB.Proofs.Sec3_NonMatched
import all Bresinsky.GeneratorGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 2): Pair-quadruple boundary bound, forbidden signatures, minimal-multiple exclusion, and three-way reduction

Proves:
- `pair_quad_boundary_le_six_proved`: at most 2 boundary (`a = 1` or `b = 1`) elements per pair-quadruple slot, `≤ 6` total;
- `pair_quad_sig_forbidden_proved`: in `{0, 1} | {2, 3, 4, 5}`, signature `(0, 0, 0)` is forbidden and `(0, 1, 0)` forces `h = g₂ + g₅`;
- `proposition_4_6_c6_minmult_proved`: `|S_pure| ≤ 6` across all three pair-quadruple slots combined;
- `theorem_4_6_c6_sharp_of_walks`, `theorem_1_1_part2_of_walks`, `theorem_1_1_part3_of_walks`:
  Theorem 4.6 and Theorem 1.1(2)–(3) cleanly parametrized on Lemmas 4.2–4.4 (`WalkCollapseHyp`).
-/

@[expose] public section

namespace BresinskyB.Proofs

open Bresinsky BresinskyB

/-! ### Pair-permutation equivariance for `pairQuadSlot`, `twoPairSlot`, `Hstar`, `Hsub`, `IsUnwrappedRep6` -/

private theorem mul_gen_mem {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (k : ℕ) (i : Fin 6) : k * g i ∈ H := by
  induction k with
  | zero => simp [H.zero_mem]
  | succ m ih => rw [Nat.succ_mul]; exact H.add_mem ih (hS.gen_mem i)

theorem swapPair0_apply_zero (i : Fin 3) : swapPair0 i 0 = i := by
  simp [swapPair0]

theorem swapPair0_self_inv (i : Fin 3) : swapPair0 i * swapPair0 i = 1 := by
  simp [swapPair0]

theorem mem_pairQuadSlot_perm_iff (g : Fin 6 → ℕ) (i : Fin 3) (h : ℕ) :
    h ∈ pairQuadSlot g i ↔ h ∈ pairQuadSlot (g ∘ symPerm (swapPair0 i) false) 0 := by
  change compPartition g h = {matchedPair i, Finset.univ \ matchedPair i} ↔
    compPartition (g ∘ symPerm (swapPair0 i) false) h = {matchedPair 0, Finset.univ \ matchedPair 0}
  rw [← compPartition_eq_act_iff g (swapPair0 i) false]
  have hact : actPartition (swapPair0 i) false {matchedPair 0, Finset.univ \ matchedPair 0} =
      {matchedPair i, Finset.univ \ matchedPair i} := by
    fin_cases i <;> decide
  rw [hact]

theorem mem_twoPairSlot_perm_iff (g : Fin 6 → ℕ) (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) (h : ℕ) :
    h ∈ twoPairSlot g (σ i) (σ j) ↔ h ∈ twoPairSlot (g ∘ symPerm σ false) i j := by
  change compPartition g h = {matchedPair (σ i), matchedPair (σ j)} ↔
    compPartition (g ∘ symPerm σ false) h = {matchedPair i, matchedPair j}
  rw [← compPartition_eq_act_iff g σ false]
  have hmp : ∀ p : Fin 3, (matchedPair p).image (symPerm σ false) = matchedPair (σ p) := by
    intro p
    ext x
    simp only [Finset.mem_image, matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩
      · left; exact symPerm_false_even σ p
      · right; exact symPerm_false_odd σ p
    · rintro (rfl | rfl)
      · exact ⟨⟨2 * p.val, by omega⟩, Or.inl rfl, symPerm_false_even σ p⟩
      · exact ⟨⟨2 * p.val + 1, by omega⟩, Or.inr rfl, symPerm_false_odd σ p⟩
  have hact : actPartition σ false {matchedPair i, matchedPair j} =
      {matchedPair (σ i), matchedPair (σ j)} := by
    unfold actPartition
    rw [Finset.image_insert, Finset.image_singleton, hmp i, hmp j]
  rw [hact]

theorem isUnwrappedRep6_perm_iff (g : Fin 6 → ℕ) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) (h a b : ℕ) :
    IsUnwrappedRep6 (g ∘ symPerm σ false) i h a b ↔ IsUnwrappedRep6 g (σ i) h a b := by
  have hev : (g ∘ symPerm σ false) ⟨2 * i.val, by omega⟩ = g ⟨2 * (σ i).val, by omega⟩ := by
    simp only [Function.comp_apply, symPerm_false_even]
  have hod : (g ∘ symPerm σ false) ⟨2 * i.val + 1, by omega⟩ = g ⟨2 * (σ i).val + 1, by omega⟩ := by
    simp only [Function.comp_apply, symPerm_false_odd]
  unfold IsUnwrappedRep6 IsUnwrappedRep cLo cHi pairGcd
  rw [hev, hod]

theorem Hstar_perm_eq {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (σ : Equiv.Perm (Fin 3)) (h : ℕ) :
    Hstar (g ∘ symPerm σ false) F h = Hstar g F h := by
  have h0 : g 1 = g 0 + δ := hS.step 0
  have h1 : g 3 = g 2 + δ := hS.step 1
  have h2 : g 5 = g 4 + δ := hS.step 2
  have hσ := mem_s3Perms σ
  simp only [s3Perms, List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold Hstar <;> simp only [Function.comp_apply]
  all_goals
    (simp only [show symPerm 1 false 0 = 0 by decide, show symPerm 1 false 2 = 2 by decide,
      show symPerm 1 false 5 = 5 by decide,
      show symPerm (Equiv.swap 0 1) false 0 = 2 by decide, show symPerm (Equiv.swap 0 1) false 2 = 0 by decide,
      show symPerm (Equiv.swap 0 1) false 5 = 5 by decide,
      show symPerm (Equiv.swap 0 2) false 0 = 4 by decide, show symPerm (Equiv.swap 0 2) false 2 = 2 by decide,
      show symPerm (Equiv.swap 0 2) false 5 = 1 by decide,
      show symPerm (Equiv.swap 1 2) false 0 = 0 by decide, show symPerm (Equiv.swap 1 2) false 2 = 4 by decide,
      show symPerm (Equiv.swap 1 2) false 5 = 3 by decide,
      show symPerm (Equiv.swap 0 1 * Equiv.swap 1 2) false 0 = 2 by decide,
      show symPerm (Equiv.swap 0 1 * Equiv.swap 1 2) false 2 = 4 by decide,
      show symPerm (Equiv.swap 0 1 * Equiv.swap 1 2) false 5 = 1 by decide,
      show symPerm (Equiv.swap 1 2 * Equiv.swap 0 1) false 0 = 4 by decide,
      show symPerm (Equiv.swap 1 2 * Equiv.swap 0 1) false 2 = 0 by decide,
      show symPerm (Equiv.swap 1 2 * Equiv.swap 0 1) false 5 = 3 by decide]; try omega)

private theorem subsingleton_ncard_le_one {S : Set ℕ} (hS : S.Subsingleton) : S.ncard ≤ 1 := by
  rcases hS.eq_empty_or_singleton with rfl | ⟨a, rfl⟩ <;> simp

private theorem matchedPair_ne_of_ne {i j : Fin 3} (hij : i ≠ j) : matchedPair i ≠ matchedPair j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private theorem mem_matchedPair_or_of_ne_zero {p_out p_in : Fin 3} (hpout0 : p_out ≠ 0)
    (hpin0 : p_in ≠ 0) (hpne : p_out ≠ p_in) {v : Fin 6} (hv : 2 ≤ v.val) :
    v ∈ matchedPair p_out ∨ v ∈ matchedPair p_in := by
  fin_cases p_out <;> fin_cases p_in <;> fin_cases v <;> simp_all [matchedPair, matchedPairK]

theorem Hsub_perm_eq {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (σ : Equiv.Perm (Fin 3)) (h : ℕ) :
    Hsub (g ∘ symPerm σ false) F δ h = Hsub g F δ h := by
  unfold Hsub; rw [Hstar_perm_eq hS σ h]

theorem Hstar_injective {g : Fin 6 → ℕ} {F : ℤ} {h₁ h₂ : ℕ}
    (heq : Hstar g F h₁ = Hstar g F h₂) : h₁ = h₂ := by
  unfold Hstar at heq; omega

theorem Hsub_injective {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ h₂ : ℕ}
    (heq : Hsub g F δ h₁ = Hsub g F δ h₂) : h₁ = h₂ := by
  unfold Hsub Hstar at heq; omega

/-! ### Running-text claim 1 (Sec. 4): Boundary pair-quadruple bound (`≤ 6`) -/

/-- Every `h ∈ pairQuadSlot g 0` has a unique unwrapped representation `h = a g₀ + b g₁` with `a, b ≥ 1`. -/
theorem pairQuadSlot0_rep {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hh : h ∈ pairQuadSlot g 0) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ IsUnwrappedRep6 g 0 h a b := by
  have hcomp : matchedPair 0 ∈ compPartition g h := by rw [hh]; simp
  have hother : (Finset.univ \ matchedPair 0) ∈ compPartition g h := by rw [hh]; simp
  obtain ⟨⟨a, b⟩, ⟨hrep, ha, hb⟩, _⟩ := pair_component_rep hS 0 hcomp
    ⟨Finset.univ \ matchedPair 0, hother, by decide⟩
  exact ⟨a, b, ha, hb, hrep⟩

private theorem pairQuadSlot0_boundary_le_2 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
    {h : ℕ | h ∈ pairQuadSlot g 0 ∧ ¬ IsSpecialFourSum g h ∧
      ∃ a b : ℕ, IsUnwrappedRep6 g 0 h a b ∧ (a = 1 ∨ b = 1)}.ncard ≤ 2 := by
  set Sa : Set ℕ := {h | h ∈ pairQuadSlot g 0 ∧ ∃ b : ℕ, IsUnwrappedRep6 g 0 h 1 b}
  set Sb : Set ℕ := {h | h ∈ pairQuadSlot g 0 ∧ ∃ a : ℕ, IsUnwrappedRep6 g 0 h a 1}
  have hSa_sub : Sa.Subsingleton := by
    intro h₁ ⟨hp₁, b₁, hr₁⟩ h₂ ⟨hp₂, b₂, hr₂⟩
    have hlt_contra : ∀ (u v bu bv : ℕ), u ∈ pairQuadSlot g 0 → v ∈ pairQuadSlot g 0 →
        bu < bv → 1 * g 0 + bu * g 1 = u → 1 * g 0 + bv * g 1 = v → False := by
      intro u v bu bv hpu hpv hlt hu hv
      have h2u : IntMem H ((u : ℤ) - g 2) :=
        hS.generates ▸ mem_rosales_of_mem_compPartition (by rw [hpu]; simp : (Finset.univ \ matchedPair 0) ∈ compPartition g u) (i := 2) (by decide)
      obtain ⟨r, hr, hreq⟩ := h2u
      have hface : IntMem H ((v : ℤ) - g 1 - g 2) := by
        refine ⟨r + (bv - bu - 1) * g 1, H.add_mem hr (mul_gen_mem hS _ 1), ?_⟩
        have h1 : (bv - bu - 1) * g 1 + g 1 + bu * g 1 = bv * g 1 := by
          have : bv - bu - 1 + 1 + bu = bv := by omega
          calc _ = (bv - bu - 1 + 1 + bu) * g 1 := by ring
            _ = bv * g 1 := by rw [this]
        omega
      exact no_edge_between_distinct_comps (by rw [hpv]; simp : matchedPair 0 ∈ compPartition g v)
        (by rw [hpv]; simp : (Finset.univ \ matchedPair 0) ∈ compPartition g v) (by decide)
        (i := 1) (j := 2) (by decide) (by decide)
        ⟨by decide, by rw [signedDivisorFace_pair_iff _ g v (by decide), hS.generates]; exact hface⟩
    rcases Nat.lt_trichotomy b₁ b₂ with hlt | rfl | hgt
    · exact absurd (hlt_contra h₁ h₂ b₁ b₂ hp₁ hp₂ hlt hr₁.2.2 hr₂.2.2) id
    · exact hr₁.2.2.symm.trans hr₂.2.2
    · exact absurd (hlt_contra h₂ h₁ b₂ b₁ hp₂ hp₁ hgt hr₂.2.2 hr₁.2.2) id
  have hSb_sub : Sb.Subsingleton := by
    intro h₁ ⟨hp₁, a₁, hr₁⟩ h₂ ⟨hp₂, a₂, hr₂⟩
    have hlt_contra : ∀ (u v au av : ℕ), u ∈ pairQuadSlot g 0 → v ∈ pairQuadSlot g 0 →
        au < av → au * g 0 + 1 * g 1 = u → av * g 0 + 1 * g 1 = v → False := by
      intro u v au av hpu hpv hlt hu hv
      have h2u : IntMem H ((u : ℤ) - g 2) :=
        hS.generates ▸ mem_rosales_of_mem_compPartition (by rw [hpu]; simp : (Finset.univ \ matchedPair 0) ∈ compPartition g u) (i := 2) (by decide)
      obtain ⟨r, hr, hreq⟩ := h2u
      have hface : IntMem H ((v : ℤ) - g 0 - g 2) := by
        refine ⟨r + (av - au - 1) * g 0, H.add_mem hr (mul_gen_mem hS _ 0), ?_⟩
        have h1 : (av - au - 1) * g 0 + g 0 + au * g 0 = av * g 0 := by
          have : av - au - 1 + 1 + au = av := by omega
          calc _ = (av - au - 1 + 1 + au) * g 0 := by ring
            _ = av * g 0 := by rw [this]
        omega
      exact no_edge_between_distinct_comps (by rw [hpv]; simp : matchedPair 0 ∈ compPartition g v)
        (by rw [hpv]; simp : (Finset.univ \ matchedPair 0) ∈ compPartition g v) (by decide)
        (i := 0) (j := 2) (by decide) (by decide)
        ⟨by decide, by rw [signedDivisorFace_pair_iff _ g v (by decide), hS.generates]; exact hface⟩
    rcases Nat.lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · exact absurd (hlt_contra h₁ h₂ a₁ a₂ hp₁ hp₂ hlt hr₁.2.2 hr₂.2.2) id
    · exact hr₁.2.2.symm.trans hr₂.2.2
    · exact absurd (hlt_contra h₂ h₁ a₂ a₁ hp₂ hp₁ hgt hr₂.2.2 hr₁.2.2) id
  have hsub : {h : ℕ | h ∈ pairQuadSlot g 0 ∧ ¬ IsSpecialFourSum g h ∧
      ∃ a b : ℕ, IsUnwrappedRep6 g 0 h a b ∧ (a = 1 ∨ b = 1)} ⊆ Sa ∪ Sb := by
    rintro h ⟨hp, _, a, b, hr, rfl | rfl⟩
    · exact Or.inl ⟨hp, b, hr⟩
    · exact Or.inr ⟨hp, a, hr⟩
  have hfin : (Sa ∪ Sb).Finite := hSa_sub.finite.union hSb_sub.finite
  calc {h : ℕ | h ∈ pairQuadSlot g 0 ∧ ¬ IsSpecialFourSum g h ∧
        ∃ a b : ℕ, IsUnwrappedRep6 g 0 h a b ∧ (a = 1 ∨ b = 1)}.ncard
      ≤ (Sa ∪ Sb).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ Sa.ncard + Sb.ncard := Set.ncard_union_le Sa Sb
    _ ≤ 1 + 1 := Nat.add_le_add (subsingleton_ncard_le_one hSa_sub) (subsingleton_ncard_le_one hSb_sub)
    _ = 2 := rfl

private theorem isSpecialFourSum_swapPair0_iff {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (i : Fin 3) (h : ℕ) :
    IsSpecialFourSum (g ∘ symPerm (swapPair0 i) false) h ↔ IsSpecialFourSum g h := by
  have h0 : g 1 = g 0 + δ := hS.step 0
  have h1 : g 3 = g 2 + δ := hS.step 1
  have h2 : g 5 = g 4 + δ := hS.step 2
  fin_cases i
  · have e0 : symPerm (swapPair0 0) false 0 = 0 := by decide
    have e2 : symPerm (swapPair0 0) false 2 = 2 := by decide
    have e3 : symPerm (swapPair0 0) false 3 = 3 := by decide
    have e5 : symPerm (swapPair0 0) false 5 = 5 := by decide
    simp only [IsSpecialFourSum, Function.comp_apply, Fin.zero_eta, e0, e2, e3, e5]
  · have e0 : symPerm (swapPair0 1) false 0 = 2 := by decide
    have e2 : symPerm (swapPair0 1) false 2 = 0 := by decide
    have e3 : symPerm (swapPair0 1) false 3 = 1 := by decide
    have e5 : symPerm (swapPair0 1) false 5 = 5 := by decide
    simp only [IsSpecialFourSum, Function.comp_apply, Fin.mk_one, e0, e2, e3, e5]
    constructor <;> intro hh <;> omega
  · have e0 : symPerm (swapPair0 2) false 0 = 4 := by decide
    have e2 : symPerm (swapPair0 2) false 2 = 2 := by decide
    have e3 : symPerm (swapPair0 2) false 3 = 3 := by decide
    have e5 : symPerm (swapPair0 2) false 5 = 1 := by decide
    simp only [IsSpecialFourSum, Function.comp_apply, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, e0, e2, e3, e5]
    constructor <;> intro hh <;> omega

theorem pair_quad_boundary_le_six_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
    (∀ i : Fin 3,
      {h : ℕ | h ∈ pairQuadSlot g i ∧ ¬ IsSpecialFourSum g h ∧
        ∃ a b : ℕ, IsUnwrappedRep6 g i h a b ∧ (a = 1 ∨ b = 1)}.ncard ≤ 2) ∧
    {h : ℕ | ∃ i : Fin 3, h ∈ pairQuadSlot g i ∧ ¬ IsSpecialFourSum g h ∧
      ∃ a b : ℕ, IsUnwrappedRep6 g i h a b ∧ (a = 1 ∨ b = 1)}.ncard ≤ 6 := by
  let B (i : Fin 3) : Set ℕ :=
    {h : ℕ | h ∈ pairQuadSlot g i ∧ ¬ IsSpecialFourSum g h ∧
      ∃ a b : ℕ, IsUnwrappedRep6 g i h a b ∧ (a = 1 ∨ b = 1)}
  have hBi : ∀ i : Fin 3, (B i).ncard ≤ 2 ∧ (B i).Finite := by
    intro i
    let g' := g ∘ symPerm (swapPair0 i) false
    have hS' := sixConstantStep_perm hS (swapPair0 i)
    have hsub : B i ⊆ {h : ℕ | h ∈ pairQuadSlot g' 0 ∧ ¬ IsSpecialFourSum g' h ∧
        ∃ a b : ℕ, IsUnwrappedRep6 g' 0 h a b ∧ (a = 1 ∨ b = 1)} := by
      rintro h ⟨hp, hnots, a, b, hr, hab1⟩
      refine ⟨(mem_pairQuadSlot_perm_iff g i h).mp hp, ?_, a, b, ?_, hab1⟩
      · exact fun hsp => hnots ((isSpecialFourSum_swapPair0_iff hS i h).mp hsp)
      · exact (isUnwrappedRep6_perm_iff g (swapPair0 i) 0 h a b).mpr (by simpa [swapPair0_apply_zero] using hr)
    have hfin' : {h : ℕ | h ∈ pairQuadSlot g' 0 ∧ ¬ IsSpecialFourSum g' h ∧
        ∃ a b : ℕ, IsUnwrappedRep6 g' 0 h a b ∧ (a = 1 ∨ b = 1)}.Finite := by
      have hc' : HasConductor (AddSubmonoid.closure (Set.range g')) := hS'.generates.symm ▸ hS'.hasConductor
      refine (bettiFinset g' hc').finite_toSet.subset fun h hh => ?_
      rw [Finset.mem_coe, mem_bettiFinset_iff hS'.gen_pos hc']
      have hne : (compPartition g' h).Nonempty := by rw [hh.1]; simp
      have hpos : 0 < h := by
        obtain ⟨A, hA⟩ := hne; obtain ⟨k, hk⟩ := compPartition_nonempty_mem hA
        have hm := intMem_nonneg (mem_rosales_of_mem_compPartition hA hk)
        have hgk : 0 < g' k := hS'.gen_pos k; omega
      exact ⟨hpos, by rw [← compPartition_card_eq_compCount, hh.1]; decide⟩
    exact ⟨(Set.ncard_le_ncard hsub hfin').trans (pairQuadSlot0_boundary_le_2 hS'), hfin'.subset hsub⟩
  have heq : {h : ℕ | ∃ i : Fin 3, h ∈ pairQuadSlot g i ∧ ¬ IsSpecialFourSum g h ∧
      ∃ a b : ℕ, IsUnwrappedRep6 g i h a b ∧ (a = 1 ∨ b = 1)} = B 0 ∪ (B 1 ∪ B 2) := by
    ext h; simp only [Set.mem_setOf_eq, Set.mem_union, B]
    constructor
    · rintro ⟨i, hi⟩; fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
    · rintro (h0 | h1 | h2)
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
  refine ⟨fun i => (hBi i).1, ?_⟩
  rw [heq]
  have h0 := (hBi 0).1; have h1 := (hBi 1).1; have h2 := (hBi 2).1
  calc (B 0 ∪ (B 1 ∪ B 2)).ncard
      ≤ (B 0).ncard + (B 1 ∪ B 2).ncard := Set.ncard_union_le _ _
    _ ≤ (B 0).ncard + ((B 1).ncard + (B 2).ncard) := Nat.add_le_add_left (Set.ncard_union_le _ _) _
    _ ≤ 6 := by omega

/-! ### Running-text claim 2 (Sec. 4): Forbidden pair-quadruple signatures `(0,0,0)` and `(0,1,0)` -/

theorem pair_quad_sig_forbidden_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hh : h ∈ pairQuadSlot g 0) :
    pqSig01 H g h ≠ (false, false, false) ∧
    (pqSig01 H g h = (false, true, false) → h = g 2 + g 5) := by
  have hstep0 : g 1 = g 0 + δ := hS.step 0
  have hstep1 : g 3 = g 2 + δ := hS.step 1
  have hstep2 : g 5 = g 4 + δ := hS.step 2
  have hcomp01 : matchedPair 0 ∈ compPartition g h := by rw [hh]; simp
  have hcompQ : (Finset.univ \ matchedPair 0) ∈ compPartition g h := by rw [hh]; simp
  have hsig_eq : ∀ b1 b2 b3 : Bool, pqSig01 H g h = (b1, b2, b3) →
      (IntMem H ((h : ℤ) - g 2 - g 4) ↔ b1 = true) ∧
      (IntMem H ((h : ℤ) - g 2 - g 5) ↔ b2 = true) ∧
      (IntMem H ((h : ℤ) - g 3 - g 5) ↔ b3 = true) := by
    intro b1 b2 b3 hEq
    classical
    unfold pqSig01 at hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg (fun p => p.2.1) hEq
    have h3 := congrArg (fun p => p.2.2) hEq
    dsimp only at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · rw [← h1]; exact decide_eq_true_iff.symm
    · rw [← h2]; exact decide_eq_true_iff.symm
    · rw [← h3]; exact decide_eq_true_iff.symm
  constructor
  · intro h000
    obtain ⟨h24, h25, h35⟩ := hsig_eq false false false h000
    have hn24 : ¬ IntMem H ((h : ℤ) - g 2 - g 4) := fun hm => by have := h24.mp hm; cases this
    have hn25 : ¬ IntMem H ((h : ℤ) - g 2 - g 5) := fun hm => by have := h25.mp hm; cases this
    have hn35 : ¬ IntMem H ((h : ℤ) - g 3 - g 5) := fun hm => by have := h35.mp hm; cases this
    have hn34 : ¬ IntMem H ((h : ℤ) - g 3 - g 4) := fun hm => hn25 (by convert hm using 1; omega)
    obtain ⟨C, hC⟩ := mem_compPartition_iff.mp hcompQ
    have h2C : (2 : Fin 6) ∈ compVertices g h C := by rw [hC]; decide
    have h4C : (4 : Fin 6) ∈ compVertices g h C := by rw [hC]; decide
    classical
    simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and] at h2C h4C
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (h2C.2.trans h4C.2.symm)
    -- Every step in `C = {2, 3, 4, 5}` stays within `{2, 3}` or within `{4, 5}`!
    have hstay : ∀ (u v : GeneratorGraph.Vertex g h),
        (GeneratorGraph.graph g h).Walk u v →
        (GeneratorGraph.graph g h).connectedComponentMk u = C →
        (u.val = 2 ∨ u.val = 3) → (v.val = 2 ∨ v.val = 3) := by
      intro u v q
      induction q with
      | nil => intro _ hu; exact hu
      | @cons a b c hadj _ ih =>
        intro haC ha23
        have hbC : (GeneratorGraph.graph g h).connectedComponentMk b = C :=
          (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans haC
        have hb_mem : b.val ∈ Finset.univ \ matchedPair 0 := by
          rw [← hC]; simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨b.property, hbC⟩
        have hb_cases : b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 := by
          rcases b with ⟨bv, _⟩
          fin_cases bv <;> simp_all [matchedPair, matchedPairK]
        have hb23 : b.val = 2 ∨ b.val = 3 := by
          rcases hb_cases with hb2 | hb3 | hb4 | hb5
          · exact Or.inl hb2
          · exact Or.inr hb3
          · exfalso
            have hab : a.val ≠ b.val := fun hEq => hadj.1 (Subtype.ext hEq)
            have hface : IntMem H ((h : ℤ) - g a.val - g b.val) :=
              hS.generates ▸ (signedDivisorFace_pair_iff _ g h hab).mp hadj.2
            rcases ha23 with ha2 | ha3
            · rw [ha2, hb4] at hface; exact hn24 hface
            · rw [ha3, hb4] at hface; exact hn34 hface
          · exfalso
            have hab : a.val ≠ b.val := fun hEq => hadj.1 (Subtype.ext hEq)
            have hface : IntMem H ((h : ℤ) - g a.val - g b.val) :=
              hS.generates ▸ (signedDivisorFace_pair_iff _ g h hab).mp hadj.2
            rcases ha23 with ha2 | ha3
            · rw [ha2, hb5] at hface; exact hn25 hface
            · rw [ha3, hb5] at hface; exact hn35 hface
        exact ih hbC hb23
    have h423 := hstay ⟨2, h2C.1⟩ ⟨4, h4C.1⟩ p h2C.2 (Or.inl rfl)
    rcases h423 with h | h <;> exact absurd h (by simp)
  · intro h010
    obtain ⟨h24, h25, h35⟩ := hsig_eq false true false h010
    have hn24 : ¬ IntMem H ((h : ℤ) - g 2 - g 4) := fun hm => by have := h24.mp hm; cases this
    have hm25 : IntMem H ((h : ℤ) - g 2 - g 5) := h25.mpr rfl
    have hn35 : ¬ IntMem H ((h : ℤ) - g 3 - g 5) := fun hm => by have := h35.mp hm; cases this
    obtain ⟨u, hu, hueq⟩ := hm25
    by_cases hu0 : u = 0
    · omega
    · exfalso
      have hucl : u ∈ AddSubmonoid.closure (Set.range g) := by rwa [hS.generates]
      obtain ⟨k, hkle, hksub⟩ := exists_gen_le_of_mem_closure hucl hu0
      rw [hS.generates] at hksub
      have hno01 : ∀ i : Fin 6, i = 0 ∨ i = 1 → ¬ IntMem H ((h : ℤ) - g i - g 2) := by
        intro i hi hm
        have hi2 : i ≠ 2 := by rcases hi with rfl | rfl <;> decide
        exact no_edge_between_distinct_comps hcomp01 hcompQ (by decide) (i := i) (j := 2)
          (by rcases hi with rfl | rfl <;> decide) (by decide)
          ⟨hi2, by rw [signedDivisorFace_pair_iff _ g h hi2, hS.generates]; exact hm⟩
      fin_cases k
      · have hle : g 0 ≤ u := hkle
        exact hno01 0 (Or.inl rfl) ⟨u - g 0 + g 5, H.add_mem hksub (hS.gen_mem 5), by omega⟩
      · have hle : g 1 ≤ u := hkle
        exact hno01 1 (Or.inr rfl) ⟨u - g 1 + g 5, H.add_mem hksub (hS.gen_mem 5), by omega⟩
      · have hle : g 2 ≤ u := hkle
        exact hn24 ⟨u - g 2 + g 3, H.add_mem hksub (hS.gen_mem 3), by omega⟩
      · have hle : g 3 ≤ u := hkle
        exact hn35 ⟨u - g 3 + g 2, H.add_mem hksub (hS.gen_mem 2), by omega⟩
      · have hle : g 4 ≤ u := hkle
        exact hn24 ⟨u - g 4 + g 5, H.add_mem hksub (hS.gen_mem 5), by omega⟩
      · have hle : g 5 ≤ u := hkle
        exact hn35 ⟨u - g 5 + g 4, H.add_mem hksub (hS.gen_mem 4), by omega⟩
where
  exists_gen_le_of_mem_closure {g : Fin 6 → ℕ} {n : ℕ}
      (hn : n ∈ AddSubmonoid.closure (Set.range g)) (hne : n ≠ 0) :
      ∃ i : Fin 6, g i ≤ n ∧ n - g i ∈ AddSubmonoid.closure (Set.range g) := by
    induction hn using AddSubmonoid.closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨i, le_rfl, by simp⟩
    | zero => exact absurd rfl hne
    | add x y _ hy ihx ihy =>
      by_cases hx0 : x = 0
      · subst hx0; simpa using ihy (by simpa using hne)
      · obtain ⟨i, hle, hsub⟩ := ihx hx0
        refine ⟨i, le_trans hle (Nat.le_add_right x y), ?_⟩
        rw [Nat.sub_add_comm hle]
        exact (AddSubmonoid.closure (Set.range g)).add_mem hsub hy

/-! ### Dual complement properties on `IsNonBoundaryPQ01` (`a, b ≥ 2`) -/

/-- Exact representation, zero-cross-edge, and membership identities for `H*(h)` and `H_*(h)`
on any non-boundary pair-quadruple element `h ∈ pairQuadSlot g 0` (`a, b ≥ 2`). -/
theorem nonBoundaryPQ01_dual_props {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hnb : IsNonBoundaryPQ01 g h) :
    (∃ u4 u5 v2 v3 : ℕ,
      W03 g F h = (u4 * g 4 + u5 * g 5 : ℕ) ∧
      W05 g F h = (v2 * g 2 + v3 * g 3 : ℕ) ∧
      Hstar g F h = ((v2 + 1) * g 2 + v3 * g 3 : ℕ) ∧
      Hstar g F h = ((u4 + 1) * g 4 + u5 * g 5 : ℕ) ∧
      Hsub g F δ h = (v2 * g 2 + (v3 + 1) * g 3 : ℕ) ∧
      Hsub g F δ h = (u4 * g 4 + (u5 + 1) * g 5 : ℕ)) ∧
    (∀ u ∈ matchedPair 1, ∀ v ∈ matchedPair 2,
      ¬ IntMem H (Hstar g F h - g u - g v) ∧ ¬ IntMem H (Hsub g F δ h - g u - g v)) ∧
    (Hstar g F h - g 0 = F - ((h : ℤ) - g 2 - g 5) ∧
     Hstar g F h - g 1 = F - ((h : ℤ) - g 2 - g 4) ∧
     Hsub g F δ h - g 0 = F - ((h : ℤ) - g 3 - g 5) ∧
     Hsub g F δ h - g 1 = F - ((h : ℤ) - g 2 - g 5)) := by
  have hstep0 : g 1 = g 0 + δ := hS.step 0
  have hstep1 : g 3 = g 2 + δ := hS.step 1
  have hstep2 : g 5 = g 4 + δ := hS.step 2
  obtain ⟨hp, _, a, b, ha2, hb2, hrep⟩ := hnb
  have hab : a * g 0 + b * g 1 = h := hrep.2.2
  have hcomp01 : matchedPair 0 ∈ compPartition g h := by rw [hp]; simp
  have hcompQ : (Finset.univ \ matchedPair 0) ∈ compPartition g h := by rw [hp]; simp
  have hv : ∀ i : Fin 6, IntMem H ((h : ℤ) - g i) := fun i => by
    rw [← hS.generates]
    by_cases hi : i ∈ matchedPair 0
    · exact mem_rosales_of_mem_compPartition hcomp01 hi
    · exact mem_rosales_of_mem_compPartition hcompQ (by simp [hi])
  have hno_edge : ∀ u ∈ matchedPair 0, ∀ v : Fin 6, v ∉ matchedPair 0 →
      ¬ IntMem H ((h : ℤ) - g u - g v) := by
    intro u hu v hv' hm
    have huv : u ≠ v := fun hEq => hv' (hEq ▸ hu)
    exact no_edge_between_distinct_comps hcomp01 hcompQ (by decide) hu (by simp [hv'])
      ⟨huv, by rw [signedDivisorFace_pair_iff _ g h huv, hS.generates]; exact hm⟩
  have hW03_mem : IntMem H (W03 g F h) := by
    have := hS.symmetric.complement_of_gap (hno_edge 0 (by decide) 3 (by decide))
    have heq : F - ((h : ℤ) - g 0 - g 3) = W03 g F h := by unfold W03; ring
    rwa [heq] at this
  have hW05_mem : IntMem H (W05 g F h) := by
    have := hS.symmetric.complement_of_gap (hno_edge 0 (by decide) 5 (by decide))
    have heq : F - ((h : ℤ) - g 0 - g 5) = W05 g F h := by unfold W05; ring
    rwa [heq] at this
  obtain ⟨w03, hw03, hw03eq⟩ := hW03_mem
  obtain ⟨w05, hw05, hw05eq⟩ := hW05_mem
  have hw03_excl : ∀ k : Fin 6, k ≠ 4 → k ≠ 5 → ¬ IntMem H ((w03 : ℤ) - g k) := by
    intro k hk4 hk5 hmk
    have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp_all
    rcases hkc with rfl | rfl | rfl | rfl
    · have : (w03 : ℤ) - g 0 = F - ((h : ℤ) - g 3) := by unfold W03 at hw03eq; omega
      rw [this] at hmk; exact ((hS.symmetric _).mp (hv 3)) hmk
    · have : (w03 : ℤ) - g 1 = F - ((h : ℤ) - g 2) := by unfold W03 at hw03eq; omega
      rw [this] at hmk; exact ((hS.symmetric _).mp (hv 2)) hmk
    · have : (w03 : ℤ) - g 2 = F - ((h : ℤ) - g 1) := by unfold W03 at hw03eq; omega
      rw [this] at hmk; exact ((hS.symmetric _).mp (hv 1)) hmk
    · have : (w03 : ℤ) - g 3 = F - ((h : ℤ) - g 0) := by unfold W03 at hw03eq; omega
      rw [this] at hmk; exact ((hS.symmetric _).mp (hv 0)) hmk
  have hw05_excl : ∀ k : Fin 6, k ≠ 2 → k ≠ 3 → ¬ IntMem H ((w05 : ℤ) - g k) := by
    intro k hk2 hk3 hmk
    have hkc : k = 0 ∨ k = 1 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> simp_all
    rcases hkc with rfl | rfl | rfl | rfl
    · have : (w05 : ℤ) - g 0 = F - ((h : ℤ) - g 5) := by unfold W05 at hw05eq; omega
      rw [this] at hmk; exact ((hS.symmetric _).mp (hv 5)) hmk
    · have : (w05 : ℤ) - g 1 = F - ((h : ℤ) - g 4) := by unfold W05 at hw05eq; omega
      rw [this] at hmk; exact ((hS.symmetric _).mp (hv 4)) hmk
    · have : (w05 : ℤ) - g 4 = F - ((h : ℤ) - g 1) := by unfold W05 at hw05eq; omega
      rw [this] at hmk; exact ((hS.symmetric _).mp (hv 1)) hmk
    · have : (w05 : ℤ) - g 5 = F - ((h : ℤ) - g 0) := by unfold W05 at hw05eq; omega
      rw [this] at hmk; exact ((hS.symmetric _).mp (hv 0)) hmk
  obtain ⟨u4, u5, hu45⟩ := rep_two_gens_of_excludes hS hw03 hw03_excl
  obtain ⟨v2, v3, hv23⟩ := rep_two_gens_of_excludes hS hw05 hw05_excl
  have hshift_up : IntMem H ((h : ℤ) - g 0 + δ) := by
    refine ⟨(a - 2) * g 0 + (b + 1) * g 1, H.add_mem (mul_gen_mem hS _ 0) (mul_gen_mem hS _ 1), ?_⟩
    have ha' : ((a - 2 : ℕ) : ℤ) = (a : ℤ) - 2 := Nat.cast_sub ha2
    have habz : (a : ℤ) * g 0 + (b : ℤ) * g 1 = (h : ℤ) := by exact_mod_cast hab
    push_cast; rw [ha']; nlinarith only [habz, hstep0]
  have hshift_dn : IntMem H ((h : ℤ) - g 1 - δ) := by
    refine ⟨(a + 1) * g 0 + (b - 2) * g 1, H.add_mem (mul_gen_mem hS _ 0) (mul_gen_mem hS _ 1), ?_⟩
    have hb' : ((b - 2 : ℕ) : ℤ) = (b : ℤ) - 2 := Nat.cast_sub hb2
    have habz : (a : ℤ) * g 0 + (b : ℤ) * g 1 = (h : ℤ) := by exact_mod_cast hab
    push_cast; rw [hb']; nlinarith only [habz, hstep0]
  refine ⟨⟨u4, u5, v2, v3, by rw [← hw03eq, hu45], by rw [← hw05eq, hv23], ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have : (v2 + 1) * g 2 + v3 * g 3 = v2 * g 2 + v3 * g 3 + g 2 := by ring
    unfold Hstar; unfold W05 at hw05eq; rw [this, ← hv23]; push_cast; omega
  · have : (u4 + 1) * g 4 + u5 * g 5 = u4 * g 4 + u5 * g 5 + g 4 := by ring
    unfold Hstar; unfold W03 at hw03eq; rw [this, ← hu45]; push_cast; omega
  · have : v2 * g 2 + (v3 + 1) * g 3 = v2 * g 2 + v3 * g 3 + g 3 := by ring
    unfold Hsub Hstar; unfold W05 at hw05eq; rw [this, ← hv23]; push_cast; omega
  · have : u4 * g 4 + (u5 + 1) * g 5 = u4 * g 4 + u5 * g 5 + g 5 := by ring
    unfold Hsub Hstar; unfold W03 at hw03eq; rw [this, ← hu45]; push_cast; omega
  · intro u hu v hv'
    have huc : u = 2 ∨ u = 3 := by
      simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu; exact hu
    have hvc : v = 4 ∨ v = 5 := by
      simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hv'; exact hv'
    constructor
    · rcases huc with rfl | rfl <;> rcases hvc with rfl | rfl
      · have : Hstar g F h - g 2 - g 4 = F - ((h : ℤ) - g 1) := by unfold Hstar; omega
        rw [this]; exact (hS.symmetric _).mp (hv 1)
      · have : Hstar g F h - g 2 - g 5 = F - ((h : ℤ) - g 0) := by unfold Hstar; omega
        rw [this]; exact (hS.symmetric _).mp (hv 0)
      · have : Hstar g F h - g 3 - g 4 = F - ((h : ℤ) - g 0) := by unfold Hstar; omega
        rw [this]; exact (hS.symmetric _).mp (hv 0)
      · have : Hstar g F h - g 3 - g 5 = F - ((h : ℤ) - g 0 + δ) := by unfold Hstar; omega
        rw [this]; exact (hS.symmetric _).mp hshift_up
    · rcases huc with rfl | rfl <;> rcases hvc with rfl | rfl
      · have : Hsub g F δ h - g 2 - g 4 = F - ((h : ℤ) - g 1 - δ) := by unfold Hsub Hstar; omega
        rw [this]; exact (hS.symmetric _).mp hshift_dn
      · have : Hsub g F δ h - g 2 - g 5 = F - ((h : ℤ) - g 1) := by unfold Hsub Hstar; omega
        rw [this]; exact (hS.symmetric _).mp (hv 1)
      · have : Hsub g F δ h - g 3 - g 4 = F - ((h : ℤ) - g 1) := by unfold Hsub Hstar; omega
        rw [this]; exact (hS.symmetric _).mp (hv 1)
      · have : Hsub g F δ h - g 3 - g 5 = F - ((h : ℤ) - g 0) := by unfold Hsub Hstar; omega
        rw [this]; exact (hS.symmetric _).mp (hv 0)
  · refine ⟨by unfold Hstar; omega, by unfold Hstar; omega,
      by unfold Hsub Hstar; omega, by unfold Hsub Hstar; omega⟩

/-! ### Proposition 4.5: Minimal-Multiple Exclusion Across All Three Slots (`|S_pure| ≤ 6`) -/

/-- `minMult6 g idx` is realized by an outside combination of `g j` (`j ≠ idx`), and is the
minimal positive multiple of `g idx` admitting an outside representation. -/
private theorem minMult6_spec {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (idx : Fin 6) :
    1 ≤ minMult6 g idx ∧
    (∃ x : Fin 6 → ℕ, x idx = 0 ∧ minMult6 g idx * g idx = weightedDegree g x) ∧
    (∀ m : ℕ, 1 ≤ m → (∃ x : Fin 6 → ℕ, x idx = 0 ∧ m * g idx = weightedDegree g x) →
      minMult6 g idx ≤ m) := by
  let S : Set ℕ := {m : ℕ | 1 ≤ m ∧ ∃ x : Fin 6 → ℕ, x idx = 0 ∧ m * g idx = weightedDegree g x}
  have hne : S.Nonempty := by
    let j : Fin 6 := if idx = 0 then 1 else 0
    have hji : j ≠ idx := by fin_cases idx <;> decide
    refine ⟨g j, hS.gen_pos j, fun k => if k = j then g idx else 0, by simp [Ne.symm hji], ?_⟩
    unfold weightedDegree
    rw [Finset.sum_eq_single j]
    · simp [Nat.mul_comm]
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hmem := Nat.sInf_mem hne
  exact ⟨hmem.1, hmem.2, fun m hm hx => Nat.sInf_le ⟨hm, hx⟩⟩

/-- Every `h` in `S_pure` that hits a pure multiple of `g 0` (across all 3 slots) satisfies
`H*(h) = minMult6 g 0 * g 0`, with slot-disjoint membership signatures on `(H* - g 2, H* - g 4)`. -/
private theorem pure_hit_g0_unique {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
    {h : ℕ |
      (IsNonBoundaryPQ01 g h ∧ (pqSig01 H g h).1 = true ∧ (pqSig01 H g h).2.1 = false) ∨
      (let g1 := g ∘ symPerm (swapPair0 1) false
       IsNonBoundaryPQ01 g1 h ∧
        (pqSig01 H g1 h = (true, true, true) ∨ pqSig01 H g1 h = (true, true, false)) ∧
        IsPureGenMultiple g1 2 (Hstar g1 F h)) ∨
      (let g2 := g ∘ symPerm (swapPair0 2) false
       IsNonBoundaryPQ01 g2 h ∧
        (pqSig01 H g2 h = (true, true, true) ∨ pqSig01 H g2 h = (true, true, false)) ∧
        IsPureGenMultiple g2 4 (Hstar g2 F h))}.Subsingleton := by
  have hstep0 : g 1 = g 0 + δ := hS.step 0
  have hstep1 : g 3 = g 2 + δ := hS.step 1
  have hstep2 : g 5 = g 4 + δ := hS.step 2
  obtain ⟨hm0_pos, ⟨x0, hx0_0, hx0_eq⟩, hm0_min⟩ := minMult6_spec hS 0
  -- Case 0: slot 0 with signature `(1, 0, *)` -> `H*(h) = minMult6 g 0 * g 0`, `(T, T)` on `(g 2, g 4)`
  have hcase0 : ∀ h, IsNonBoundaryPQ01 g h → (pqSig01 H g h).1 = true → (pqSig01 H g h).2.1 = false →
      Hstar g F h = (minMult6 g 0 * g 0 : ℕ) ∧
      IntMem H (Hstar g F h - g 2) ∧ IntMem H (Hstar g F h - g 4) := by
    intro h hnb h24t h25f
    obtain ⟨⟨u4, u5, v2, v3, _, _, hHs23, hHs45, _, _⟩, _, ⟨h0eq, h1eq, _, _⟩⟩ :=
      nonBoundaryPQ01_dual_props hS hnb
    have hm24 : IntMem H ((h : ℤ) - g 2 - g 4) := by
      classical
      unfold pqSig01 at h24t; exact decide_eq_true_eq.mp h24t
    have hn25 : ¬ IntMem H ((h : ℤ) - g 2 - g 5) := by
      classical
      unfold pqSig01 at h25f; exact decide_eq_false_iff_not.mp h25f
    have hy_mem : IntMem H (Hstar g F h - g 0) := by
      rw [h0eq]; exact hS.symmetric.complement_of_gap hn25
    obtain ⟨y, hyH, hyeq⟩ := hy_mem
    have hcompQ : (Finset.univ \ matchedPair 0) ∈ compPartition g h := by rw [hnb.1]; simp
    have hvQ : ∀ i ∈ ({2, 3, 4, 5} : Finset (Fin 6)), IntMem H ((h : ℤ) - g i) := fun i hi =>
      hS.generates ▸ mem_rosales_of_mem_compPartition hcompQ (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl | rfl | rfl <;> decide)
    have hy_excl : ∀ k : Fin 6, k ≠ 0 → ¬ IntMem H ((y : ℤ) - g k) := by
      intro k hk0 hmk
      have hkc : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> simp_all
      rcases hkc with rfl | rfl | rfl | rfl | rfl
      · have hsub : IntMem H (Hstar g F h - g 1) := by
          obtain ⟨m, hm, hmeq⟩ := hmk; exact ⟨m + g 0, H.add_mem hm (hS.gen_mem 0), by omega⟩
        rw [h1eq] at hsub; exact ((hS.symmetric _).mp hm24) hsub
      · have : (y : ℤ) - g 2 = F - ((h : ℤ) - g 5) := by omega
        rw [this] at hmk; exact ((hS.symmetric _).mp (hvQ 5 (by decide))) hmk
      · have : (y : ℤ) - g 3 = F - ((h : ℤ) - g 4) := by omega
        rw [this] at hmk; exact ((hS.symmetric _).mp (hvQ 4 (by decide))) hmk
      · have : (y : ℤ) - g 4 = F - ((h : ℤ) - g 3) := by omega
        rw [this] at hmk; exact ((hS.symmetric _).mp (hvQ 3 (by decide))) hmk
      · have : (y : ℤ) - g 5 = F - ((h : ℤ) - g 2) := by omega
        rw [this] at hmk; exact ((hS.symmetric _).mp (hvQ 2 (by decide))) hmk
    obtain ⟨m'a, m'b, hym'⟩ := rep_two_gens_of_excludes hS hyH (u := 0) (v := 0) (fun k hk _ => hy_excl k hk)
    set m' := m'a + m'b
    have hy_eq : y = m' * g 0 := by simp only [m', Nat.add_mul]; omega
    have hHs_eq : Hstar g F h = ((m' + 1) * g 0 : ℕ) := by
      have h1 : (((m' + 1) * g 0 : ℕ) : ℤ) = (m' * g 0 : ℕ) + g 0 := by push_cast; ring
      rw [h1, ← hy_eq]; omega
    have hge : minMult6 g 0 ≤ m' + 1 := by
      apply hm0_min (m' + 1) (by omega)
      refine ⟨fun k => if k = 2 then v2 + 1 else if k = 3 then v3 else 0, by simp, ?_⟩
      unfold weightedDegree
      rw [Fin.sum_univ_six]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, zero_add, add_zero]
      have : ((m' + 1) * g 0 : ℤ) = ((v2 + 1) * g 2 + v3 * g 3 : ℕ) := hHs_eq.symm.trans hHs23
      exact_mod_cast this
    have hle : m' + 1 ≤ minMult6 g 0 := by
      by_contra hgt
      have hm_lt : minMult6 g 0 ≤ m' := by omega
      -- Substitute `x0` into `y = m' * g 0` to expose some `g k` (`k ≠ 0`)!
      have hx0_pos : ∃ k : Fin 6, k ≠ 0 ∧ 1 ≤ x0 k := by
        by_contra hno; push Not at hno
        have hzero : weightedDegree g x0 = 0 := by
          unfold weightedDegree; apply Finset.sum_eq_zero; intro k _
          by_cases hk0 : k = 0
          · subst hk0; rw [hx0_0, zero_mul]
          · have hxk0 : x0 k = 0 := by have := hno k hk0; omega
            rw [hxk0, zero_mul]
        have hg0 := hS.gen_pos 0
        have : 1 ≤ minMult6 g 0 * g 0 := Nat.mul_pos hm0_pos hg0
        omega
      obtain ⟨k, hk0, hxk⟩ := hx0_pos
      have hdiff_H : minMult6 g 0 * g 0 - g k ∈ H := by
        let x' : Fin 6 → ℕ := fun j => if j = k then x0 j - 1 else x0 j
        have hdeg : weightedDegree g x' + g k = weightedDegree g x0 := by
          unfold weightedDegree
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have hs : ∑ j ∈ Finset.univ.erase k, x' j * g j = ∑ j ∈ Finset.univ.erase k, x0 j * g j :=
            Finset.sum_congr rfl fun j hj => by simp [x', (Finset.mem_erase.mp hj).1]
          rw [hs]; simp only [x', ↓reduceIte]
          have : (x0 k - 1) * g k + g k = x0 k * g k := by cases h : x0 k with | zero => omega | succ n => simp [Nat.succ_mul]
          omega
        have : minMult6 g 0 * g 0 - g k = weightedDegree g x' := by omega
        rw [this, ← hS.generates]; exact (mem_closure_iff_weightedDegree g).mpr ⟨x', rfl⟩
      apply hy_excl k hk0
      refine ⟨(m' - minMult6 g 0) * g 0 + (minMult6 g 0 * g 0 - g k),
        H.add_mem (mul_gen_mem hS _ 0) hdiff_H, ?_⟩
      have h1 : (m' - minMult6 g 0) * g 0 + minMult6 g 0 * g 0 = m' * g 0 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hm_lt]
      have hgk_le : g k ≤ minMult6 g 0 * g 0 := by
        calc g k ≤ x0 k * g k := Nat.le_mul_of_pos_left _ hxk
          _ ≤ ∑ j : Fin 6, x0 j * g j := Finset.single_le_sum (f := fun j => x0 j * g j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
          _ = minMult6 g 0 * g 0 := hx0_eq.symm
      omega
    have hm_eq : m' + 1 = minMult6 g 0 := le_antisymm hle hge
    refine ⟨by rw [hHs_eq, hm_eq], ?_, ?_⟩
    · refine ⟨v2 * g 2 + v3 * g 3, H.add_mem (mul_gen_mem hS _ 2) (mul_gen_mem hS _ 3), ?_⟩
      rw [hHs23]; push_cast; ring
    · refine ⟨u4 * g 4 + u5 * g 5, H.add_mem (mul_gen_mem hS _ 4) (mul_gen_mem hS _ 5), ?_⟩
      rw [hHs45]; push_cast; ring
  -- Helper for slot 1 (`g1`, `g1 2 = g 0`, `g1 0 = g 2`, `g1 4 = g 4`) and slot 2 (`g2`, `g2 4 = g 0`, `g2 0 = g 4`, `g2 2 = g 2`):
  have hpure_other : ∀ (p_out p_in : Fin 3), p_out ≠ 0 → p_in ≠ 0 → p_out ≠ p_in →
      ∀ (h k : ℕ), 1 ≤ k → Hstar g F h = (k * g 0 : ℕ) →
      ¬ IntMem H (Hstar g F h - g ⟨2 * p_out.val, by omega⟩) →
      ¬ IntMem H (Hstar g F h - g ⟨2 * p_out.val + 1, by omega⟩) →
      IntMem H (Hstar g F h - g ⟨2 * p_in.val, by omega⟩) →
      (∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair p_in, ¬ IntMem H (Hstar g F h - g u - g v)) →
      k = minMult6 g 0 := by
    intro p_out p_in hpout0 hpin0 hpne h k hk1 hHs_k hex0 hex1 hin hno_cross
    set z := k * g 0
    have hzH : z ∈ H := mul_gen_mem hS k 0
    have hz_no : ∀ u : Fin 6, u.val < 2 → ∀ v : Fin 6, 2 ≤ v.val → ¬ hasRosalesEdge g z u v := by
      intro u hu v hv hedge
      have hface : IntMem H ((z : ℤ) - g u - g v) := by
        have := hedge.2; rw [signedDivisorFace_pair_iff _ g z hedge.1, hS.generates] at this; exact this
      have hu0 : u ∈ matchedPair 0 := by fin_cases u <;> simp_all [matchedPair, matchedPairK]
      have hv_or : v ∈ matchedPair p_out ∨ v ∈ matchedPair p_in :=
        mem_matchedPair_or_of_ne_zero hpout0 hpin0 hpne hv
      rcases hv_or with hvout | hvin
      · have hgv : IntMem H ((z : ℤ) - g v) := by
          obtain ⟨m, hm, hmeq⟩ := hface; exact ⟨m + g u, H.add_mem hm (hS.gen_mem u), by omega⟩
        rw [← hHs_k] at hgv
        simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hvout
        rcases hvout with rfl | rfl <;> [exact hex0 hgv; exact hex1 hgv]
      · rw [← hHs_k] at hface
        exact hno_cross u hu0 v hvin hface
    have hz_out : ∃ v : Fin 6, 2 ≤ v.val ∧ IntMem H ((z : ℤ) - g v) := by
      refine ⟨⟨2 * p_in.val, by omega⟩, by have := hpin0; fin_cases p_in <;> simp_all, ?_⟩
      rwa [← hHs_k]
    have hlt_cLo : k < cLo6 g 0 := ((theorem_2_2_nowrap_proved (k := 3) hS hzH hz_no hz_out).1 k 0 (by simp [z])).1
    have hge : minMult6 g 0 ≤ k := by
      obtain ⟨m, hmH, hmeq⟩ := hin
      have hmcl : m ∈ AddSubmonoid.closure (Set.range g) := by rwa [hS.generates]
      obtain ⟨x, hx⟩ := (mem_closure_iff_weightedDegree g).mp hmcl
      have hx_eq : z = weightedDegree g (fun j => if j = ⟨2 * p_in.val, by omega⟩ then x j + 1 else x j) := by
        unfold weightedDegree
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨2 * p_in.val, by omega⟩ : Fin 6))]
        have hs : ∑ j ∈ Finset.univ.erase ⟨2 * p_in.val, by omega⟩, (if j = ⟨2 * p_in.val, by omega⟩ then x j + 1 else x j) * g j =
            ∑ j ∈ Finset.univ.erase ⟨2 * p_in.val, by omega⟩, x j * g j :=
          Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
        rw [hs]; simp only [↓reduceIte]
        have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin 6)) (fun j => x j * g j) (Finset.mem_univ ⟨2 * p_in.val, by omega⟩)
        have : (x ⟨2 * p_in.val, by omega⟩ + 1) * g ⟨2 * p_in.val, by omega⟩ =
            x ⟨2 * p_in.val, by omega⟩ * g ⟨2 * p_in.val, by omega⟩ + g ⟨2 * p_in.val, by omega⟩ := by ring
        have hzm : (z : ℤ) - g ⟨2 * p_in.val, by omega⟩ = (m : ℤ) := by rw [← hHs_k]; exact hmeq.symm
        unfold weightedDegree at hx
        omega
      have hx0 : x 0 = 0 := by
        by_contra hne
        have hpos : 1 ≤ x 0 := by omega
        have hle : g 0 ≤ m := by
          calc g 0 ≤ x 0 * g 0 := Nat.le_mul_of_pos_left _ hpos
            _ ≤ ∑ j : Fin 6, x j * g j := Finset.single_le_sum (f := fun j : Fin 6 => x j * g j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 6))
            _ = m := hx
        let x' : Fin 6 → ℕ := fun j => if j = 0 then x j - 1 else x j
        have hdeg : weightedDegree g x' + g 0 = weightedDegree g x := by
          unfold weightedDegree
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 6)), ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 6))]
          have hs : ∑ j ∈ Finset.univ.erase 0, x' j * g j = ∑ j ∈ Finset.univ.erase 0, x j * g j :=
            Finset.sum_congr rfl fun j hj => by simp [x', (Finset.mem_erase.mp hj).1]
          rw [hs]; simp only [x', ↓reduceIte]
          have : (x 0 - 1) * g 0 + g 0 = x 0 * g 0 := by cases h0 : x 0 with | zero => omega | succ n => simp [Nat.succ_mul]
          omega
        have hm0 : m - g 0 ∈ H := by
          have : m - g 0 = weightedDegree g x' := by omega
          rw [this, ← hS.generates]; exact (mem_closure_iff_weightedDegree g).mpr ⟨x', rfl⟩
        exact hno_cross 0 (by decide) ⟨2 * p_in.val, by omega⟩ (by simp [matchedPair, matchedPairK])
          ⟨m - g 0, hm0, by omega⟩
      have h0ne : (0 : Fin 6) ≠ ⟨2 * p_in.val, by omega⟩ := by fin_cases p_in <;> simp_all
      exact hm0_min k hk1 ⟨fun j => if j = ⟨2 * p_in.val, by omega⟩ then x j + 1 else x j, by simp [h0ne, hx0], hx_eq⟩
    have hle : k ≤ minMult6 g 0 := by
      by_contra hgt
      have hlt : minMult6 g 0 < k := by omega
      -- Substitute `x0` into `z = k * g 0`: cannot use any `v ≥ 2`, so `x0` is pure `g 1`!
      have hx0_only1 : ∀ j : Fin 6, 2 ≤ j.val → x0 j = 0 := by
        intro j hj2
        by_contra hne
        have hpos : 1 ≤ x0 j := by omega
        let x' : Fin 6 → ℕ := fun t => if t = j then x0 t - 1 else x0 t
        have hdeg : weightedDegree g x' + g j = weightedDegree g x0 := by
          unfold weightedDegree
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have hs : ∑ t ∈ Finset.univ.erase j, x' t * g t = ∑ t ∈ Finset.univ.erase j, x0 t * g t :=
            Finset.sum_congr rfl fun t ht => by simp [x', (Finset.mem_erase.mp ht).1]
          rw [hs]; simp only [x', ↓reduceIte]
          have : (x0 j - 1) * g j + g j = x0 j * g j := by cases h : x0 j with | zero => omega | succ n => simp [Nat.succ_mul]
          omega
        have hremH : weightedDegree g x' ∈ H := by rw [← hS.generates]; exact (mem_closure_iff_weightedDegree g).mpr ⟨x', rfl⟩
        have hface : IntMem H ((z : ℤ) - g 0 - g j) := by
          refine ⟨(k - minMult6 g 0 - 1) * g 0 + weightedDegree g x',
            H.add_mem (mul_gen_mem hS _ 0) hremH, ?_⟩
          have h1 : (k - minMult6 g 0 - 1) * g 0 + g 0 + minMult6 g 0 * g 0 = k * g 0 := by
            have : k - minMult6 g 0 - 1 + 1 + minMult6 g 0 = k := by omega
            calc _ = (k - minMult6 g 0 - 1 + 1 + minMult6 g 0) * g 0 := by ring
              _ = k * g 0 := by rw [this]
          omega
        have h0j : (0 : Fin 6) ≠ j := by intro hEq; subst hEq; omega
        exact hz_no 0 (by decide) j hj2 ⟨h0j, by rw [signedDivisorFace_pair_iff _ g z h0j, hS.generates]; exact hface⟩
      have heq1 : minMult6 g 0 * g 0 = x0 1 * g 1 := by
        rw [hx0_eq]; unfold weightedDegree; rw [Fin.sum_univ_six]
        rw [hx0_0, hx0_only1 2 (by decide), hx0_only1 3 (by decide), hx0_only1 4 (by decide), hx0_only1 5 (by decide)]
        simp
      have hdiv : cLo6 g 0 ∣ minMult6 g 0 := by
        have hmul := cLo_mul_eq_cHi_mul (k := 3) g 0
        have hcop := cHi_coprime_cLo (k := 3) hS 0
        have hgcd_pos := pairGcd_pos (k := 3) hS 0
        have hg0_eq : g 0 = cHi6 g 0 * pairGcd6 g 0 := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
        have hg1_eq : g 1 = cLo6 g 0 * pairGcd6 g 0 := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
        have hmul' : minMult6 g 0 * cHi6 g 0 = x0 1 * cLo6 g 0 := by
          apply Nat.eq_of_mul_eq_mul_right hgcd_pos
          calc minMult6 g 0 * cHi6 g 0 * pairGcd6 g 0 = minMult6 g 0 * (cHi6 g 0 * pairGcd6 g 0) := by ring
            _ = minMult6 g 0 * g 0 := by rw [← hg0_eq]
            _ = x0 1 * g 1 := heq1
            _ = x0 1 * (cLo6 g 0 * pairGcd6 g 0) := by rw [hg1_eq]
            _ = x0 1 * cLo6 g 0 * pairGcd6 g 0 := by ring
        exact hcop.symm.dvd_of_dvd_mul_right ⟨x0 1, by linarith⟩
      have hle_cLo : cLo6 g 0 ≤ minMult6 g 0 := Nat.le_of_dvd hm0_pos hdiv
      omega
    exact le_antisymm hle hge
  -- Now package the 3 mutually exclusive signatures `(H* - g 2 ∈ H, H* - g 4 ∈ H)`!
  have hcase1 : ∀ h,
      let g1 := g ∘ symPerm (swapPair0 1) false
      IsNonBoundaryPQ01 g1 h →
      (pqSig01 H g1 h = (true, true, true) ∨ pqSig01 H g1 h = (true, true, false)) →
      IsPureGenMultiple g1 2 (Hstar g1 F h) →
      Hstar g F h = (minMult6 g 0 * g 0 : ℕ) ∧
      ¬ IntMem H (Hstar g F h - g 2) ∧ IntMem H (Hstar g F h - g 4) := by
    intro h g1 hnb hsig ⟨k, hk1, hk_eq⟩
    have hS1 := sixConstantStep_perm hS (swapPair0 1)
    have hHs_eq : Hstar g1 F h = Hstar g F h := Hstar_perm_eq hS (swapPair0 1) h
    have hg1_0 : g1 0 = g 2 := by simp [g1, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 1) false 0 = 2 by decide]
    have hg1_1 : g1 1 = g 3 := by simp [g1, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 1) false 1 = 3 by decide]
    have hg1_2 : g1 2 = g 0 := by simp [g1, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 1) false 2 = 0 by decide]
    have hg1_3 : g1 3 = g 1 := by simp [g1, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 1) false 3 = 1 by decide]
    have hg1_4 : g1 4 = g 4 := by simp [g1, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 1) false 4 = 4 by decide]
    have hg1_5 : g1 5 = g 5 := by simp [g1, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 1) false 5 = 5 by decide]
    obtain ⟨⟨u4, u5, _, _, _, _, _, hHs45, _, _⟩, hnocross, ⟨h0eq, h1eq, _, _⟩⟩ :=
      nonBoundaryPQ01_dual_props hS1 hnb
    have hm24 : IntMem H ((h : ℤ) - g1 2 - g1 4) := by
      classical
      unfold pqSig01 at hsig
      rcases hsig with heq | heq <;> exact decide_eq_true_eq.mp (congrArg Prod.fst heq)
    have hm25 : IntMem H ((h : ℤ) - g1 2 - g1 5) := by
      classical
      unfold pqSig01 at hsig
      rcases hsig with heq | heq <;> exact decide_eq_true_eq.mp (congrArg (fun p => p.2.1) heq)
    have hex2 : ¬ IntMem H (Hstar g F h - g 2) := by
      rw [← hHs_eq, ← hg1_0, h0eq]; exact (hS1.symmetric _).mp hm25
    have hex3 : ¬ IntMem H (Hstar g F h - g 3) := by
      rw [← hHs_eq, ← hg1_1, h1eq]; exact (hS1.symmetric _).mp hm24
    have hin4 : IntMem H (Hstar g F h - g 4) := by
      rw [← hHs_eq, ← hg1_4, hHs45]
      refine ⟨u4 * g1 4 + u5 * g1 5, ?_, ?_⟩
      · rw [hg1_4, hg1_5]; exact H.add_mem (mul_gen_mem hS _ 4) (mul_gen_mem hS _ 5)
      · push_cast; ring
    have hno04 : ∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair 2, ¬ IntMem H (Hstar g F h - g u - g v) := by
      intro u hu v hv
      have hu' : u = 0 ∨ u = 1 := by simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu; exact hu
      have hv' : v = 4 ∨ v = 5 := by simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hv; exact hv
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · have hc := (hnocross 2 (by decide) 4 (by decide)).1; change ¬ IntMem H (Hstar g1 F h - g1 2 - g1 4) at hc; rwa [hHs_eq, hg1_2, hg1_4] at hc
      · have hc := (hnocross 2 (by decide) 5 (by decide)).1; change ¬ IntMem H (Hstar g1 F h - g1 2 - g1 5) at hc; rwa [hHs_eq, hg1_2, hg1_5] at hc
      · have hc := (hnocross 3 (by decide) 4 (by decide)).1; change ¬ IntMem H (Hstar g1 F h - g1 3 - g1 4) at hc; rwa [hHs_eq, hg1_3, hg1_4] at hc
      · have hc := (hnocross 3 (by decide) 5 (by decide)).1; change ¬ IntMem H (Hstar g1 F h - g1 3 - g1 5) at hc; rwa [hHs_eq, hg1_3, hg1_5] at hc
    have hHs_k : Hstar g F h = (k * g 0 : ℕ) := by rw [← hHs_eq, hk_eq, hg1_2]
    have hk_min := hpure_other 1 2 (by decide) (by decide) (by decide) h k hk1 hHs_k hex2 hex3 hin4 hno04
    exact ⟨by rw [hHs_k, hk_min], hex2, hin4⟩
  have hcase2 : ∀ h,
      let g2 := g ∘ symPerm (swapPair0 2) false
      IsNonBoundaryPQ01 g2 h →
      (pqSig01 H g2 h = (true, true, true) ∨ pqSig01 H g2 h = (true, true, false)) →
      IsPureGenMultiple g2 4 (Hstar g2 F h) →
      Hstar g F h = (minMult6 g 0 * g 0 : ℕ) ∧
      IntMem H (Hstar g F h - g 2) ∧ ¬ IntMem H (Hstar g F h - g 4) := by
    intro h g2 hnb hsig ⟨k, hk1, hk_eq⟩
    have hS2 := sixConstantStep_perm hS (swapPair0 2)
    have hHs_eq : Hstar g2 F h = Hstar g F h := Hstar_perm_eq hS (swapPair0 2) h
    have hg2_0 : g2 0 = g 4 := by simp [g2, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 2) false 0 = 4 by decide]
    have hg2_1 : g2 1 = g 5 := by simp [g2, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 2) false 1 = 5 by decide]
    have hg2_2 : g2 2 = g 2 := by simp [g2, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 2) false 2 = 2 by decide]
    have hg2_3 : g2 3 = g 3 := by simp [g2, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 2) false 3 = 3 by decide]
    have hg2_4 : g2 4 = g 0 := by simp [g2, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 2) false 4 = 0 by decide]
    have hg2_5 : g2 5 = g 1 := by simp [g2, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 2) false 5 = 1 by decide]
    obtain ⟨⟨_, _, v2, v3, _, _, hHs23, _, _, _⟩, hnocross, ⟨h0eq, h1eq, _, _⟩⟩ :=
      nonBoundaryPQ01_dual_props hS2 hnb
    have hm24 : IntMem H ((h : ℤ) - g2 2 - g2 4) := by
      classical
      unfold pqSig01 at hsig
      rcases hsig with heq | heq <;> exact decide_eq_true_eq.mp (congrArg Prod.fst heq)
    have hm25 : IntMem H ((h : ℤ) - g2 2 - g2 5) := by
      classical
      unfold pqSig01 at hsig
      rcases hsig with heq | heq <;> exact decide_eq_true_eq.mp (congrArg (fun p => p.2.1) heq)
    have hex4 : ¬ IntMem H (Hstar g F h - g 4) := by
      rw [← hHs_eq, ← hg2_0, h0eq]; exact (hS2.symmetric _).mp hm25
    have hex5 : ¬ IntMem H (Hstar g F h - g 5) := by
      rw [← hHs_eq, ← hg2_1, h1eq]; exact (hS2.symmetric _).mp hm24
    have hin2 : IntMem H (Hstar g F h - g 2) := by
      rw [← hHs_eq, ← hg2_2, hHs23]
      refine ⟨v2 * g2 2 + v3 * g2 3, ?_, ?_⟩
      · rw [hg2_2, hg2_3]; exact H.add_mem (mul_gen_mem hS _ 2) (mul_gen_mem hS _ 3)
      · push_cast; ring
    have hno02 : ∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair 1, ¬ IntMem H (Hstar g F h - g u - g v) := by
      intro u hu v hv
      have hu' : u = 0 ∨ u = 1 := by simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu; exact hu
      have hv' : v = 2 ∨ v = 3 := by simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hv; exact hv
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · have hc := (hnocross 2 (by decide) 4 (by decide)).1; change ¬ IntMem H (Hstar g2 F h - g2 2 - g2 4) at hc; rw [hHs_eq, hg2_2, hg2_4, sub_right_comm] at hc; exact hc
      · have hc := (hnocross 3 (by decide) 4 (by decide)).1; change ¬ IntMem H (Hstar g2 F h - g2 3 - g2 4) at hc; rw [hHs_eq, hg2_3, hg2_4, sub_right_comm] at hc; exact hc
      · have hc := (hnocross 2 (by decide) 5 (by decide)).1; change ¬ IntMem H (Hstar g2 F h - g2 2 - g2 5) at hc; rw [hHs_eq, hg2_2, hg2_5, sub_right_comm] at hc; exact hc
      · have hc := (hnocross 3 (by decide) 5 (by decide)).1; change ¬ IntMem H (Hstar g2 F h - g2 3 - g2 5) at hc; rw [hHs_eq, hg2_3, hg2_5, sub_right_comm] at hc; exact hc
    have hHs_k : Hstar g F h = (k * g 0 : ℕ) := by rw [← hHs_eq, hk_eq, hg2_4]
    have hk_min := hpure_other 2 1 (by decide) (by decide) (by decide) h k hk1 hHs_k hex4 hex5 hin2 hno02
    exact ⟨by rw [hHs_k, hk_min], hin2, hex4⟩
  intro h₁ hh₁ h₂ hh₂
  have h1eq : Hstar g F h₁ = (minMult6 g 0 * g 0 : ℕ) := by
    rcases hh₁ with ⟨hnb, h1, h2⟩ | ⟨hnb, hsig, hp⟩ | ⟨hnb, hsig, hp⟩
    · exact (hcase0 h₁ hnb h1 h2).1
    · exact (hcase1 h₁ hnb hsig hp).1
    · exact (hcase2 h₁ hnb hsig hp).1
  have h2eq : Hstar g F h₂ = (minMult6 g 0 * g 0 : ℕ) := by
    rcases hh₂ with ⟨hnb, h1, h2⟩ | ⟨hnb, hsig, hp⟩ | ⟨hnb, hsig, hp⟩
    · exact (hcase0 h₂ hnb h1 h2).1
    · exact (hcase1 h₂ hnb hsig hp).1
    · exact (hcase2 h₂ hnb hsig hp).1
  exact Hstar_injective (h1eq.trans h2eq.symm)

/-- Mirror of `pure_hit_g0_unique` for odd generator `g 1` via `H_*(h)`. -/
private theorem pure_hit_g1_unique {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
    {h : ℕ |
      (IsNonBoundaryPQ01 g h ∧ pqSig01 H g h = (false, false, true)) ∨
      (let g1 := g ∘ symPerm (swapPair0 1) false
       IsNonBoundaryPQ01 g1 h ∧
        (pqSig01 H g1 h = (true, true, true) ∨ pqSig01 H g1 h = (false, true, true)) ∧
        IsPureGenMultiple g1 3 (Hsub g1 F δ h)) ∨
      (let g2 := g ∘ symPerm (swapPair0 2) false
       IsNonBoundaryPQ01 g2 h ∧
        (pqSig01 H g2 h = (true, true, true) ∨ pqSig01 H g2 h = (false, true, true)) ∧
        IsPureGenMultiple g2 5 (Hsub g2 F δ h))}.Subsingleton := by
  have hstep0 : g 1 = g 0 + δ := hS.step 0
  have hstep1 : g 3 = g 2 + δ := hS.step 1
  have hstep2 : g 5 = g 4 + δ := hS.step 2
  obtain ⟨hm1_pos, ⟨x1, hx1_1, hx1_eq⟩, hm1_min⟩ := minMult6_spec hS 1
  have hcase0 : ∀ h, IsNonBoundaryPQ01 g h → pqSig01 H g h = (false, false, true) →
      Hsub g F δ h = (minMult6 g 1 * g 1 : ℕ) := by
    intro h hnb h001
    obtain ⟨⟨u4, u5, v2, v3, _, _, _, _, hHb23, _⟩, _, ⟨_, _, h0eq, h1eq⟩⟩ :=
      nonBoundaryPQ01_dual_props hS hnb
    have hn25 : ¬ IntMem H ((h : ℤ) - g 2 - g 5) := by
      classical
      unfold pqSig01 at h001
      exact decide_eq_false_iff_not.mp (congrArg (fun p => p.2.1) h001)
    have hm35 : IntMem H ((h : ℤ) - g 3 - g 5) := by
      classical
      unfold pqSig01 at h001
      exact decide_eq_true_eq.mp (congrArg (fun p => p.2.2) h001)
    have hy_mem : IntMem H (Hsub g F δ h - g 1) := by
      rw [h1eq]; exact hS.symmetric.complement_of_gap hn25
    obtain ⟨y, hyH, hyeq⟩ := hy_mem
    have hcompQ : (Finset.univ \ matchedPair 0) ∈ compPartition g h := by rw [hnb.1]; simp
    have hvQ : ∀ i ∈ ({2, 3, 4, 5} : Finset (Fin 6)), IntMem H ((h : ℤ) - g i) := fun i hi =>
      hS.generates ▸ mem_rosales_of_mem_compPartition hcompQ (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl | rfl | rfl <;> decide)
    have hy_excl : ∀ k : Fin 6, k ≠ 1 → ¬ IntMem H ((y : ℤ) - g k) := by
      intro k hk1 hmk
      have hkc : k = 0 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> simp_all
      rcases hkc with rfl | rfl | rfl | rfl | rfl
      · have hsub : IntMem H (Hsub g F δ h - g 0) := by
          obtain ⟨m, hm, hmeq⟩ := hmk; exact ⟨m + g 1, H.add_mem hm (hS.gen_mem 1), by omega⟩
        rw [h0eq] at hsub; exact ((hS.symmetric _).mp hm35) hsub
      · have : (y : ℤ) - g 2 = F - ((h : ℤ) - g 5) := by unfold Hsub Hstar at hyeq; omega
        rw [this] at hmk; exact ((hS.symmetric _).mp (hvQ 5 (by decide))) hmk
      · have : (y : ℤ) - g 3 = F - ((h : ℤ) - g 4) := by unfold Hsub Hstar at hyeq; omega
        rw [this] at hmk; exact ((hS.symmetric _).mp (hvQ 4 (by decide))) hmk
      · have : (y : ℤ) - g 4 = F - ((h : ℤ) - g 3) := by unfold Hsub Hstar at hyeq; omega
        rw [this] at hmk; exact ((hS.symmetric _).mp (hvQ 3 (by decide))) hmk
      · have : (y : ℤ) - g 5 = F - ((h : ℤ) - g 2) := by unfold Hsub Hstar at hyeq; omega
        rw [this] at hmk; exact ((hS.symmetric _).mp (hvQ 2 (by decide))) hmk
    obtain ⟨m'a, m'b, hym'⟩ := rep_two_gens_of_excludes hS hyH (u := 1) (v := 1) (fun k hk _ => hy_excl k hk)
    set m' := m'a + m'b
    have hy_eq : y = m' * g 1 := by simp only [m', Nat.add_mul]; omega
    have hHb_eq : Hsub g F δ h = ((m' + 1) * g 1 : ℕ) := by
      have h1 : (((m' + 1) * g 1 : ℕ) : ℤ) = (m' * g 1 : ℕ) + g 1 := by push_cast; ring
      rw [h1, ← hy_eq]; omega
    have hge : minMult6 g 1 ≤ m' + 1 := by
      apply hm1_min (m' + 1) (by omega)
      refine ⟨fun k => if k = 2 then v2 else if k = 3 then v3 + 1 else 0, by simp, ?_⟩
      unfold weightedDegree; rw [Fin.sum_univ_six]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, zero_add, add_zero]
      have : ((m' + 1) * g 1 : ℤ) = (v2 * g 2 + (v3 + 1) * g 3 : ℕ) := hHb_eq.symm.trans hHb23
      exact_mod_cast this
    have hle : m' + 1 ≤ minMult6 g 1 := by
      by_contra hgt
      have hm_lt : minMult6 g 1 ≤ m' := by omega
      have hx1_pos : ∃ k : Fin 6, k ≠ 1 ∧ 1 ≤ x1 k := by
        by_contra hno; push Not at hno
        have hzero : weightedDegree g x1 = 0 := by
          unfold weightedDegree; apply Finset.sum_eq_zero; intro k _
          by_cases hk1 : k = 1
          · subst hk1; rw [hx1_1, zero_mul]
          · have hxk0 : x1 k = 0 := by have := hno k hk1; omega
            rw [hxk0, zero_mul]
        have : 1 ≤ minMult6 g 1 * g 1 := Nat.mul_pos hm1_pos (hS.gen_pos 1)
        omega
      obtain ⟨k, hk1, hxk⟩ := hx1_pos
      have hdiff_H : minMult6 g 1 * g 1 - g k ∈ H := by
        let x' : Fin 6 → ℕ := fun j => if j = k then x1 j - 1 else x1 j
        have hdeg : weightedDegree g x' + g k = weightedDegree g x1 := by
          unfold weightedDegree
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have hs : ∑ j ∈ Finset.univ.erase k, x' j * g j = ∑ j ∈ Finset.univ.erase k, x1 j * g j :=
            Finset.sum_congr rfl fun j hj => by simp [x', (Finset.mem_erase.mp hj).1]
          rw [hs]; simp only [x', ↓reduceIte]
          have : (x1 k - 1) * g k + g k = x1 k * g k := by cases h : x1 k with | zero => omega | succ n => simp [Nat.succ_mul]
          omega
        have : minMult6 g 1 * g 1 - g k = weightedDegree g x' := by omega
        rw [this, ← hS.generates]; exact (mem_closure_iff_weightedDegree g).mpr ⟨x', rfl⟩
      apply hy_excl k hk1
      refine ⟨(m' - minMult6 g 1) * g 1 + (minMult6 g 1 * g 1 - g k),
        H.add_mem (mul_gen_mem hS _ 1) hdiff_H, ?_⟩
      have h1 : (m' - minMult6 g 1) * g 1 + minMult6 g 1 * g 1 = m' * g 1 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hm_lt]
      have hgk_le : g k ≤ minMult6 g 1 * g 1 := by
        calc g k ≤ x1 k * g k := Nat.le_mul_of_pos_left _ hxk
          _ ≤ ∑ j : Fin 6, x1 j * g j := Finset.single_le_sum (f := fun j => x1 j * g j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
          _ = minMult6 g 1 * g 1 := hx1_eq.symm
      omega
    rw [hHb_eq, le_antisymm hle hge]
  have hpure_other : ∀ (p_out p_in : Fin 3), p_out ≠ 0 → p_in ≠ 0 → p_out ≠ p_in →
      ∀ (h k : ℕ), 1 ≤ k → Hsub g F δ h = (k * g 1 : ℕ) →
      ¬ IntMem H (Hsub g F δ h - g ⟨2 * p_out.val, by omega⟩) →
      ¬ IntMem H (Hsub g F δ h - g ⟨2 * p_out.val + 1, by omega⟩) →
      IntMem H (Hsub g F δ h - g ⟨2 * p_in.val + 1, by omega⟩) →
      (∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair p_in, ¬ IntMem H (Hsub g F δ h - g u - g v)) →
      k = minMult6 g 1 := by
    intro p_out p_in hpout0 hpin0 hpne h k hk1 hHb_k hex0 hex1 hin hno_cross
    set z := k * g 1
    have hzH : z ∈ H := mul_gen_mem hS k 1
    have hz_no : ∀ u : Fin 6, u.val < 2 → ∀ v : Fin 6, 2 ≤ v.val → ¬ hasRosalesEdge g z u v := by
      intro u hu v hv hedge
      have hface : IntMem H ((z : ℤ) - g u - g v) := by
        have := hedge.2; rw [signedDivisorFace_pair_iff _ g z hedge.1, hS.generates] at this; exact this
      have hu0 : u ∈ matchedPair 0 := by fin_cases u <;> simp_all [matchedPair, matchedPairK]
      have hv_or : v ∈ matchedPair p_out ∨ v ∈ matchedPair p_in :=
        mem_matchedPair_or_of_ne_zero hpout0 hpin0 hpne hv
      rcases hv_or with hvout | hvin
      · have hgv : IntMem H ((z : ℤ) - g v) := by
          obtain ⟨m, hm, hmeq⟩ := hface; exact ⟨m + g u, H.add_mem hm (hS.gen_mem u), by omega⟩
        rw [← hHb_k] at hgv
        simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hvout
        rcases hvout with rfl | rfl <;> [exact hex0 hgv; exact hex1 hgv]
      · rw [← hHb_k] at hface
        exact hno_cross u hu0 v hvin hface
    have hz_out : ∃ v : Fin 6, 2 ≤ v.val ∧ IntMem H ((z : ℤ) - g v) := by
      refine ⟨⟨2 * p_in.val + 1, by omega⟩, by fin_cases p_in <;> simp_all, ?_⟩
      rwa [← hHb_k]
    have hlt_cHi : k < cHi6 g 0 := ((theorem_2_2_nowrap_proved (k := 3) hS hzH hz_no hz_out).1 0 k (by simp [z])).2
    have hge : minMult6 g 1 ≤ k := by
      obtain ⟨m, hmH, hmeq⟩ := hin
      have hmcl : m ∈ AddSubmonoid.closure (Set.range g) := by rwa [hS.generates]
      obtain ⟨x, hx⟩ := (mem_closure_iff_weightedDegree g).mp hmcl
      set idx_in : Fin 6 := ⟨2 * p_in.val + 1, by omega⟩
      have hx_eq : z = weightedDegree g (fun j => if j = idx_in then x j + 1 else x j) := by
        unfold weightedDegree
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx_in)]
        have hs : ∑ j ∈ Finset.univ.erase idx_in, (if j = idx_in then x j + 1 else x j) * g j =
            ∑ j ∈ Finset.univ.erase idx_in, x j * g j :=
          Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
        rw [hs]; simp only [↓reduceIte]
        have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin 6)) (fun j => x j * g j) (Finset.mem_univ idx_in)
        have : (x idx_in + 1) * g idx_in = x idx_in * g idx_in + g idx_in := by ring
        have hzm : (z : ℤ) - g idx_in = (m : ℤ) := by rw [← hHb_k]; exact hmeq.symm
        unfold weightedDegree at hx; omega
      have hx1 : x 1 = 0 := by
        by_contra hne
        have hpos : 1 ≤ x 1 := by omega
        let x' : Fin 6 → ℕ := fun j => if j = 1 then x j - 1 else x j
        have hdeg : weightedDegree g x' + g 1 = weightedDegree g x := by
          unfold weightedDegree
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Fin 6)), ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Fin 6))]
          have hs : ∑ j ∈ Finset.univ.erase 1, x' j * g j = ∑ j ∈ Finset.univ.erase 1, x j * g j :=
            Finset.sum_congr rfl fun j hj => by simp [x', (Finset.mem_erase.mp hj).1]
          rw [hs]; simp only [x', ↓reduceIte]
          have : (x 1 - 1) * g 1 + g 1 = x 1 * g 1 := by cases h1 : x 1 with | zero => omega | succ n => simp [Nat.succ_mul]
          omega
        have hm1 : m - g 1 ∈ H := by
          have : m - g 1 = weightedDegree g x' := by omega
          rw [this, ← hS.generates]; exact (mem_closure_iff_weightedDegree g).mpr ⟨x', rfl⟩
        exact hno_cross 1 (by decide) idx_in (by simp [idx_in, matchedPair, matchedPairK])
          ⟨m - g 1, hm1, by omega⟩
      have h1ne : (1 : Fin 6) ≠ idx_in := by fin_cases p_in <;> simp_all [idx_in]
      exact hm1_min k hk1 ⟨fun j => if j = idx_in then x j + 1 else x j, by simp [h1ne, hx1], hx_eq⟩
    have hle : k ≤ minMult6 g 1 := by
      by_contra hgt
      have hlt : minMult6 g 1 < k := by omega
      have hx1_only0 : ∀ j : Fin 6, 2 ≤ j.val → x1 j = 0 := by
        intro j hj2
        by_contra hne
        have hpos : 1 ≤ x1 j := by omega
        let x' : Fin 6 → ℕ := fun t => if t = j then x1 t - 1 else x1 t
        have hdeg : weightedDegree g x' + g j = weightedDegree g x1 := by
          unfold weightedDegree
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have hs : ∑ t ∈ Finset.univ.erase j, x' t * g t = ∑ t ∈ Finset.univ.erase j, x1 t * g t :=
            Finset.sum_congr rfl fun t ht => by simp [x', (Finset.mem_erase.mp ht).1]
          rw [hs]; simp only [x', ↓reduceIte]
          have : (x1 j - 1) * g j + g j = x1 j * g j := by cases h : x1 j with | zero => omega | succ n => simp [Nat.succ_mul]
          omega
        have hremH : weightedDegree g x' ∈ H := by rw [← hS.generates]; exact (mem_closure_iff_weightedDegree g).mpr ⟨x', rfl⟩
        have hface : IntMem H ((z : ℤ) - g 1 - g j) := by
          refine ⟨(k - minMult6 g 1 - 1) * g 1 + weightedDegree g x',
            H.add_mem (mul_gen_mem hS _ 1) hremH, ?_⟩
          have h1 : (k - minMult6 g 1 - 1) * g 1 + g 1 + minMult6 g 1 * g 1 = k * g 1 := by
            have : k - minMult6 g 1 - 1 + 1 + minMult6 g 1 = k := by omega
            calc _ = (k - minMult6 g 1 - 1 + 1 + minMult6 g 1) * g 1 := by ring
              _ = k * g 1 := by rw [this]
          omega
        have h1j : (1 : Fin 6) ≠ j := by intro hEq; subst hEq; omega
        exact hz_no 1 (by decide) j hj2 ⟨h1j, by rw [signedDivisorFace_pair_iff _ g z h1j, hS.generates]; exact hface⟩
      have heq0 : minMult6 g 1 * g 1 = x1 0 * g 0 := by
        rw [hx1_eq]; unfold weightedDegree; rw [Fin.sum_univ_six]
        rw [hx1_1, hx1_only0 2 (by decide), hx1_only0 3 (by decide), hx1_only0 4 (by decide), hx1_only0 5 (by decide)]
        simp
      have hdiv : cHi6 g 0 ∣ minMult6 g 1 := by
        have hcop := cHi_coprime_cLo (k := 3) hS 0
        have hgcd_pos := pairGcd_pos (k := 3) hS 0
        have hg0_eq : g 0 = cHi6 g 0 * pairGcd6 g 0 := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
        have hg1_eq : g 1 = cLo6 g 0 * pairGcd6 g 0 := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
        have hmul' : minMult6 g 1 * cLo6 g 0 = x1 0 * cHi6 g 0 := by
          apply Nat.eq_of_mul_eq_mul_right hgcd_pos
          calc minMult6 g 1 * cLo6 g 0 * pairGcd6 g 0 = minMult6 g 1 * (cLo6 g 0 * pairGcd6 g 0) := by ring
            _ = minMult6 g 1 * g 1 := by rw [← hg1_eq]
            _ = x1 0 * g 0 := heq0
            _ = x1 0 * (cHi6 g 0 * pairGcd6 g 0) := by rw [hg0_eq]
            _ = x1 0 * cHi6 g 0 * pairGcd6 g 0 := by ring
        exact hcop.dvd_of_dvd_mul_right ⟨x1 0, by linarith⟩
      have hle_cHi : cHi6 g 0 ≤ minMult6 g 1 := Nat.le_of_dvd hm1_pos hdiv
      omega
    exact le_antisymm hle hge
  have hcase1 : ∀ h,
      let g1 := g ∘ symPerm (swapPair0 1) false
      IsNonBoundaryPQ01 g1 h →
      (pqSig01 H g1 h = (true, true, true) ∨ pqSig01 H g1 h = (false, true, true)) →
      IsPureGenMultiple g1 3 (Hsub g1 F δ h) →
      Hsub g F δ h = (minMult6 g 1 * g 1 : ℕ) := by
    intro h g1 hnb hsig ⟨k, hk1, hk_eq⟩
    have hS1 := sixConstantStep_perm hS (swapPair0 1)
    have hHb_eq : Hsub g1 F δ h = Hsub g F δ h := Hsub_perm_eq hS (swapPair0 1) h
    have hg1_0 : g1 0 = g 2 := by simp [g1, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 1) false 0 = 2 by decide]
    have hg1_1 : g1 1 = g 3 := by simp [g1, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 1) false 1 = 3 by decide]
    have hg1_2 : g1 2 = g 0 := by simp [g1, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 1) false 2 = 0 by decide]
    have hg1_3 : g1 3 = g 1 := by simp [g1, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 1) false 3 = 1 by decide]
    have hg1_4 : g1 4 = g 4 := by simp [g1, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 1) false 4 = 4 by decide]
    have hg1_5 : g1 5 = g 5 := by simp [g1, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 1) false 5 = 5 by decide]
    obtain ⟨⟨u4, u5, _, _, _, _, _, _, _, hHb45⟩, hnocross, ⟨_, _, h0eq, h1eq⟩⟩ :=
      nonBoundaryPQ01_dual_props hS1 hnb
    have hm25 : IntMem H ((h : ℤ) - g1 2 - g1 5) := by
      classical
      unfold pqSig01 at hsig
      rcases hsig with heq | heq <;> exact decide_eq_true_eq.mp (congrArg (fun p => p.2.1) heq)
    have hm35 : IntMem H ((h : ℤ) - g1 3 - g1 5) := by
      classical
      unfold pqSig01 at hsig
      rcases hsig with heq | heq <;> exact decide_eq_true_eq.mp (congrArg (fun p => p.2.2) heq)
    have hex2 : ¬ IntMem H (Hsub g F δ h - g 2) := by
      rw [← hHb_eq, ← hg1_0, h0eq]; exact (hS1.symmetric _).mp hm35
    have hex3 : ¬ IntMem H (Hsub g F δ h - g 3) := by
      rw [← hHb_eq, ← hg1_1, h1eq]; exact (hS1.symmetric _).mp hm25
    have hin5 : IntMem H (Hsub g F δ h - g 5) := by
      rw [← hHb_eq, ← hg1_5, hHb45]
      refine ⟨u4 * g1 4 + u5 * g1 5, ?_, ?_⟩
      · rw [hg1_4, hg1_5]; exact H.add_mem (mul_gen_mem hS _ 4) (mul_gen_mem hS _ 5)
      · push_cast; ring
    have hno04 : ∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair 2, ¬ IntMem H (Hsub g F δ h - g u - g v) := by
      intro u hu v hv
      have hu' : u = 0 ∨ u = 1 := by simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu; exact hu
      have hv' : v = 4 ∨ v = 5 := by simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hv; exact hv
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · have hc := (hnocross 2 (by decide) 4 (by decide)).2; change ¬ IntMem H (Hsub g1 F δ h - g1 2 - g1 4) at hc; rwa [hHb_eq, hg1_2, hg1_4] at hc
      · have hc := (hnocross 2 (by decide) 5 (by decide)).2; change ¬ IntMem H (Hsub g1 F δ h - g1 2 - g1 5) at hc; rwa [hHb_eq, hg1_2, hg1_5] at hc
      · have hc := (hnocross 3 (by decide) 4 (by decide)).2; change ¬ IntMem H (Hsub g1 F δ h - g1 3 - g1 4) at hc; rwa [hHb_eq, hg1_3, hg1_4] at hc
      · have hc := (hnocross 3 (by decide) 5 (by decide)).2; change ¬ IntMem H (Hsub g1 F δ h - g1 3 - g1 5) at hc; rwa [hHb_eq, hg1_3, hg1_5] at hc
    have hHb_k : Hsub g F δ h = (k * g 1 : ℕ) := by rw [← hHb_eq, hk_eq, hg1_3]
    rw [hHb_k, hpure_other 1 2 (by decide) (by decide) (by decide) h k hk1 hHb_k hex2 hex3 hin5 hno04]
  have hcase2 : ∀ h,
      let g2 := g ∘ symPerm (swapPair0 2) false
      IsNonBoundaryPQ01 g2 h →
      (pqSig01 H g2 h = (true, true, true) ∨ pqSig01 H g2 h = (false, true, true)) →
      IsPureGenMultiple g2 5 (Hsub g2 F δ h) →
      Hsub g F δ h = (minMult6 g 1 * g 1 : ℕ) := by
    intro h g2 hnb hsig ⟨k, hk1, hk_eq⟩
    have hS2 := sixConstantStep_perm hS (swapPair0 2)
    have hHb_eq : Hsub g2 F δ h = Hsub g F δ h := Hsub_perm_eq hS (swapPair0 2) h
    have hg2_0 : g2 0 = g 4 := by simp [g2, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 2) false 0 = 4 by decide]
    have hg2_1 : g2 1 = g 5 := by simp [g2, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 2) false 1 = 5 by decide]
    have hg2_2 : g2 2 = g 2 := by simp [g2, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 2) false 2 = 2 by decide]
    have hg2_3 : g2 3 = g 3 := by simp [g2, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 2) false 3 = 3 by decide]
    have hg2_4 : g2 4 = g 0 := by simp [g2, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 2) false 4 = 0 by decide]
    have hg2_5 : g2 5 = g 1 := by simp [g2, swapPair0, show symPerm (Equiv.swap (0 : Fin 3) 2) false 5 = 1 by decide]
    obtain ⟨⟨_, _, v2, v3, _, _, _, _, hHb23, _⟩, hnocross, ⟨_, _, h0eq, h1eq⟩⟩ :=
      nonBoundaryPQ01_dual_props hS2 hnb
    have hm25 : IntMem H ((h : ℤ) - g2 2 - g2 5) := by
      classical
      unfold pqSig01 at hsig
      rcases hsig with heq | heq <;> exact decide_eq_true_eq.mp (congrArg (fun p => p.2.1) heq)
    have hm35 : IntMem H ((h : ℤ) - g2 3 - g2 5) := by
      classical
      unfold pqSig01 at hsig
      rcases hsig with heq | heq <;> exact decide_eq_true_eq.mp (congrArg (fun p => p.2.2) heq)
    have hex4 : ¬ IntMem H (Hsub g F δ h - g 4) := by
      rw [← hHb_eq, ← hg2_0, h0eq]; exact (hS2.symmetric _).mp hm35
    have hex5 : ¬ IntMem H (Hsub g F δ h - g 5) := by
      rw [← hHb_eq, ← hg2_1, h1eq]; exact (hS2.symmetric _).mp hm25
    have hin3 : IntMem H (Hsub g F δ h - g 3) := by
      rw [← hHb_eq, ← hg2_3, hHb23]
      refine ⟨v2 * g2 2 + v3 * g2 3, ?_, ?_⟩
      · rw [hg2_2, hg2_3]; exact H.add_mem (mul_gen_mem hS _ 2) (mul_gen_mem hS _ 3)
      · push_cast; ring
    have hno02 : ∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair 1, ¬ IntMem H (Hsub g F δ h - g u - g v) := by
      intro u hu v hv
      have hu' : u = 0 ∨ u = 1 := by simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu; exact hu
      have hv' : v = 2 ∨ v = 3 := by simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hv; exact hv
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · have hc := (hnocross 2 (by decide) 4 (by decide)).2; change ¬ IntMem H (Hsub g2 F δ h - g2 2 - g2 4) at hc; rw [hHb_eq, hg2_2, hg2_4, sub_right_comm] at hc; exact hc
      · have hc := (hnocross 3 (by decide) 4 (by decide)).2; change ¬ IntMem H (Hsub g2 F δ h - g2 3 - g2 4) at hc; rw [hHb_eq, hg2_3, hg2_4, sub_right_comm] at hc; exact hc
      · have hc := (hnocross 2 (by decide) 5 (by decide)).2; change ¬ IntMem H (Hsub g2 F δ h - g2 2 - g2 5) at hc; rw [hHb_eq, hg2_2, hg2_5, sub_right_comm] at hc; exact hc
      · have hc := (hnocross 3 (by decide) 5 (by decide)).2; change ¬ IntMem H (Hsub g2 F δ h - g2 3 - g2 5) at hc; rw [hHb_eq, hg2_3, hg2_5, sub_right_comm] at hc; exact hc
    have hHb_k : Hsub g F δ h = (k * g 1 : ℕ) := by rw [← hHb_eq, hk_eq, hg2_5]
    rw [hHb_k, hpure_other 2 1 (by decide) (by decide) (by decide) h k hk1 hHb_k hex4 hex5 hin3 hno02]
  intro h₁ hh₁ h₂ hh₂
  have h1eq : Hsub g F δ h₁ = (minMult6 g 1 * g 1 : ℕ) := by
    rcases hh₁ with ⟨hnb, h001⟩ | ⟨hnb, hsig, hp⟩ | ⟨hnb, hsig, hp⟩
    · exact hcase0 h₁ hnb h001
    · exact hcase1 h₁ hnb hsig hp
    · exact hcase2 h₁ hnb hsig hp
  have h2eq : Hsub g F δ h₂ = (minMult6 g 1 * g 1 : ℕ) := by
    rcases hh₂ with ⟨hnb, h001⟩ | ⟨hnb, hsig, hp⟩ | ⟨hnb, hsig, hp⟩
    · exact hcase0 h₂ hnb h001
    · exact hcase1 h₂ hnb hsig hp
    · exact hcase2 h₂ hnb hsig hp
  exact Hsub_injective (h1eq.trans h2eq.symm)

/-- Proposition 4.5: `|S_pure| ≤ 6` across all three pair-quadruple slots combined. -/
theorem proposition_4_6_c6_minmult_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
    {h : ℕ | InSpureAll H g F δ h}.ncard ≤ 6 := by
  -- Every `h ∈ InSpureAll` belongs to one of 6 subsingleton sets:
  -- `E p` (pure hit of `g (2*p)` via `H*`, `p : Fin 3`) and `O p` (pure hit of `g (2*p+1)` via `H_*`, `p : Fin 3`).
  let E (p : Fin 3) : Set ℕ :=
    let gp := g ∘ symPerm (swapPair0 p) false
    {h : ℕ |
      (IsNonBoundaryPQ01 gp h ∧ (pqSig01 H gp h).1 = true ∧ (pqSig01 H gp h).2.1 = false) ∨
      (let g1 := gp ∘ symPerm (swapPair0 1) false
       IsNonBoundaryPQ01 g1 h ∧
        (pqSig01 H g1 h = (true, true, true) ∨ pqSig01 H g1 h = (true, true, false)) ∧
        IsPureGenMultiple g1 2 (Hstar g1 F h)) ∨
      (let g2 := gp ∘ symPerm (swapPair0 2) false
       IsNonBoundaryPQ01 g2 h ∧
        (pqSig01 H g2 h = (true, true, true) ∨ pqSig01 H g2 h = (true, true, false)) ∧
        IsPureGenMultiple g2 4 (Hstar g2 F h))}
  let O (p : Fin 3) : Set ℕ :=
    let gp := g ∘ symPerm (swapPair0 p) false
    {h : ℕ |
      (IsNonBoundaryPQ01 gp h ∧ pqSig01 H gp h = (false, false, true)) ∨
      (let g1 := gp ∘ symPerm (swapPair0 1) false
       IsNonBoundaryPQ01 g1 h ∧
        (pqSig01 H g1 h = (true, true, true) ∨ pqSig01 H g1 h = (false, true, true)) ∧
        IsPureGenMultiple g1 3 (Hsub g1 F δ h)) ∨
      (let g2 := gp ∘ symPerm (swapPair0 2) false
       IsNonBoundaryPQ01 g2 h ∧
        (pqSig01 H g2 h = (true, true, true) ∨ pqSig01 H g2 h = (false, true, true)) ∧
        IsPureGenMultiple g2 5 (Hsub g2 F δ h))}
  have hE_sub : ∀ p : Fin 3, (E p).Subsingleton := fun p => pure_hit_g0_unique (sixConstantStep_perm hS (swapPair0 p))
  have hO_sub : ∀ p : Fin 3, (O p).Subsingleton := fun p => pure_hit_g1_unique (sixConstantStep_perm hS (swapPair0 p))
  -- Symmetries of `pqSig01`, `IsNonBoundaryPQ01`, `IsPureGenMultiple` when swapping pairs `1 ↔ 2`!
  have hswap12 : ∀ (g' : Fin 6 → ℕ) (h : ℕ), SixConstantStep H g' F δ →
      let g'' := g' ∘ symPerm (Equiv.swap 1 2) false
      (IsNonBoundaryPQ01 g' h ↔ IsNonBoundaryPQ01 g'' h) ∧
      (pqSig01 H g' h = pqSig01 H g'' h) := by
    intro g' h hS' g''
    have h0 : g' 1 = g' 0 + δ := hS'.step 0
    have h1 : g' 3 = g' 2 + δ := hS'.step 1
    have h2 : g' 5 = g' 4 + δ := hS'.step 2
    have hg0 : g'' 0 = g' 0 := by simp [g'', show symPerm (Equiv.swap (1 : Fin 3) 2) false 0 = 0 by decide]
    have hg1 : g'' 1 = g' 1 := by simp [g'', show symPerm (Equiv.swap (1 : Fin 3) 2) false 1 = 1 by decide]
    have hg2 : g'' 2 = g' 4 := by simp [g'', show symPerm (Equiv.swap (1 : Fin 3) 2) false 2 = 4 by decide]
    have hg3 : g'' 3 = g' 5 := by simp [g'', show symPerm (Equiv.swap (1 : Fin 3) 2) false 3 = 5 by decide]
    have hg4 : g'' 4 = g' 2 := by simp [g'', show symPerm (Equiv.swap (1 : Fin 3) 2) false 4 = 2 by decide]
    have hg5 : g'' 5 = g' 3 := by simp [g'', show symPerm (Equiv.swap (1 : Fin 3) 2) false 5 = 3 by decide]
    constructor
    · unfold IsNonBoundaryPQ01
      have hpq : h ∈ pairQuadSlot g' 0 ↔ h ∈ pairQuadSlot g'' 0 := by
        change compPartition g' h = {matchedPair 0, Finset.univ \ matchedPair 0} ↔
          compPartition g'' h = {matchedPair 0, Finset.univ \ matchedPair 0}
        rw [← compPartition_eq_act_iff g' (Equiv.swap 1 2) false]
        have : actPartition (Equiv.swap 1 2) false {matchedPair 0, Finset.univ \ matchedPair 0} =
            {matchedPair 0, Finset.univ \ matchedPair 0} := by decide
        rw [this]
      have hsp : IsSpecialFourSum g' h ↔ IsSpecialFourSum g'' h := by
        simp only [IsSpecialFourSum, hg0, hg2, hg3, hg5]; constructor <;> intro hh <;> omega
      have hrep : ∀ a b, IsUnwrappedRep6 g' 0 h a b ↔ IsUnwrappedRep6 g'' 0 h a b := fun a b => by
        have h00 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
        have := (isUnwrappedRep6_perm_iff g' (Equiv.swap 1 2) 0 h a b).symm
        rw [h00] at this
        exact this
      simp only [hpq, hsp, hrep]
    · classical
      unfold pqSig01
      rw [hg2, hg3, hg4, hg5]
      have e1 : (h : ℤ) - g' 2 - g' 4 = (h : ℤ) - g' 4 - g' 2 := by ring
      have e2 : (h : ℤ) - g' 2 - g' 5 = (h : ℤ) - g' 4 - g' 3 := by omega
      have e3 : (h : ℤ) - g' 3 - g' 5 = (h : ℤ) - g' 5 - g' 3 := by ring
      rw [e1, e2, e3]
  -- Cover `InSpureAll` by `E 0 ∪ E 1 ∪ E 2 ∪ O 0 ∪ O 1 ∪ O 2`!
  have hcov : {h : ℕ | InSpureAll H g F δ h} ⊆
      E 0 ∪ (E 1 ∪ (E 2 ∪ (O 0 ∪ (O 1 ∪ O 2)))) := by
    rintro h ⟨i, hnb, hcases⟩
    -- Notice: for each `i : Fin 3`, check the 4 branches of `InSpure01`!
    fin_cases i
    · -- i = 0: `g ∘ symPerm (swapPair0 0) false = g`
      dsimp only [Fin.zero_eta] at hnb hcases
      have hg0_eq : g ∘ symPerm (swapPair0 0) false = g := by
        funext k; simp only [Function.comp_apply]; congr 1; fin_cases k <;> decide
      rcases hcases with ⟨h1, h2⟩ | h001 | ⟨hsig, hp2 | hp4⟩ | ⟨hsig, hp3 | hp5⟩
      · exact Or.inl (Or.inl ⟨hnb, h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨hnb, h001⟩))))
      · -- pure `g 2` in slot 0 -> lands in `E 1` via `g1 := (g ∘ swap 0 1) ∘ swap 0 1 = g`!
        have heq : (g ∘ symPerm (swapPair0 1) false) ∘ symPerm (swapPair0 1) false = g := by
          funext k; simp only [Function.comp_apply]; congr 1; fin_cases k <;> decide
        rw [hg0_eq] at hnb hsig hp2
        exact Or.inr (Or.inl (Or.inr (Or.inl ⟨by rwa [heq], by rwa [heq], by rwa [heq]⟩)))
      · -- pure `g 4` in slot 0 -> lands in `E 2` via `(g ∘ swap 0 2) ∘ swap 0 2 = g`!
        have heq : (g ∘ symPerm (swapPair0 2) false) ∘ symPerm (swapPair0 2) false = g := by
          funext k; simp only [Function.comp_apply]; congr 1; fin_cases k <;> decide
        rw [hg0_eq] at hnb hsig hp4
        exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨by rwa [heq], by rwa [heq], by rwa [heq]⟩))))
      · -- pure `g 3` in slot 0 -> lands in `O 1`!
        have heq : (g ∘ symPerm (swapPair0 1) false) ∘ symPerm (swapPair0 1) false = g := by
          funext k; simp only [Function.comp_apply]; congr 1; fin_cases k <;> decide
        rw [hg0_eq] at hnb hsig hp3
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨by rwa [heq], by rwa [heq], by rwa [heq]⟩))))))
      · -- pure `g 5` in slot 0 -> lands in `O 2`!
        have heq : (g ∘ symPerm (swapPair0 2) false) ∘ symPerm (swapPair0 2) false = g := by
          funext k; simp only [Function.comp_apply]; congr 1; fin_cases k <;> decide
        rw [hg0_eq] at hnb hsig hp5
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rwa [heq], by rwa [heq], by rwa [heq]⟩))))))
    · -- i = 1: `g1 = g ∘ swap 0 1` (`g1 0 = g 2`, `g1 2 = g 0`, `g1 4 = g 4`)
      set g1 := g ∘ symPerm (swapPair0 1) false
      have heq0 : (g ∘ symPerm (swapPair0 0) false) ∘ symPerm (swapPair0 1) false = g1 := by
        funext k; simp only [Function.comp_apply, g1]; congr 1; fin_cases k <;> decide
      have heq2 : (g ∘ symPerm (swapPair0 2) false) ∘ symPerm (swapPair0 1) false =
          g1 ∘ symPerm (Equiv.swap 1 2) false := by
        funext k; simp only [Function.comp_apply, g1]; congr 1; fin_cases k <;> decide
      have hsw := hswap12 g1 h (sixConstantStep_perm hS (swapPair0 1))
      rcases hcases with ⟨h1, h2⟩ | h001 | ⟨hsig, hp2 | hp4⟩ | ⟨hsig, hp3 | hp5⟩
      · exact Or.inr (Or.inl (Or.inl ⟨hnb, h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨hnb, h001⟩)))))
      · -- pure `g1 2 = g 0` -> lands in `E 0`!
        exact Or.inl (Or.inr (Or.inl ⟨by rwa [heq0], by rwa [heq0], by rwa [heq0]⟩))
      · -- pure `g1 4 = g 4` -> lands in `E 2` (branch 1, where `((g ∘ swap 0 2) ∘ swap 0 1) 2 = g 4`!)
        have hidx : (g1 ∘ symPerm (Equiv.swap 1 2) false) 2 = g1 4 := by
          simp only [Function.comp_apply, show symPerm (Equiv.swap (1 : Fin 3) 2) false 2 = 4 by decide]
        have hHs_sw : Hstar (g1 ∘ symPerm (Equiv.swap 1 2) false) F h = Hstar g1 F h :=
          Hstar_perm_eq (sixConstantStep_perm hS (swapPair0 1)) (Equiv.swap 1 2) h
        refine Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))))
        · rw [heq2]; exact hsw.1.mp hnb
        · rw [heq2, ← hsw.2]; exact hsig
        · rw [heq2, hHs_sw]; obtain ⟨k, hk1, hkeq⟩ := hp4; exact ⟨k, hk1, by rw [hidx]; exact hkeq⟩
      · -- pure `g1 3 = g 1` -> lands in `O 0`!
        exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨by rwa [heq0], by rwa [heq0], by rwa [heq0]⟩)))))
      · -- pure `g1 5 = g 5` -> lands in `O 2` (branch 1)!
        have hidx : (g1 ∘ symPerm (Equiv.swap 1 2) false) 3 = g1 5 := by
          simp only [Function.comp_apply, show symPerm (Equiv.swap (1 : Fin 3) 2) false 3 = 5 by decide]
        have hHb_sw : Hsub (g1 ∘ symPerm (Equiv.swap 1 2) false) F δ h = Hsub g1 F δ h :=
          Hsub_perm_eq (sixConstantStep_perm hS (swapPair0 1)) (Equiv.swap 1 2) h
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))))))
        · rw [heq2]; exact hsw.1.mp hnb
        · rw [heq2, ← hsw.2]; exact hsig
        · rw [heq2, hHb_sw]; obtain ⟨k, hk1, hkeq⟩ := hp5; exact ⟨k, hk1, by rw [hidx]; exact hkeq⟩
    · -- i = 2: `g2 = g ∘ swap 0 2` (`g2 0 = g 4`, `g2 2 = g 2`, `g2 4 = g 0`)
      set g2 := g ∘ symPerm (swapPair0 2) false
      have heq0 : (g ∘ symPerm (swapPair0 0) false) ∘ symPerm (swapPair0 2) false = g2 := by
        funext k; simp only [Function.comp_apply, g2]; congr 1; fin_cases k <;> decide
      have heq1 : (g ∘ symPerm (swapPair0 1) false) ∘ symPerm (swapPair0 2) false =
          g2 ∘ symPerm (Equiv.swap 1 2) false := by
        funext k; simp only [Function.comp_apply, g2]; congr 1; fin_cases k <;> decide
      have hsw := hswap12 g2 h (sixConstantStep_perm hS (swapPair0 2))
      rcases hcases with ⟨h1, h2⟩ | h001 | ⟨hsig, hp2 | hp4⟩ | ⟨hsig, hp3 | hp5⟩
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hnb, h1, h2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hnb, h001⟩)))))
      · -- pure `g2 2 = g 2` -> lands in `E 1` (branch 2, where `((g ∘ swap 0 1) ∘ swap 0 2) 4 = g 2`!)
        have hidx : (g2 ∘ symPerm (Equiv.swap 1 2) false) 4 = g2 2 := by
          simp only [Function.comp_apply, show symPerm (Equiv.swap (1 : Fin 3) 2) false 4 = 2 by decide]
        have hHs_sw : Hstar (g2 ∘ symPerm (Equiv.swap 1 2) false) F h = Hstar g2 F h :=
          Hstar_perm_eq (sixConstantStep_perm hS (swapPair0 2)) (Equiv.swap 1 2) h
        refine Or.inr (Or.inl (Or.inr (Or.inr ⟨?_, ?_, ?_⟩)))
        · rw [heq1]; exact hsw.1.mp hnb
        · rw [heq1, ← hsw.2]; exact hsig
        · rw [heq1, hHs_sw]; obtain ⟨k, hk1, hkeq⟩ := hp2; exact ⟨k, hk1, by rw [hidx]; exact hkeq⟩
      · -- pure `g2 4 = g 0` -> lands in `E 0` (branch 2)!
        exact Or.inl (Or.inr (Or.inr ⟨by rwa [heq0], by rwa [heq0], by rwa [heq0]⟩))
      · -- pure `g2 3 = g 3` -> lands in `O 1` (branch 2)!
        have hidx : (g2 ∘ symPerm (Equiv.swap 1 2) false) 5 = g2 3 := by
          simp only [Function.comp_apply, show symPerm (Equiv.swap (1 : Fin 3) 2) false 5 = 3 by decide]
        have hHb_sw : Hsub (g2 ∘ symPerm (Equiv.swap 1 2) false) F δ h = Hsub g2 F δ h :=
          Hsub_perm_eq (sixConstantStep_perm hS (swapPair0 2)) (Equiv.swap 1 2) h
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨?_, ?_, ?_⟩))))))
        · rw [heq1]; exact hsw.1.mp hnb
        · rw [heq1, ← hsw.2]; exact hsig
        · rw [heq1, hHb_sw]; obtain ⟨k, hk1, hkeq⟩ := hp3; exact ⟨k, hk1, by rw [hidx]; exact hkeq⟩
      · -- pure `g2 5 = g 1` -> lands in `O 0` (branch 2)!
        exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨by rwa [heq0], by rwa [heq0], by rwa [heq0]⟩)))))
  have hfin : (E 0 ∪ (E 1 ∪ (E 2 ∪ (O 0 ∪ (O 1 ∪ O 2))))).Finite :=
    (hE_sub 0).finite.union ((hE_sub 1).finite.union ((hE_sub 2).finite.union
      ((hO_sub 0).finite.union ((hO_sub 1).finite.union (hO_sub 2).finite))))
  have hle := Set.ncard_le_ncard hcov hfin
  have u1 := Set.ncard_union_le (E 0) (E 1 ∪ (E 2 ∪ (O 0 ∪ (O 1 ∪ O 2))))
  have u2 := Set.ncard_union_le (E 1) (E 2 ∪ (O 0 ∪ (O 1 ∪ O 2)))
  have u3 := Set.ncard_union_le (E 2) (O 0 ∪ (O 1 ∪ O 2))
  have u4 := Set.ncard_union_le (O 0) (O 1 ∪ O 2)
  have u5 := Set.ncard_union_le (O 1) (O 2)
  have e0 := subsingleton_ncard_le_one (hE_sub 0)
  have e1 := subsingleton_ncard_le_one (hE_sub 1)
  have e2 := subsingleton_ncard_le_one (hE_sub 2)
  have o0 := subsingleton_ncard_le_one (hO_sub 0)
  have o1 := subsingleton_ncard_le_one (hO_sub 1)
  have o2 := subsingleton_ncard_le_one (hO_sub 2)
  omega

/-! ### Theorem 4.7 and Theorem 1.1(2)–(3) parametrized on Lemmas 4.2–4.4 -/

/-- Exact upstream walk-collapse interface (Lemmas 4.2, 4.3, 4.4 on `IsSameOrientChain`). -/
structure WalkCollapseHyp : Prop where
  opp3 : ∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}, SixConstantStep H g F δ →
    ∃ (m : ℕ) (Cs : Fin m → Set ℕ), m ≤ 3 ∧
      (∀ t, IsSameOrientChain g δ 0 2 (Cs t)) ∧
      (∀ t, ∃ r₀, Cs t ⊆ stepLine δ r₀) ∧
      (∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (Cs t₁) (Cs t₂)) ∧
      (∀ h, h ∈ B0145 g ↔ ∃ t, h ∈ Cs t)
  gaplock : ∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}, SixConstantStep H g F δ →
    ∀ C : Set ℕ, IsSameOrientChain g δ 0 2 C →
      {p : ℕ × ℕ | p.1 ∈ C ∧ IsMaximalWalk (B0145 g) δ p.1 p.2 ∧
        IsUpperStopA H g δ p.1 p.2 1}.ncard ≤ 2 ∧
      {p : ℕ × ℕ | p.1 ∈ C ∧ IsMaximalWalk (B0145 g) δ p.1 p.2}.ncard ≤ 3
  gaplock_dn : ∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}, SixConstantStep H g F δ →
    ∀ C : Set ℕ, IsSameOrientChain g δ 0 2 C →
      {p : ℕ × ℕ | p.1 ∈ C ∧ IsMaximalWalk (B0145 g) δ p.1 p.2 ∧
        IsLowerStopA H g δ p.1 1}.ncard ≤ 2

/-- Every element `y ∈ twoPairSlot g i j` (`i ≠ j`) lies in a unique maximal contiguous walk of
`twoPairSlot g i j`. -/
theorem exists_maximalWalk_containing {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {i j : Fin 3} (hij : i ≠ j) {y : ℕ}
    (hy : y ∈ twoPairSlot g i j) :
    ∃ h₁ K r : ℕ, IsMaximalWalk (twoPairSlot g i j) δ h₁ K ∧ r < K ∧ y = h₁ + r * δ := by
  have hδ := hS.hδ
  have hc : HasConductor (AddSubmonoid.closure (Set.range g)) := hS.generates.symm ▸ hS.hasConductor
  have hfin : (twoPairSlot g i j).Finite := by
    refine (bettiFinset g hc).finite_toSet.subset fun h hh => ?_
    rw [Finset.mem_coe, mem_bettiFinset_iff hS.gen_pos hc]
    have hne : (compPartition g h).Nonempty := by rw [hh]; simp
    have hpos : 0 < h := by
      obtain ⟨A, hA⟩ := hne; obtain ⟨k, hk⟩ := compPartition_nonempty_mem hA
      have hm := intMem_nonneg (mem_rosales_of_mem_compPartition hA hk)
      have hgk := hS.gen_pos k; omega
    have hmpne : matchedPair i ≠ matchedPair j := matchedPair_ne_of_ne hij
    exact ⟨hpos, by rw [← compPartition_card_eq_compCount, hh, Finset.card_pair hmpne]⟩
  -- Walk downward from `y` while staying in `twoPairSlot g i j`
  have hdn : ∀ m, m ∈ twoPairSlot g i j →
      ∃ h₁ r : ℕ, (∀ s ≤ r, h₁ + s * δ ∈ twoPairSlot g i j) ∧
        (∀ h₀, h₀ + δ = h₁ → h₀ ∉ twoPairSlot g i j) ∧ m = h₁ + r * δ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      by_cases hex : ∃ h₀ : ℕ, h₀ + δ = m ∧ h₀ ∈ twoPairSlot g i j
      · obtain ⟨h₀, hh₀, hh₀m⟩ := hex
        obtain ⟨h₁, r, hall, hmin, heq⟩ := ih h₀ (by omega) hh₀m
        refine ⟨h₁, r + 1, fun s hs => ?_, hmin, ?_⟩
        · rcases Nat.lt_or_eq_of_le hs with hlt | rfl
          · exact hall s (by omega)
          · have : h₁ + (r + 1) * δ = m := by rw [Nat.add_mul, one_mul]; omega
            rwa [this]
        · rw [Nat.add_mul, one_mul]; omega
      · push Not at hex
        exact ⟨m, 0, fun s hs => by have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs; rw [hs0, zero_mul, add_zero]; exact hm,
          fun h₀ hh₀ => hex h₀ hh₀, by simp⟩
  obtain ⟨h₁, r₀, hall_dn, hmin_dn, hy_eq⟩ := hdn y hy
  -- Walk upward from `h₁` until leaving finite set `twoPairSlot g i j`
  have hex_out : ∃ K : ℕ, h₁ + K * δ ∉ twoPairSlot g i j := by
    obtain ⟨M, hM⟩ := hfin.bddAbove
    refine ⟨M + 1, fun hmem => ?_⟩
    have hle : h₁ + (M + 1) * δ ≤ M := hM hmem
    have : M + 1 ≤ (M + 1) * δ := Nat.le_mul_of_pos_right _ hδ
    omega
  classical
  set K := Nat.find hex_out
  have hK_out : h₁ + K * δ ∉ twoPairSlot g i j := Nat.find_spec hex_out
  have hK_in : ∀ r < K, h₁ + r * δ ∈ twoPairSlot g i j := fun r hr => by
    by_contra hnot; exact Nat.find_min hex_out hr hnot
  have hr₀_lt : r₀ < K := by
    by_contra hge
    exact hK_out (hall_dn K (by omega))
  exact ⟨h₁, K, r₀, ⟨⟨by omega, hK_in⟩, hmin_dn, hK_out⟩, hr₀_lt, hy_eq⟩

/-- Pair-permutation transfer of `IsSameOrientChain` (`flip = false`). -/
theorem isSameOrientChain_perm_iff (g : Fin 6 → ℕ) (δ : ℕ) (σ : Equiv.Perm (Fin 3))
    (i j : Fin 3) (C : Set ℕ) :
    IsSameOrientChain g δ (σ i) (σ j) C ↔
      IsSameOrientChain (g ∘ symPerm σ false) δ i j C := by
  have hslot : ∀ h, h ∈ twoPairSlot g (σ i) (σ j) ↔ h ∈ twoPairSlot (g ∘ symPerm σ false) i j :=
    mem_twoPairSlot_perm_iff g σ i j
  have hslot_eq : twoPairSlot g (σ i) (σ j) = twoPairSlot (g ∘ symPerm σ false) i j := Set.ext hslot
  unfold IsSameOrientChain SameOrient
  rw [hslot_eq]
  constructor
  · rintro ⟨hsub, hso, hwhole⟩
    refine ⟨hsub, fun h₁ h1 h₂ h2 => ?_, hwhole⟩
    rcases hso h₁ h1 h₂ h2 with rfl | hord
    · exact Or.inl rfl
    · right; intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ r1 r2 r3 r4
      exact hord a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂
        ((isUnwrappedRep6_perm_iff g σ i h₁ a₁ b₁).mp r1)
        ((isUnwrappedRep6_perm_iff g σ j h₁ c₁ d₁).mp r2)
        ((isUnwrappedRep6_perm_iff g σ i h₂ a₂ b₂).mp r3)
        ((isUnwrappedRep6_perm_iff g σ j h₂ c₂ d₂).mp r4)
  · rintro ⟨hsub, hso, hwhole⟩
    refine ⟨hsub, fun h₁ h1 h₂ h2 => ?_, hwhole⟩
    rcases hso h₁ h1 h₂ h2 with rfl | hord
    · exact Or.inl rfl
    · right; intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ r1 r2 r3 r4
      exact hord a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂
        ((isUnwrappedRep6_perm_iff g σ i h₁ a₁ b₁).mpr r1)
        ((isUnwrappedRep6_perm_iff g σ j h₁ c₁ d₁).mpr r2)
        ((isUnwrappedRep6_perm_iff g σ i h₂ a₂ b₂).mpr r3)
        ((isUnwrappedRep6_perm_iff g σ j h₂ c₂ d₂).mpr r4)

/-- Helper: given a pair `(i, j)` with `i ≠ j`, pick a permutation `σ ∈ S₃` with `σ 0 = i, σ 2 = j`
and `σ 1 = absentPair i j`. -/
private theorem exists_perm_02 {i j : Fin 3} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 2 = j ∧ σ 1 = absentPair i j := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨Equiv.swap 1 2, by decide, by decide, by decide⟩
  · exact ⟨1, by decide, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide, by decide, by decide⟩
  · exact absurd rfl hij
  · exact ⟨Equiv.swap 0 1, by decide, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 2, by decide, by decide, by decide⟩
  · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, by decide, by decide, by decide⟩
  · exact absurd rfl hij

/-- Transfer `WalkCollapseHyp` to any distinct pair `(i, j)`! -/
theorem walkCollapse_any_slot {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (hW : WalkCollapseHyp) {i j : Fin 3} (hij : i ≠ j) :
    (∃ (m : ℕ) (Cs : Fin m → Set ℕ), m ≤ 3 ∧
      (∀ t, IsSameOrientChain g δ i j (Cs t)) ∧
      (∀ t, ∃ r₀, Cs t ⊆ stepLine δ r₀) ∧
      (∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (Cs t₁) (Cs t₂)) ∧
      (∀ h, h ∈ twoPairSlot g i j ↔ ∃ t, h ∈ Cs t)) ∧
    (∀ C : Set ℕ, IsSameOrientChain g δ i j C →
      {p : ℕ × ℕ | p.1 ∈ C ∧ IsMaximalWalk (twoPairSlot g i j) δ p.1 p.2}.ncard ≤ 3 ∧
      {p : ℕ × ℕ | p.1 ∈ C ∧ IsMaximalWalk (twoPairSlot g i j) δ p.1 p.2 ∧
        IsUpperStopA H g δ p.1 p.2 (absentPair i j)}.ncard ≤ 2 ∧
      {p : ℕ × ℕ | p.1 ∈ C ∧ IsMaximalWalk (twoPairSlot g i j) δ p.1 p.2 ∧
        IsLowerStopA H g δ p.1 (absentPair i j)}.ncard ≤ 2) := by
  obtain ⟨σ, hσ0, hσ2, hσ1⟩ := exists_perm_02 hij
  let g' := g ∘ symPerm σ false
  have hS' := sixConstantStep_perm hS σ
  have hslot_eq : twoPairSlot g i j = B0145 g' := by
    rw [← hσ0, ← hσ2]; exact Set.ext (mem_twoPairSlot_perm_iff g σ 0 2)
  have hup_eq : ∀ h₁ K, IsUpperStopA H g δ h₁ K (absentPair i j) ↔ IsUpperStopA H g' δ h₁ K 1 := by
    intro h₁ K; unfold IsUpperStopA
    have : g' ⟨2 * (1 : Fin 3).val, by omega⟩ = g ⟨2 * (absentPair i j).val, by omega⟩ := by
      simp only [g', Function.comp_apply, symPerm_false_even, hσ1]
    rw [this]
  have hlo_eq : ∀ h₁, IsLowerStopA H g δ h₁ (absentPair i j) ↔ IsLowerStopA H g' δ h₁ 1 := by
    intro h₁; unfold IsLowerStopA
    have : g' ⟨2 * (1 : Fin 3).val + 1, by omega⟩ = g ⟨2 * (absentPair i j).val + 1, by omega⟩ := by
      simp only [g', Function.comp_apply, symPerm_false_odd, hσ1]
    rw [this]
  constructor
  · obtain ⟨m, Cs, hm3, hch, hln, hdisj, hcov⟩ := hW.opp3 hS'
    refine ⟨m, Cs, hm3, fun t => ?_, hln, hdisj, fun h => by rw [hslot_eq]; exact hcov h⟩
    rw [← hσ0, ← hσ2]; exact (isSameOrientChain_perm_iff g δ σ 0 2 (Cs t)).mpr (hch t)
  · intro C hC
    have hC' : IsSameOrientChain g' δ 0 2 C := by
      rw [← hσ0, ← hσ2] at hC; exact (isSameOrientChain_perm_iff g δ σ 0 2 C).mp hC
    have hg := hW.gaplock hS' C hC'
    have hgd := hW.gaplock_dn hS' C hC'
    simp only [hslot_eq, hup_eq, hlo_eq]
    exact ⟨hg.2, hg.1, hgd⟩

/-- Uniqueness of `(h₁, K)` for two maximal walks in the same set `S` sharing a point, and
finiteness + cardinality bound for a same-orientation chain `C` (`|C| ≤ 3 * Kmax`). -/
private theorem maximalWalk_unique_of_mem {S : Set ℕ} {δ h₁ K₁ h₂ K₂ r₁ r₂ : ℕ}
    (hδ : 0 < δ) (hw₁ : IsMaximalWalk S δ h₁ K₁) (hw₂ : IsMaximalWalk S δ h₂ K₂)
    (hr₁ : r₁ < K₁) (hr₂ : r₂ < K₂) (heq : h₁ + r₁ * δ = h₂ + r₂ * δ) :
    h₁ = h₂ ∧ K₁ = K₂ := by
  have hh : h₁ = h₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hr₂_lt : r₂ < r₁ := by nlinarith only [heq, hlt, hδ]
      have hprev : h₂ = h₁ + (r₁ - r₂) * δ := by
        have : (r₁ - r₂) * δ + r₂ * δ = r₁ * δ := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      have hpre_mem : h₁ + (r₁ - r₂ - 1) * δ ∈ S := hw₁.1.2 _ (by omega)
      have hstep : h₁ + (r₁ - r₂ - 1) * δ + δ = h₂ := by
        have : (r₁ - r₂ - 1) * δ + δ = (r₁ - r₂) * δ := by
          cases h : r₁ - r₂ with | zero => omega | succ n => simp [Nat.succ_mul]
        omega
      exact hw₂.2.1 _ hstep hpre_mem
    · have hr₁_lt : r₁ < r₂ := by nlinarith only [heq, hgt, hδ]
      have hpre_mem : h₂ + (r₂ - r₁ - 1) * δ ∈ S := hw₂.1.2 _ (by omega)
      have hstep : h₂ + (r₂ - r₁ - 1) * δ + δ = h₁ := by
        have : (r₂ - r₁ - 1) * δ + δ = (r₂ - r₁) * δ := by
          cases h : r₂ - r₁ with | zero => omega | succ n => simp [Nat.succ_mul]
        have : (r₂ - r₁) * δ + r₁ * δ = r₂ * δ := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      exact hw₁.2.1 _ hstep hpre_mem
  subst hh
  refine ⟨rfl, ?_⟩
  rcases Nat.lt_trichotomy K₁ K₂ with hlt | rfl | hgt
  · exact absurd (hw₂.1.2 K₁ hlt) hw₁.2.2
  · rfl
  · exact absurd (hw₁.1.2 K₂ hgt) hw₂.2.2

/-- Key `S_main` dual image lemma: for `h ∈ InSmain01 H g F δ h`, the signature is `(1,1,1)`, `(1,1,0)`,
or `(0,1,1)`, and the dual image lands in `twoPairSlot g 1 2` with the exact walk endpoint properties! -/
private theorem smain01_dual_in_B2345 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hsm : InSmain01 H g F δ h) :
    (pqSig01 H g h = (true, true, true) ∧
      ∃ y : ℕ, (y : ℤ) = Hstar g F h ∧ y ∈ twoPairSlot g 1 2 ∧ y + δ ∈ twoPairSlot g 1 2) ∨
    (pqSig01 H g h = (true, true, false) ∧
      ∃ y : ℕ, (y : ℤ) = Hstar g F h ∧ y ∈ twoPairSlot g 1 2 ∧
        IntMem H (((y + δ : ℕ) : ℤ) - g 0)) ∨
    (pqSig01 H g h = (false, true, true) ∧
      ∃ y : ℕ, (y : ℤ) = Hsub g F δ h ∧ y ∈ twoPairSlot g 1 2 ∧
        IntMem H ((y : ℤ) - (δ : ℤ) - g 1)) := by
  obtain ⟨hnb, hnot_sp⟩ := hsm
  obtain ⟨⟨u4, u5, v2, v3, _, _, hHs23, hHs45, hHb23, hHb45⟩, hnocross, ⟨h0eq, h1eq, hb0eq, hb1eq⟩⟩ :=
    nonBoundaryPQ01_dual_props hS hnb
  have hforb := pair_quad_sig_forbidden_proved hS hnb.1
  have hsig_cases : pqSig01 H g h = (true, true, true) ∨
      pqSig01 H g h = (true, true, false) ∨
      pqSig01 H g h = (false, true, true) := by
    rcases h : pqSig01 H g h with ⟨b1, b2, b3⟩
    cases b1 <;> cases b2 <;> cases b3
    · exact absurd h hforb.1
    · exact absurd ⟨hnb, Or.inr (Or.inl h)⟩ hnot_sp
    · exfalso; exact hnb.2.1 (Or.inr (Or.inr (hforb.2 h)))
    · exact Or.inr (Or.inr rfl)
    · exact absurd ⟨hnb, Or.inl ⟨by rw [h], by rw [h]⟩⟩ hnot_sp
    · exact absurd ⟨hnb, Or.inl ⟨by rw [h], by rw [h]⟩⟩ hnot_sp
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  -- Helper: if `x : ℕ` equals `a g 2 + b g 3 = c g 4 + d g 5` with `a, b, c, d ≥ 1`, excludes `g 0, g 1`,
  -- and has zero `{2, 3}`–`{4, 5}` cross-edges, then `x ∈ twoPairSlot g 1 2`!
  have hmem_B2345 : ∀ (x a b c d : ℕ), 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d →
      x = a * g 2 + b * g 3 → x = c * g 4 + d * g 5 →
      ¬ IntMem H ((x : ℤ) - g 0) → ¬ IntMem H ((x : ℤ) - g 1) →
      (∀ u ∈ matchedPair 1, ∀ v ∈ matchedPair 2, ¬ IntMem H ((x : ℤ) - g u - g v)) →
      x ∈ twoPairSlot g 1 2 := by
    intro x a b c d ha hb hc' hd' hx23 hx45 hx0 hx1 hno
    have hv : ∀ i : Fin 6, SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g x {i} ↔
        i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
      intro i
      rw [signedDivisorFace_singleton_iff, hS.generates]
      fin_cases i
      · simp [hx0]
      · simp [hx1]
      · exact ⟨fun _ => Or.inl rfl, fun _ =>
          ⟨(a - 1) * g 2 + b * g 3, H.add_mem (mul_gen_mem hS _ 2) (mul_gen_mem hS _ 3), by
            change (((a - 1) * g 2 + b * g 3 : ℕ) : ℤ) = (x : ℤ) - g 2
            have : (a - 1) * g 2 + g 2 = a * g 2 := by cases a with | zero => omega | succ n => simp [Nat.succ_mul]
            omega⟩⟩
      · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ =>
          ⟨a * g 2 + (b - 1) * g 3, H.add_mem (mul_gen_mem hS _ 2) (mul_gen_mem hS _ 3), by
            change ((a * g 2 + (b - 1) * g 3 : ℕ) : ℤ) = (x : ℤ) - g 3
            have : (b - 1) * g 3 + g 3 = b * g 3 := by cases b with | zero => omega | succ n => simp [Nat.succ_mul]
            omega⟩⟩
      · exact ⟨fun _ => Or.inr (Or.inr (Or.inl rfl)), fun _ =>
          ⟨(c - 1) * g 4 + d * g 5, H.add_mem (mul_gen_mem hS _ 4) (mul_gen_mem hS _ 5), by
            change (((c - 1) * g 4 + d * g 5 : ℕ) : ℤ) = (x : ℤ) - g 4
            have : (c - 1) * g 4 + g 4 = c * g 4 := by cases c with | zero => omega | succ n => simp [Nat.succ_mul]
            omega⟩⟩
      · exact ⟨fun _ => Or.inr (Or.inr (Or.inr rfl)), fun _ =>
          ⟨c * g 4 + (d - 1) * g 5, H.add_mem (mul_gen_mem hS _ 4) (mul_gen_mem hS _ 5), by
            change ((c * g 4 + (d - 1) * g 5 : ℕ) : ℤ) = (x : ℤ) - g 5
            have : (d - 1) * g 5 + g 5 = d * g 5 := by cases d with | zero => omega | succ n => simp [Nat.succ_mul]
            omega⟩⟩
    have he23 : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g x {2, 3} := by
      rw [signedDivisorFace_pair_iff _ g x (by decide), hS.generates]
      refine ⟨(a - 1) * g 2 + (b - 1) * g 3, H.add_mem (mul_gen_mem hS _ 2) (mul_gen_mem hS _ 3), ?_⟩
      have h1 : (a - 1) * g 2 + g 2 = a * g 2 := by cases a with | zero => omega | succ n => simp [Nat.succ_mul]
      have h2 : (b - 1) * g 3 + g 3 = b * g 3 := by cases b with | zero => omega | succ n => simp [Nat.succ_mul]
      omega
    have he45 : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g x {4, 5} := by
      rw [signedDivisorFace_pair_iff _ g x (by decide), hS.generates]
      refine ⟨(c - 1) * g 4 + (d - 1) * g 5, H.add_mem (mul_gen_mem hS _ 4) (mul_gen_mem hS _ 5), ?_⟩
      have h1 : (c - 1) * g 4 + g 4 = c * g 4 := by cases c with | zero => omega | succ n => simp [Nat.succ_mul]
      have h2 : (d - 1) * g 5 + g 5 = d * g 5 := by cases d with | zero => omega | succ n => simp [Nat.succ_mul]
      omega
    have hwalk_div : ∀ (p q : GeneratorGraph.Vertex g x),
        (GeneratorGraph.graph g x).Walk p q → p.val.val / 2 = q.val.val / 2 := by
      intro p q w
      induction w with
      | nil => rfl
      | @cons r s _ hadj _ ih =>
        have hrs : r.val ≠ s.val := fun hEq => hadj.1 (Subtype.ext hEq)
        have hface0 := (signedDivisorFace_pair_iff _ g x hrs).mp hadj.2
        have hface : IntMem H ((x : ℤ) - g r.val - g s.val) := hS.generates ▸ hface0
        have hr := (hv r.val).mp r.property
        have hs := (hv s.val).mp s.property
        have hstep : r.val.val / 2 = s.val.val / 2 := by
          rcases hr with hr | hr | hr | hr <;> rcases hs with hs | hs | hs | hs <;>
            rw [hr, hs] at hface ⊢ <;>
            first
            | decide
            | exact absurd hface (hno 2 (by decide) 4 (by decide))
            | exact absurd hface (hno 2 (by decide) 5 (by decide))
            | exact absurd hface (hno 3 (by decide) 4 (by decide))
            | exact absurd hface (hno 3 (by decide) 5 (by decide))
            | exact absurd (by rw [sub_right_comm]; exact hface) (hno 2 (by decide) 4 (by decide))
            | exact absurd (by rw [sub_right_comm]; exact hface) (hno 3 (by decide) 4 (by decide))
            | exact absurd (by rw [sub_right_comm]; exact hface) (hno 2 (by decide) 5 (by decide))
            | exact absurd (by rw [sub_right_comm]; exact hface) (hno 3 (by decide) 5 (by decide))
        exact hstep.trans ih
    have hcomp_eq : ∀ v : GeneratorGraph.Vertex g x,
        compVertices g x ((GeneratorGraph.graph g x).connectedComponentMk v) =
          if v.val.val / 2 = 1 then matchedPair 1 else matchedPair 2 := by
      intro v
      ext j
      classical
      simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
      have hvc := (hv v.val).mp v.property
      constructor
      · rintro ⟨hjf, hmk⟩
        obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hmk
        have hdiv : j.val / 2 = v.val.val / 2 := hwalk_div ⟨j, hjf⟩ v w
        have hjc := (hv j).mp hjf
        rcases hvc with hv2 | hv3 | hv4 | hv5
        · rw [hv2] at hdiv ⊢
          rcases hjc with rfl | rfl | rfl | rfl <;> first | decide | exact absurd hdiv (by decide)
        · rw [hv3] at hdiv ⊢
          rcases hjc with rfl | rfl | rfl | rfl <;> first | decide | exact absurd hdiv (by decide)
        · rw [hv4] at hdiv ⊢
          rcases hjc with rfl | rfl | rfl | rfl <;> first | decide | exact absurd hdiv (by decide)
        · rw [hv5] at hdiv ⊢
          rcases hjc with rfl | rfl | rfl | rfl <;> first | decide | exact absurd hdiv (by decide)
      · intro hj
        have hj_in : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
          rcases hvc with hv2 | hv3 | hv4 | hv5
          · rw [hv2] at hj; simp only [show (2 : Fin 6).val / 2 = 1 by decide, ↓reduceIte,
              matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl <;> simp
          · rw [hv3] at hj; simp only [show (3 : Fin 6).val / 2 = 1 by decide, ↓reduceIte,
              matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl <;> simp
          · rw [hv4] at hj; simp only [show (4 : Fin 6).val / 2 = 2 by decide, OfNat.ofNat_ne_one, ↓reduceIte,
              matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl <;> simp
          · rw [hv5] at hj; simp only [show (5 : Fin 6).val / 2 = 2 by decide, OfNat.ofNat_ne_one, ↓reduceIte,
              matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl <;> simp
        have hjf : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g x {j} := (hv j).mpr hj_in
        refine ⟨hjf, SimpleGraph.ConnectedComponent.sound ?_⟩
        by_cases hjv : j = v.val
        · have : (⟨j, hjf⟩ : GeneratorGraph.Vertex g x) = v := Subtype.ext hjv
          rw [this]
        · apply SimpleGraph.Adj.reachable
          refine ⟨fun hEq => hjv (congrArg Subtype.val hEq), ?_⟩
          rcases hvc with hv2 | hv3 | hv4 | hv5
          · rw [hv2] at hj hjv ⊢
            simp only [show (2 : Fin 6).val / 2 = 1 by decide, ↓reduceIte,
              matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact absurd rfl hjv
            · rw [Finset.pair_comm]; exact he23
          · rw [hv3] at hj hjv ⊢
            simp only [show (3 : Fin 6).val / 2 = 1 by decide, ↓reduceIte,
              matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact he23
            · exact absurd rfl hjv
          · rw [hv4] at hj hjv ⊢
            simp only [show (4 : Fin 6).val / 2 = 2 by decide, OfNat.ofNat_ne_one, ↓reduceIte,
              matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact absurd rfl hjv
            · rw [Finset.pair_comm]; exact he45
          · rw [hv5] at hj hjv ⊢
            simp only [show (5 : Fin 6).val / 2 = 2 by decide, OfNat.ofNat_ne_one, ↓reduceIte,
              matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact he45
            · exact absurd rfl hjv
    change compPartition g x = {matchedPair 1, matchedPair 2}
    classical
    ext A
    simp only [mem_compPartition_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨C, rfl⟩
      obtain ⟨v, hv'⟩ := C.exists_rep
      have hC : C = (GeneratorGraph.graph g x).connectedComponentMk v := hv'.symm
      rw [hC, hcomp_eq v]; split_ifs <;> simp
    · rintro (rfl | rfl)
      · exact ⟨(GeneratorGraph.graph g x).connectedComponentMk ⟨2, (hv 2).mpr (by simp)⟩, by simp [hcomp_eq]⟩
      · exact ⟨(GeneratorGraph.graph g x).connectedComponentMk ⟨4, (hv 4).mpr (by simp)⟩, by simp [hcomp_eq]⟩
  rcases hsig_cases with h111 | h110 | h011
  · -- `(1, 1, 1)`: both `H*(h)` and `H_*(h)` lie in `twoPairSlot g 1 2`!
    have hm24 : IntMem H ((h : ℤ) - g 2 - g 4) := by
      classical
      unfold pqSig01 at h111; exact decide_eq_true_eq.mp (congrArg Prod.fst h111)
    have hm25 : IntMem H ((h : ℤ) - g 2 - g 5) := by
      classical
      unfold pqSig01 at h111; exact decide_eq_true_eq.mp (congrArg (fun p => p.2.1) h111)
    have hm35 : IntMem H ((h : ℤ) - g 3 - g 5) := by
      classical
      unfold pqSig01 at h111; exact decide_eq_true_eq.mp (congrArg (fun p => p.2.2) h111)
    have hv3_pos : 1 ≤ v3 := by
      by_contra h0; have hv30 : v3 = 0 := by omega
      exact hnot_sp ⟨hnb, Or.inr (Or.inr (Or.inl ⟨Or.inl h111, Or.inl ⟨v2 + 1, by omega, by rw [hHs23, hv30]; simp⟩⟩))⟩
    have hu5_pos : 1 ≤ u5 := by
      by_contra h0; have hu50 : u5 = 0 := by omega
      exact hnot_sp ⟨hnb, Or.inr (Or.inr (Or.inl ⟨Or.inl h111, Or.inr ⟨u4 + 1, by omega, by rw [hHs45, hu50]; simp⟩⟩))⟩
    have hv2_pos : 1 ≤ v2 := by
      by_contra h0; have hv20 : v2 = 0 := by omega
      exact hnot_sp ⟨hnb, Or.inr (Or.inr (Or.inr ⟨Or.inl h111, Or.inl ⟨v3 + 1, by omega, by rw [hHb23, hv20]; simp⟩⟩))⟩
    have hu4_pos : 1 ≤ u4 := by
      by_contra h0; have hu40 : u4 = 0 := by omega
      exact hnot_sp ⟨hnb, Or.inr (Or.inr (Or.inr ⟨Or.inl h111, Or.inr ⟨u5 + 1, by omega, by rw [hHb45, hu40]; simp⟩⟩))⟩
    set y : ℕ := (v2 + 1) * g 2 + v3 * g 3
    have hy_eq : (y : ℤ) = Hstar g F h := hHs23.symm
    have hyd_eq : ((y + δ : ℕ) : ℤ) = Hsub g F δ h := by unfold Hsub; push_cast; omega
    have hy_in : y ∈ twoPairSlot g 1 2 := hmem_B2345 y (v2 + 1) v3 (u4 + 1) u5 (by omega) hv3_pos (by omega) hu5_pos
      rfl (by exact_mod_cast (hy_eq.trans hHs45))
      (by rw [hy_eq, h0eq]; exact (hS.symmetric _).mp hm25)
      (by rw [hy_eq, h1eq]; exact (hS.symmetric _).mp hm24)
      (fun u hu v hv => by rw [hy_eq]; exact (hnocross u hu v hv).1)
    have hyd_in : y + δ ∈ twoPairSlot g 1 2 := hmem_B2345 (y + δ) v2 (v3 + 1) u4 (u5 + 1) hv2_pos (by omega) hu4_pos (by omega)
      (by exact_mod_cast (hyd_eq.trans hHb23)) (by exact_mod_cast (hyd_eq.trans hHb45))
      (by rw [hyd_eq, hb0eq]; exact (hS.symmetric _).mp hm35)
      (by rw [hyd_eq, hb1eq]; exact (hS.symmetric _).mp hm25)
      (fun u hu v hv => by rw [hyd_eq]; exact (hnocross u hu v hv).2)
    exact Or.inl ⟨h111, y, hy_eq, hy_in, hyd_in⟩
  · -- `(1, 1, 0)`: `H*(h) ∈ twoPairSlot g 1 2` and `(H*(h) + δ) - g 0 ∈ H`!
    have hm24 : IntMem H ((h : ℤ) - g 2 - g 4) := by
      classical
      unfold pqSig01 at h110; exact decide_eq_true_eq.mp (congrArg Prod.fst h110)
    have hm25 : IntMem H ((h : ℤ) - g 2 - g 5) := by
      classical
      unfold pqSig01 at h110; exact decide_eq_true_eq.mp (congrArg (fun p => p.2.1) h110)
    have hn35 : ¬ IntMem H ((h : ℤ) - g 3 - g 5) := by
      classical
      unfold pqSig01 at h110; exact decide_eq_false_iff_not.mp (congrArg (fun p => p.2.2) h110)
    have hv3_pos : 1 ≤ v3 := by
      by_contra h0; have hv30 : v3 = 0 := by omega
      exact hnot_sp ⟨hnb, Or.inr (Or.inr (Or.inl ⟨Or.inr h110, Or.inl ⟨v2 + 1, by omega, by rw [hHs23, hv30]; simp⟩⟩))⟩
    have hu5_pos : 1 ≤ u5 := by
      by_contra h0; have hu50 : u5 = 0 := by omega
      exact hnot_sp ⟨hnb, Or.inr (Or.inr (Or.inl ⟨Or.inr h110, Or.inr ⟨u4 + 1, by omega, by rw [hHs45, hu50]; simp⟩⟩))⟩
    set y : ℕ := (v2 + 1) * g 2 + v3 * g 3
    have hy_eq : (y : ℤ) = Hstar g F h := hHs23.symm
    have hy_in : y ∈ twoPairSlot g 1 2 := hmem_B2345 y (v2 + 1) v3 (u4 + 1) u5 (by omega) hv3_pos (by omega) hu5_pos
      rfl (by exact_mod_cast (hy_eq.trans hHs45))
      (by rw [hy_eq, h0eq]; exact (hS.symmetric _).mp hm25)
      (by rw [hy_eq, h1eq]; exact (hS.symmetric _).mp hm24)
      (fun u hu v hv => by rw [hy_eq]; exact (hnocross u hu v hv).1)
    have htopA : IntMem H (((y + δ : ℕ) : ℤ) - g 0) := by
      have : ((y + δ : ℕ) : ℤ) - g 0 = Hsub g F δ h - g 0 := by unfold Hsub; push_cast; omega
      rw [this, hb0eq]; exact hS.symmetric.complement_of_gap hn35
    exact Or.inr (Or.inl ⟨h110, y, hy_eq, hy_in, htopA⟩)
  · -- `(0, 1, 1)`: `H_*(h) ∈ twoPairSlot g 1 2` and `(H_*(h) - δ) - g 1 ∈ H`!
    have hn24 : ¬ IntMem H ((h : ℤ) - g 2 - g 4) := by
      classical
      unfold pqSig01 at h011; exact decide_eq_false_iff_not.mp (congrArg Prod.fst h011)
    have hm25 : IntMem H ((h : ℤ) - g 2 - g 5) := by
      classical
      unfold pqSig01 at h011; exact decide_eq_true_eq.mp (congrArg (fun p => p.2.1) h011)
    have hm35 : IntMem H ((h : ℤ) - g 3 - g 5) := by
      classical
      unfold pqSig01 at h011; exact decide_eq_true_eq.mp (congrArg (fun p => p.2.2) h011)
    have hv2_pos : 1 ≤ v2 := by
      by_contra h0; have hv20 : v2 = 0 := by omega
      exact hnot_sp ⟨hnb, Or.inr (Or.inr (Or.inr ⟨Or.inr h011, Or.inl ⟨v3 + 1, by omega, by rw [hHb23, hv20]; simp⟩⟩))⟩
    have hu4_pos : 1 ≤ u4 := by
      by_contra h0; have hu40 : u4 = 0 := by omega
      exact hnot_sp ⟨hnb, Or.inr (Or.inr (Or.inr ⟨Or.inr h011, Or.inr ⟨u5 + 1, by omega, by rw [hHb45, hu40]; simp⟩⟩))⟩
    set y : ℕ := v2 * g 2 + (v3 + 1) * g 3
    have hy_eq : (y : ℤ) = Hsub g F δ h := hHb23.symm
    have hy_in : y ∈ twoPairSlot g 1 2 := hmem_B2345 y v2 (v3 + 1) u4 (u5 + 1) hv2_pos (by omega) hu4_pos (by omega)
      rfl (by exact_mod_cast (hy_eq.trans hHb45))
      (by rw [hy_eq, hb0eq]; exact (hS.symmetric _).mp hm35)
      (by rw [hy_eq, hb1eq]; exact (hS.symmetric _).mp hm25)
      (fun u hu v hv => by rw [hy_eq]; exact (hnocross u hu v hv).2)
    have hbotA : IntMem H ((y : ℤ) - (δ : ℤ) - g 1) := by
      have : (y : ℤ) - (δ : ℤ) - g 1 = Hstar g F h - g 1 := by unfold Hsub at hy_eq; omega
      rw [this, h1eq]; exact hS.symmetric.complement_of_gap hn24
    exact Or.inr (Or.inr ⟨h011, y, hy_eq, hy_in, hbotA⟩)

private theorem ncard_le_of_injOn {α β : Type*} {f : α → β} {s : Set α} {t : Set β}
    (hs : s.Finite) (ht : t.Finite) (hmaps : f '' s ⊆ t) (hinj : Set.InjOn f s) :
    s.ncard ≤ t.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card s hs, Set.ncard_eq_toFinset_card t ht]
  have himg : hs.toFinset.image f ⊆ ht.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact ht.mem_toFinset.mpr (hmaps ⟨x, hs.mem_toFinset.mp hx, rfl⟩)
  calc hs.toFinset.card
      = (hs.toFinset.image f).card := (Finset.card_image_of_injOn (fun x hx y hy hEq =>
          hinj (hs.mem_toFinset.mp hx) (hs.mem_toFinset.mp hy) hEq)).symm
    _ ≤ ht.toFinset.card := Finset.card_le_card himg

/-- Per-chain rate `|S_main(C)| ≤ 3 * Kmax + 1` for any same-orientation chain `C ⊆ B_{23;45}`. -/
private theorem smain01_chain_le {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (hW : WalkCollapseHyp)
    (C : Set ℕ) (hC : IsSameOrientChain g δ 1 2 C) :
    {h : ℕ | InSmain01 H g F δ h ∧
      ∃ y : ℕ, (y : ℤ) = pqDualImg01 H g F δ h ∧ y ∈ C}.ncard ≤ 3 * Kmax g δ + 1 := by
  have hwC := (walkCollapse_any_slot hS hW (i := 1) (j := 2) (by decide)).2 C hC
  have habs12 : absentPair 1 2 = 0 := by decide
  rw [habs12] at hwC
  set Wset : Set (ℕ × ℕ) := {p | p.1 ∈ C ∧ IsMaximalWalk (twoPairSlot g 1 2) δ p.1 p.2}
  set Wtop : Set (ℕ × ℕ) := {p | p.1 ∈ C ∧ IsMaximalWalk (twoPairSlot g 1 2) δ p.1 p.2 ∧ IsUpperStopA H g δ p.1 p.2 0}
  set Wbot : Set (ℕ × ℕ) := {p | p.1 ∈ C ∧ IsMaximalWalk (twoPairSlot g 1 2) δ p.1 p.2 ∧ IsLowerStopA H g δ p.1 0}
  have hC_fin : C.Finite := by
    have hc : HasConductor (AddSubmonoid.closure (Set.range g)) := hS.generates.symm ▸ hS.hasConductor
    refine (bettiFinset g hc).finite_toSet.subset fun y hy => ?_
    have hy23 : y ∈ twoPairSlot g 1 2 := hC.1 hy
    rw [Finset.mem_coe, mem_bettiFinset_iff hS.gen_pos hc]
    have hne : (compPartition g y).Nonempty := by rw [hy23]; simp
    have hpos : 0 < y := by
      obtain ⟨A, hA⟩ := hne; obtain ⟨k, hk⟩ := compPartition_nonempty_mem hA
      have hm := intMem_nonneg (mem_rosales_of_mem_compPartition hA hk)
      have hgk := hS.gen_pos k; omega
    exact ⟨hpos, by rw [← compPartition_card_eq_compCount, hy23]; decide⟩
  have hWset_fin : Wset.Finite := by
    have hK_le : ∀ p ∈ Wset, p.2 ≤ C.ncard + 1 := by
      rintro ⟨h₁, K⟩ ⟨h1C, hmw⟩
      have hinj : Set.InjOn (fun r => h₁ + r * δ) (Finset.range K : Set ℕ) := fun r₁ _ r₂ _ hEq => by
        have := hS.hδ; nlinarith
      have hsub : (fun r => h₁ + r * δ) '' (Finset.range K : Set ℕ) ⊆ C := by
        rintro _ ⟨r, hr, rfl⟩
        exact hC.2.2 h₁ K hmw ⟨0, hmw.1.1, by simpa using h1C⟩ r (Finset.mem_range.mp hr)
      have hle := ncard_le_of_injOn (Finset.range K).finite_toSet hC_fin hsub hinj
      rw [Set.ncard_coe_finset, Finset.card_range] at hle
      omega
    refine (hC_fin.prod (Set.finite_Iic (C.ncard + 1))).subset fun p hp => ⟨hp.1, hK_le p hp⟩
  -- Partition `S_main(C)` into the three signature buckets `S111, S110, S011`
  let S111 : Set ℕ := {h | InSmain01 H g F δ h ∧ pqSig01 H g h = (true, true, true) ∧
    ∃ y : ℕ, (y : ℤ) = Hstar g F h ∧ y ∈ C}
  let S110 : Set ℕ := {h | InSmain01 H g F δ h ∧ pqSig01 H g h = (true, true, false) ∧
    ∃ y : ℕ, (y : ℤ) = Hstar g F h ∧ y ∈ C}
  let S011 : Set ℕ := {h | InSmain01 H g F δ h ∧ pqSig01 H g h = (false, true, true) ∧
    ∃ y : ℕ, (y : ℤ) = Hsub g F δ h ∧ y ∈ C}
  -- Map `S111` injectively into `⋃_{(h₁, K) ∈ Wset} {h₁ + r * δ | r < K - 1}`
  set T111 : Set ℕ := ⋃ p ∈ Wset, {y | ∃ r < p.2 - 1, y = p.1 + r * δ}
  have hT111_fin : T111.Finite := hWset_fin.biUnion fun p _ =>
    ((Finset.range (p.2 - 1)).image (fun r => p.1 + r * δ)).finite_toSet.subset
      (by rintro y ⟨r, hr, rfl⟩; exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩))
  have hT111_card : T111.ncard ≤ Wset.ncard * (Kmax g δ - 1) := by
    classical
    have hbi : T111 = (hWset_fin.toFinset.biUnion (fun p => (Finset.range (p.2 - 1)).image (fun r => p.1 + r * δ)) : Set ℕ) := by
      ext y; simp only [T111, Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_biUnion,
        Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨p, hp, r, hr, rfl⟩; exact ⟨p, hp, r, hr, rfl⟩
      · rintro ⟨p, hp, r, hr, rfl⟩; exact ⟨p, hp, r, hr, rfl⟩
    rw [hbi, Set.ncard_coe_finset]
    calc (hWset_fin.toFinset.biUnion _).card
        ≤ ∑ p ∈ hWset_fin.toFinset, ((Finset.range (p.2 - 1)).image (fun r => p.1 + r * δ)).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ hWset_fin.toFinset, (Kmax g δ - 1) := Finset.sum_le_sum fun p hp => by
          have hpW : p ∈ Wset := hWset_fin.mem_toFinset.mp hp
          have hKle : p.2 ≤ Kmax g δ := walk_len_le_Kmax hS (by decide) hpW.2
          exact (Finset.card_image_le).trans (by rw [Finset.card_range]; omega)
      _ = hWset_fin.toFinset.card * (Kmax g δ - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ = Wset.ncard * (Kmax g δ - 1) := by rw [← Set.ncard_eq_toFinset_card _ hWset_fin]
  have hS111_le : S111.ncard ≤ Wset.ncard * (Kmax g δ - 1) ∧ S111.Finite := by
    have hinj : ∀ h₁ ∈ S111, ∀ h₂ ∈ S111, (Hstar g F h₁).toNat = (Hstar g F h₂).toNat → h₁ = h₂ := by
      rintro h₁ ⟨_, _, y₁, hy₁, _⟩ h₂ ⟨_, _, y₂, hy₂, _⟩ hEq
      have e1 : (Hstar g F h₁).toNat = y₁ := by rw [← hy₁]; simp
      have e2 : (Hstar g F h₂).toNat = y₂ := by rw [← hy₂]; simp
      have : y₁ = y₂ := by omega
      exact Hstar_injective (by rw [← hy₁, ← hy₂, this])
    have hmaps : (fun h => (Hstar g F h).toNat) '' S111 ⊆ T111 := by
      rintro _ ⟨h, ⟨hsm, h111, y, hy, hyC⟩, rfl⟩
      have hto : (Hstar g F h).toNat = y := by rw [← hy]; simp
      dsimp only
      rw [hto]
      rcases smain01_dual_in_B2345 hS hsm with ⟨_, y', hy', hy'in, hy'd⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
      · have hyy' : y = y' := by omega
        subst hyy'
        obtain ⟨h₁, K, r, hmw, hrK, rfl⟩ := exists_maximalWalk_containing hS (by decide) hy'in
        have h1C : h₁ ∈ C := by simpa using hC.2.2 h₁ K hmw ⟨r, hrK, hyC⟩ 0 hmw.1.1
        have hr_lt : r < K - 1 := by
          by_contra hge
          have hrEq : r + 1 = K := by omega
          have hstep : h₁ + r * δ + δ = h₁ + K * δ := by rw [← hrEq, Nat.add_mul, one_mul]; omega
          rw [hstep] at hy'd
          exact hmw.2.2 hy'd
        exact Set.mem_iUnion₂.mpr ⟨(h₁, K), ⟨h1C, hmw⟩, r, hr_lt, rfl⟩
      · rw [h111] at hbad; exact absurd hbad (by decide)
      · rw [h111] at hbad; exact absurd hbad (by decide)
    have hfin : S111.Finite := Set.Finite.of_finite_image (hT111_fin.subset hmaps) (fun a ha b hb hEq => hinj a ha b hb hEq)
    have hle := ncard_le_of_injOn hfin hT111_fin hmaps (fun a ha b hb hEq => hinj a ha b hb hEq)
    exact ⟨hle.trans hT111_card, hfin⟩
  -- Map `S110` injectively into `Wtop`!
  have hS110_le : S110.ncard ≤ min Wset.ncard 2 ∧ S110.Finite := by
    have htop_le : Wtop.ncard ≤ min Wset.ncard 2 :=
      le_min (Set.ncard_le_ncard (fun p hp => ⟨hp.1, hp.2.1⟩) hWset_fin) hwC.2.1
    have hWtop_fin : Wtop.Finite := hWset_fin.subset (fun p hp => ⟨hp.1, hp.2.1⟩)
    -- Each `h ∈ S110` determines a unique `p ∈ Wtop` whose top endpoint `p.1 + (p.2 - 1) * δ = H*(h)`
    set topSet : Set ℕ := (fun p : ℕ × ℕ => p.1 + (p.2 - 1) * δ) '' Wtop
    have htopSet_fin : topSet.Finite := hWtop_fin.image _
    have htopSet_card : topSet.ncard ≤ min Wset.ncard 2 :=
      (Set.ncard_image_le hWtop_fin).trans htop_le
    have hinj : ∀ h₁ ∈ S110, ∀ h₂ ∈ S110, (Hstar g F h₁).toNat = (Hstar g F h₂).toNat → h₁ = h₂ := by
      rintro h₁ ⟨_, _, y₁, hy₁, _⟩ h₂ ⟨_, _, y₂, hy₂, _⟩ hEq
      have e1 : (Hstar g F h₁).toNat = y₁ := by rw [← hy₁]; simp
      have e2 : (Hstar g F h₂).toNat = y₂ := by rw [← hy₂]; simp
      exact Hstar_injective (by rw [← hy₁, ← hy₂]; omega)
    have hmaps : (fun h => (Hstar g F h).toNat) '' S110 ⊆ topSet := by
      rintro _ ⟨h, ⟨hsm, h110, y, hy, hyC⟩, rfl⟩
      have hto : (Hstar g F h).toNat = y := by rw [← hy]; simp
      dsimp only
      rw [hto]
      rcases smain01_dual_in_B2345 hS hsm with ⟨hbad, _⟩ | ⟨_, y', hy', hy'in, htopA⟩ | ⟨hbad, _⟩
      · rw [h110] at hbad; exact absurd hbad (by decide)
      · have hyy' : y = y' := by omega
        subst hyy'
        obtain ⟨h₁, K, r, hmw, hrK, rfl⟩ := exists_maximalWalk_containing hS (by decide) hy'in
        have h1C : h₁ ∈ C := by simpa using hC.2.2 h₁ K hmw ⟨r, hrK, hyC⟩ 0 hmw.1.1
        -- `y + δ ∉ twoPairSlot g 1 2` because `(y + δ) - g 0 ∈ H`, so `0 ∈ V_{y+δ}`!
        have hyd_out : h₁ + r * δ + δ ∉ twoPairSlot g 1 2 := by
          intro hmem
          have hno0 := not_mem_rosales_of_not_in_compPartition (g := g) (h := h₁ + r * δ + δ) (i := 0) (fun A hA => by
            rw [hmem, Finset.mem_insert, Finset.mem_singleton] at hA
            rcases hA with rfl | rfl <;> decide)
          rw [hS.generates] at hno0
          exact hno0 htopA
        have hr_top : r = K - 1 := by
          by_contra hne
          have hlt : r + 1 < K := by omega
          have hstep : h₁ + r * δ + δ = h₁ + (r + 1) * δ := by rw [Nat.add_mul, one_mul]; omega
          rw [hstep] at hyd_out
          exact hyd_out (hmw.1.2 (r + 1) hlt)
        have hupA : IsUpperStopA H g δ h₁ K 0 := by
          unfold IsUpperStopA
          have hstep : h₁ + K * δ = h₁ + r * δ + δ := by
            have : r + 1 = K := by omega
            rw [← this, Nat.add_mul, one_mul]; omega
          simpa [hstep] using htopA
        exact ⟨(h₁, K), ⟨h1C, hmw, hupA⟩, by dsimp only; rw [← hr_top]⟩
      · rw [h110] at hbad; exact absurd hbad (by decide)
    have hfin : S110.Finite := Set.Finite.of_finite_image (htopSet_fin.subset hmaps) (fun a ha b hb hEq => hinj a ha b hb hEq)
    have hle := ncard_le_of_injOn hfin htopSet_fin hmaps (fun a ha b hb hEq => hinj a ha b hb hEq)
    exact ⟨hle.trans htopSet_card, hfin⟩
  -- Map `S011` injectively into `Wbot`!
  have hS011_le : S011.ncard ≤ min Wset.ncard 2 ∧ S011.Finite := by
    have hbot_le : Wbot.ncard ≤ min Wset.ncard 2 :=
      le_min (Set.ncard_le_ncard (fun p hp => ⟨hp.1, hp.2.1⟩) hWset_fin) hwC.2.2
    have hWbot_fin : Wbot.Finite := hWset_fin.subset (fun p hp => ⟨hp.1, hp.2.1⟩)
    set botSet : Set ℕ := Prod.fst '' Wbot
    have hbotSet_fin : botSet.Finite := hWbot_fin.image _
    have hbotSet_card : botSet.ncard ≤ min Wset.ncard 2 :=
      (Set.ncard_image_le hWbot_fin).trans hbot_le
    have hinj : ∀ h₁ ∈ S011, ∀ h₂ ∈ S011, (Hsub g F δ h₁).toNat = (Hsub g F δ h₂).toNat → h₁ = h₂ := by
      rintro h₁ ⟨_, _, y₁, hy₁, _⟩ h₂ ⟨_, _, y₂, hy₂, _⟩ hEq
      have e1 : (Hsub g F δ h₁).toNat = y₁ := by rw [← hy₁]; simp
      have e2 : (Hsub g F δ h₂).toNat = y₂ := by rw [← hy₂]; simp
      exact Hsub_injective (by rw [← hy₁, ← hy₂]; omega)
    have hmaps : (fun h => (Hsub g F δ h).toNat) '' S011 ⊆ botSet := by
      rintro _ ⟨h, ⟨hsm, h011, y, hy, hyC⟩, rfl⟩
      have hto : (Hsub g F δ h).toNat = y := by rw [← hy]; simp
      dsimp only
      rw [hto]
      rcases smain01_dual_in_B2345 hS hsm with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, y', hy', hy'in, hbotA⟩
      · rw [h011] at hbad; exact absurd hbad (by decide)
      · rw [h011] at hbad; exact absurd hbad (by decide)
      · have hyy' : y = y' := by omega
        subst hyy'
        obtain ⟨h₁, K, r, hmw, hrK, rfl⟩ := exists_maximalWalk_containing hS (by decide) hy'in
        have h1C : h₁ ∈ C := by simpa using hC.2.2 h₁ K hmw ⟨r, hrK, hyC⟩ 0 hmw.1.1
        have hr0 : r = 0 := by
          by_contra hne
          have hprev_in : h₁ + (r - 1) * δ ∈ twoPairSlot g 1 2 := hmw.1.2 (r - 1) (by omega)
          have hno1 := not_mem_rosales_of_not_in_compPartition (g := g) (h := h₁ + (r - 1) * δ) (i := 1) (fun A hA => by
            rw [hprev_in, Finset.mem_insert, Finset.mem_singleton] at hA
            rcases hA with rfl | rfl <;> decide)
          rw [hS.generates] at hno1
          have hstep : ((h₁ + (r - 1) * δ : ℕ) : ℤ) - g 1 = ((h₁ + r * δ : ℕ) : ℤ) - δ - g 1 := by
            have : (r - 1) * δ + δ = r * δ := by cases r with | zero => omega | succ n => simp [Nat.succ_mul]
            omega
          rw [hstep] at hno1
          exact hno1 hbotA
        subst hr0
        simp only [zero_mul, add_zero] at hbotA ⊢
        have hloA : IsLowerStopA H g δ h₁ 0 := by simpa [IsLowerStopA] using hbotA
        exact ⟨(h₁, K), ⟨h1C, hmw, hloA⟩, rfl⟩
    have hfin : S011.Finite := Set.Finite.of_finite_image (hbotSet_fin.subset hmaps) (fun a ha b hb hEq => hinj a ha b hb hEq)
    have hle := ncard_le_of_injOn hfin hbotSet_fin hmaps (fun a ha b hb hEq => hinj a ha b hb hEq)
    exact ⟨hle.trans hbotSet_card, hfin⟩
  -- Union of `S111, S110, S011` covers `S_main(C)`!
  have hcov : {h : ℕ | InSmain01 H g F δ h ∧
      ∃ y : ℕ, (y : ℤ) = pqDualImg01 H g F δ h ∧ y ∈ C} ⊆ S111 ∪ (S110 ∪ S011) := by
    rintro h ⟨hsm, y, hy, hyC⟩
    rcases smain01_dual_in_B2345 hS hsm with ⟨h111, _, _, _, _⟩ | ⟨h110, _, _, _, _⟩ | ⟨h011, _, _, _, _⟩
    · have hdi : pqDualImg01 H g F δ h = Hstar g F h := by unfold pqDualImg01; rw [h111]; simp
      exact Or.inl ⟨hsm, h111, y, hy.trans hdi, hyC⟩
    · have hdi : pqDualImg01 H g F δ h = Hstar g F h := by unfold pqDualImg01; rw [h110]; simp
      exact Or.inr (Or.inl ⟨hsm, h110, y, hy.trans hdi, hyC⟩)
    · have hdi : pqDualImg01 H g F δ h = Hsub g F δ h := by unfold pqDualImg01; rw [h011]; simp
      exact Or.inr (Or.inr ⟨hsm, h011, y, hy.trans hdi, hyC⟩)
  have hfinU : (S111 ∪ (S110 ∪ S011)).Finite := hS111_le.2.union (hS110_le.2.union hS011_le.2)
  have hle := Set.ncard_le_ncard hcov hfinU
  have hu1 := Set.ncard_union_le S111 (S110 ∪ S011)
  have hu2 := Set.ncard_union_le S110 S011
  have hNle3 : Wset.ncard ≤ 3 := hwC.1
  by_cases hK0 : Kmax g δ = 0
  · -- When `Kmax = 0`, `Wset` is empty (every maximal walk has `1 ≤ K ≤ Kmax = 0`), so `S_main(C) = ∅`!
    have hW0 : Wset.ncard = 0 := by
      rw [Set.ncard_eq_zero hWset_fin]
      ext ⟨h₁, K⟩; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hmw⟩
      have h1 : 1 ≤ K := hmw.1.1
      have hleK := walk_len_le_Kmax hS (by decide) hmw
      omega
    have c1 := hS111_le.1; have c2 := hS110_le.1; have c3 := hS011_le.1
    rw [hW0] at c1 c2 c3
    omega
  · have hK1 : 1 ≤ Kmax g δ := by omega
    have c1 := hS111_le.1; have c2 := hS110_le.1; have c3 := hS011_le.1
    have hmul : Wset.ncard * (Kmax g δ - 1) + min Wset.ncard 2 + min Wset.ncard 2 ≤ 3 * Kmax g δ + 1 := by
      have : Wset.ncard = 0 ∨ Wset.ncard = 1 ∨ Wset.ncard = 2 ∨ Wset.ncard = 3 := by omega
      rcases this with hN | hN | hN | hN <;> rw [hN] <;> simp <;> omega
    omega

/-- `Kmax` is invariant under `S₃` pair permutations (`flip = false`). -/
theorem Kmax_perm_eq (g : Fin 6 → ℕ) (σ : Equiv.Perm (Fin 3)) (δ : ℕ) :
    Kmax (g ∘ symPerm σ false) δ = Kmax g δ := by
  unfold Kmax
  congr 1
  ext K
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨i, j, h₁, hij, hmw⟩
    have hslot : twoPairSlot (g ∘ symPerm σ false) i j = twoPairSlot g (σ i) (σ j) :=
      (Set.ext (mem_twoPairSlot_perm_iff g σ i j)).symm
    rw [hslot] at hmw
    exact ⟨σ i, σ j, h₁, fun hEq => hij (σ.injective hEq), hmw⟩
  · rintro ⟨i, j, h₁, hij, hmw⟩
    have hslot : twoPairSlot g i j = twoPairSlot (g ∘ symPerm σ false) (σ.symm i) (σ.symm j) := by
      have := Set.ext (mem_twoPairSlot_perm_iff g σ (σ.symm i) (σ.symm j))
      simpa using this
    rw [hslot] at hmw
    exact ⟨σ.symm i, σ.symm j, h₁, fun hEq => hij (σ.symm.injective hEq), hmw⟩

private theorem ncard_iUnion_fin_le {m B : ℕ} (f : Fin m → Set ℕ)
    (hfin : ∀ t, (f t).Finite) (hb : ∀ t, (f t).ncard ≤ B) :
    (⋃ t : Fin m, f t).ncard ≤ m * B ∧ (⋃ t : Fin m, f t).Finite := by
  induction m with
  | zero =>
    have : (⋃ t : Fin 0, f t) = ∅ := by ext x; simp
    rw [this]; simp
  | succ k ih =>
    have hunion : (⋃ t : Fin (k + 1), f t) = f 0 ∪ ⋃ t : Fin k, f t.succ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨t, ht⟩; refine Fin.cases ?_ ?_ t ht
        · intro h0; exact Or.inl h0
        · intro j hj; exact Or.inr ⟨j, hj⟩
      · rintro (h0 | ⟨j, hj⟩)
        · exact ⟨0, h0⟩
        · exact ⟨j.succ, hj⟩
    rw [hunion]
    have hrec := ih (fun j => f j.succ) (fun j => hfin j.succ) (fun j => hb j.succ)
    refine ⟨?_, (hfin 0).union hrec.2⟩
    have hu := Set.ncard_union_le (f 0) (⋃ t : Fin k, f t.succ)
    have h0 := hb 0
    have hmul : (k + 1) * B = B + k * B := by ring
    omega

/-- Theorem 4.6 (Three-Way Pair-Quadruple Reduction) given `WalkCollapseHyp`. -/
theorem theorem_4_7_c6_sharp_core {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (hW : WalkCollapseHyp) :
    (∀ C : Set ℕ, IsSameOrientChain g δ 1 2 C →
      {h : ℕ | InSmain01 H g F δ h ∧
        ∃ y : ℕ, (y : ℤ) = pqDualImg01 H g F δ h ∧ y ∈ C}.ncard ≤ 3 * Kmax g δ + 1) ∧
    {h : ℕ | IsPairQuad g h ∧ ¬ IsSpecialFourSum g h}.ncard ≤ 27 * Kmax g δ + 21 := by
  refine ⟨fun C hC => smain01_chain_le hS hW C hC, ?_⟩
  have hSmain0_le : ∀ {g' : Fin 6 → ℕ}, SixConstantStep H g' F δ →
      {h : ℕ | InSmain01 H g' F δ h}.ncard ≤ 9 * Kmax g' δ + 3 ∧ {h : ℕ | InSmain01 H g' F δ h}.Finite := by
    intro g' hS'
    obtain ⟨m, Cs, hm3, hch, _, _, hcovC⟩ := (walkCollapse_any_slot hS' hW (i := 1) (j := 2) (by decide)).1
    let M (t : Fin m) : Set ℕ :=
      {h : ℕ | InSmain01 H g' F δ h ∧ ∃ y : ℕ, (y : ℤ) = pqDualImg01 H g' F δ h ∧ y ∈ Cs t}
    have hM_fin : ∀ t, (M t).Finite := by
      intro t
      have hc' : HasConductor (AddSubmonoid.closure (Set.range g')) := hS'.generates.symm ▸ hS'.hasConductor
      refine (bettiFinset g' hc').finite_toSet.subset fun h hh => ?_
      rw [Finset.mem_coe, mem_bettiFinset_iff hS'.gen_pos hc']
      have hp := hh.1.1.1
      have hne : (compPartition g' h).Nonempty := by rw [hp]; simp
      have hpos : 0 < h := by
        obtain ⟨A, hA⟩ := hne; obtain ⟨k, hk⟩ := compPartition_nonempty_mem hA
        have hm := intMem_nonneg (mem_rosales_of_mem_compPartition hA hk)
        have hgk := hS'.gen_pos k; omega
      exact ⟨hpos, by rw [← compPartition_card_eq_compCount, hp]; decide⟩
    have hM_card : ∀ t, (M t).ncard ≤ 3 * Kmax g' δ + 1 := fun t =>
      smain01_chain_le hS' hW (Cs t) (hch t)
    have hcovM : {h : ℕ | InSmain01 H g' F δ h} ⊆ ⋃ t : Fin m, M t := by
      intro h hsm
      rcases smain01_dual_in_B2345 hS' hsm with ⟨h111, y, hy, hyin, _⟩ | ⟨h110, y, hy, hyin, _⟩ | ⟨h011, y, hy, hyin, _⟩
      · obtain ⟨t, ht⟩ := (hcovC y).mp hyin
        have hdi : pqDualImg01 H g' F δ h = Hstar g' F h := by unfold pqDualImg01; rw [h111]; simp
        exact Set.mem_iUnion.mpr ⟨t, hsm, y, hy.trans hdi.symm, ht⟩
      · obtain ⟨t, ht⟩ := (hcovC y).mp hyin
        have hdi : pqDualImg01 H g' F δ h = Hstar g' F h := by unfold pqDualImg01; rw [h110]; simp
        exact Set.mem_iUnion.mpr ⟨t, hsm, y, hy.trans hdi.symm, ht⟩
      · obtain ⟨t, ht⟩ := (hcovC y).mp hyin
        have hdi : pqDualImg01 H g' F δ h = Hsub g' F δ h := by unfold pqDualImg01; rw [h011]; simp
        exact Set.mem_iUnion.mpr ⟨t, hsm, y, hy.trans hdi.symm, ht⟩
    have hU := ncard_iUnion_fin_le M hM_fin hM_card
    have hle := (Set.ncard_le_ncard hcovM hU.2).trans hU.1
    have hm_le : m * (3 * Kmax g' δ + 1) ≤ 3 * (3 * Kmax g' δ + 1) := Nat.mul_le_mul_right _ hm3
    exact ⟨by omega, hU.2.subset hcovM⟩
  -- Cover all non-special pair-quadruple elements by Boundary (≤ 6) ∪ S_pure (≤ 6) ∪ ⋃_{i : Fin 3} S_main(slot i) (≤ 27 Kmax + 9)!
  let Bnd : Set ℕ := {h : ℕ | ∃ i : Fin 3, h ∈ pairQuadSlot g i ∧ ¬ IsSpecialFourSum g h ∧
    ∃ a b : ℕ, IsUnwrappedRep6 g i h a b ∧ (a = 1 ∨ b = 1)}
  let Spure : Set ℕ := {h : ℕ | InSpureAll H g F δ h}
  let Smain (i : Fin 3) : Set ℕ := {h : ℕ | InSmain01 H (g ∘ symPerm (swapPair0 i) false) F δ h}
  have hSmain_le : ∀ i : Fin 3, (Smain i).ncard ≤ 9 * Kmax g δ + 3 ∧ (Smain i).Finite := fun i => by
    have h := hSmain0_le (sixConstantStep_perm hS (swapPair0 i))
    rw [Kmax_perm_eq] at h
    exact h
  have hhc : HasConductor (AddSubmonoid.closure (Set.range g)) := hS.generates.symm ▸ hS.hasConductor
  have hPQ_fin : {h : ℕ | IsPairQuad g h ∧ ¬ IsSpecialFourSum g h}.Finite := by
    refine (bettiFinset g hhc).finite_toSet.subset fun h ⟨⟨i, hi⟩, _⟩ => ?_
    rw [Finset.mem_coe, mem_bettiFinset_iff hS.gen_pos hhc]
    have hne : (compPartition g h).Nonempty := by rw [hi]; simp
    have hpos : 0 < h := by
      obtain ⟨A, hA⟩ := hne; obtain ⟨k, hk⟩ := compPartition_nonempty_mem hA
      have hm := intMem_nonneg (mem_rosales_of_mem_compPartition hA hk)
      have hgk := hS.gen_pos k; omega
    have hne_mp : matchedPair i ≠ Finset.univ \ matchedPair i := by
      fin_cases i <;> decide
    exact ⟨hpos, by rw [← compPartition_card_eq_compCount, hi, Finset.card_pair hne_mp]⟩
  have hcov : {h : ℕ | IsPairQuad g h ∧ ¬ IsSpecialFourSum g h} ⊆
      Bnd ∪ (Spure ∪ (Smain 0 ∪ (Smain 1 ∪ Smain 2))) := by
    rintro h ⟨⟨i, hi⟩, hnots⟩
    let gi := g ∘ symPerm (swapPair0 i) false
    have hSi := sixConstantStep_perm hS (swapPair0 i)
    have hi' : h ∈ pairQuadSlot gi 0 := (mem_pairQuadSlot_perm_iff g i h).mp hi
    obtain ⟨a, b, ha1, hb1, hrep⟩ := pairQuadSlot0_rep hSi hi'
    have hrep_orig : IsUnwrappedRep6 g i h a b := by
      have := (isUnwrappedRep6_perm_iff g (swapPair0 i) 0 h a b).mp hrep
      simpa [swapPair0_apply_zero] using this
    by_cases hbd : a = 1 ∨ b = 1
    · exact Or.inl ⟨i, hi, hnots, a, b, hrep_orig, hbd⟩
    · have hnots' : ¬ IsSpecialFourSum gi h :=
        fun hsp => hnots ((isSpecialFourSum_swapPair0_iff hS i h).mp hsp)
      have hnb : IsNonBoundaryPQ01 gi h := ⟨hi', hnots', a, b, by omega, by omega, hrep⟩
      by_cases hsp : InSpure01 H gi F δ h
      · exact Or.inr (Or.inl ⟨i, hsp⟩)
      · have hsm : h ∈ Smain i := ⟨hnb, hsp⟩
        fin_cases i
        · exact Or.inr (Or.inr (Or.inl hsm))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hsm)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hsm)))
  have hBnd_fin : Bnd.Finite := hPQ_fin.subset fun h ⟨i, hi, hnots, _⟩ => ⟨⟨i, hi⟩, hnots⟩
  have hSpure_fin : Spure.Finite := hPQ_fin.subset fun h ⟨i, hnb, _⟩ => by
    have hp : h ∈ pairQuadSlot g i := (mem_pairQuadSlot_perm_iff g i h).mpr hnb.1
    have hnots : ¬ IsSpecialFourSum g h :=
      fun hsp => hnb.2.1 ((isSpecialFourSum_swapPair0_iff hS i h).mpr hsp)
    exact ⟨⟨i, hp⟩, hnots⟩
  have hfinU : (Bnd ∪ (Spure ∪ (Smain 0 ∪ (Smain 1 ∪ Smain 2)))).Finite :=
    hBnd_fin.union (hSpure_fin.union ((hSmain_le 0).2.union ((hSmain_le 1).2.union (hSmain_le 2).2)))
  have hle := Set.ncard_le_ncard hcov hfinU
  have u1 := Set.ncard_union_le Bnd (Spure ∪ (Smain 0 ∪ (Smain 1 ∪ Smain 2)))
  have u2 := Set.ncard_union_le Spure (Smain 0 ∪ (Smain 1 ∪ Smain 2))
  have u3 := Set.ncard_union_le (Smain 0) (Smain 1 ∪ Smain 2)
  have u4 := Set.ncard_union_le (Smain 1) (Smain 2)
  have hb6 : Bnd.ncard ≤ 6 := (pair_quad_boundary_le_six_proved hS).2
  have hp6 : Spure.ncard ≤ 6 := proposition_4_6_c6_minmult_proved hS
  have m0 := (hSmain_le 0).1; have m1 := (hSmain_le 1).1; have m2 := (hSmain_le 2).1
  omega

/-- Theorem 1.1(2) given `WalkCollapseHyp`. -/
theorem proposition_4_5_twopair_core {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g)))
    (hW : WalkCollapseHyp) :
    (∀ i j : Fin 3, i ≠ j →
      (∀ h ∈ twoPairSlot g i j,
        (∃! p : ℕ × ℕ, IsUnwrappedRep6 g i h p.1 p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2) ∧
        (∃! q : ℕ × ℕ, IsUnwrappedRep6 g j h q.1 q.2 ∧ 1 ≤ q.1 ∧ 1 ≤ q.2)) ∧
      (∃ (m : ℕ) (Cs : Fin m → Set ℕ), m ≤ 3 ∧
        (∀ t, IsSameOrientChain g δ i j (Cs t)) ∧
        (∀ t, ∃ r₀, Cs t ⊆ stepLine δ r₀) ∧
        (∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (Cs t₁) (Cs t₂)) ∧
        (∀ h, h ∈ twoPairSlot g i j ↔ ∃ t, h ∈ Cs t)) ∧
      (∀ C : Set ℕ, IsSameOrientChain g δ i j C →
        {p : ℕ × ℕ | p.1 ∈ C ∧ IsMaximalWalk (twoPairSlot g i j) δ p.1 p.2}.ncard ≤ 3 ∧
        {p : ℕ × ℕ | p.1 ∈ C ∧ IsMaximalWalk (twoPairSlot g i j) δ p.1 p.2 ∧
          IsUpperStopA H g δ p.1 p.2 (absentPair i j)}.ncard ≤ 2 ∧
        {p : ℕ × ℕ | p.1 ∈ C ∧ IsMaximalWalk (twoPairSlot g i j) δ p.1 p.2 ∧
          IsLowerStopA H g δ p.1 (absentPair i j)}.ncard ≤ 2)) ∧
    rhoContrib g hc (IsTwoPair g) ≤ 27 * Kmax g δ := by
  have hslot_rep : ∀ i j : Fin 3, i ≠ j → ∀ h ∈ twoPairSlot g i j,
      ∃! p : ℕ × ℕ, IsUnwrappedRep6 g i h p.1 p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 := by
    intro i j hij h hh
    have hcomp_i : matchedPair i ∈ compPartition g h := by rw [hh]; simp
    have hcomp_j : matchedPair j ∈ compPartition g h := by rw [hh]; simp
    have hmpne : matchedPair i ≠ matchedPair j := matchedPair_ne_of_ne hij
    exact pair_component_rep hS i hcomp_i ⟨matchedPair j, hcomp_j, hmpne.symm⟩
  have hslot_card : ∀ i j : Fin 3, i ≠ j → (twoPairSlot g i j).ncard ≤ 9 * Kmax g δ := by
    intro i j hij
    obtain ⟨⟨m, Cs, hm3, hch, _, _, hcovC⟩, hwc⟩ := walkCollapse_any_slot hS hW hij
    have hC_card : ∀ t, (Cs t).ncard ≤ 3 * Kmax g δ ∧ (Cs t).Finite := by
      intro t
      have hC := hch t
      have hw := (hwc (Cs t) hC).1
      set Wset : Set (ℕ × ℕ) := {p | p.1 ∈ Cs t ∧ IsMaximalWalk (twoPairSlot g i j) δ p.1 p.2}
      have hC_fin : (Cs t).Finite := by
        refine (bettiFinset g hc).finite_toSet.subset fun h hh => ?_
        have htp := hC.1 hh
        rw [Finset.mem_coe, mem_bettiFinset_iff hS.gen_pos hc]
        have hne : (compPartition g h).Nonempty := by rw [htp]; simp
        have hpos : 0 < h := by
          obtain ⟨A, hA⟩ := hne; obtain ⟨k, hk⟩ := compPartition_nonempty_mem hA
          have hm := intMem_nonneg (mem_rosales_of_mem_compPartition hA hk)
          have hgk := hS.gen_pos k; omega
        have hmpne : matchedPair i ≠ matchedPair j := matchedPair_ne_of_ne hij
        exact ⟨hpos, by rw [← compPartition_card_eq_compCount, htp, Finset.card_pair hmpne]⟩
      have hW_fin : Wset.Finite := by
        have hK_le : ∀ p ∈ Wset, p.2 ≤ (Cs t).ncard + 1 := by
          rintro ⟨h₁, K⟩ ⟨h1C, hmw⟩
          have hinj : Set.InjOn (fun r => h₁ + r * δ) (Finset.range K : Set ℕ) := fun r₁ _ r₂ _ hEq => by
            have := hS.hδ; nlinarith
          have hsub : (fun r => h₁ + r * δ) '' (Finset.range K : Set ℕ) ⊆ Cs t := by
            rintro _ ⟨r, hr, rfl⟩
            exact hC.2.2 h₁ K hmw ⟨0, hmw.1.1, by simpa using h1C⟩ r (Finset.mem_range.mp hr)
          have hle := ncard_le_of_injOn (Finset.range K).finite_toSet hC_fin hsub hinj
          rw [Set.ncard_coe_finset, Finset.card_range] at hle
          omega
        exact (hC_fin.prod (Set.finite_Iic ((Cs t).ncard + 1))).subset fun p hp => ⟨hp.1, hK_le p hp⟩
      classical
      have hsub : Cs t ⊆ (hW_fin.toFinset.biUnion (fun p => (Finset.range p.2).image (fun r => p.1 + r * δ)) : Set ℕ) := by
        intro y hyC
        obtain ⟨h₁, K, r, hmw, hrK, rfl⟩ := exists_maximalWalk_containing hS hij (hC.1 hyC)
        have h1C : h₁ ∈ Cs t := by simpa using hC.2.2 h₁ K hmw ⟨r, hrK, hyC⟩ 0 hmw.1.1
        rw [Finset.mem_coe, Finset.mem_biUnion]
        exact ⟨(h₁, K), hW_fin.mem_toFinset.mpr ⟨h1C, hmw⟩, Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hrK, rfl⟩⟩
      have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset] at hle
      have hbi : (hW_fin.toFinset.biUnion (fun p => (Finset.range p.2).image (fun r => p.1 + r * δ))).card ≤ 3 * Kmax g δ := by
        calc (hW_fin.toFinset.biUnion _).card
            ≤ ∑ p ∈ hW_fin.toFinset, ((Finset.range p.2).image (fun r => p.1 + r * δ)).card := Finset.card_biUnion_le
          _ ≤ ∑ p ∈ hW_fin.toFinset, Kmax g δ := Finset.sum_le_sum fun p hp => by
              have hpW := hW_fin.mem_toFinset.mp hp
              exact Finset.card_image_le.trans (by rw [Finset.card_range]; exact walk_len_le_Kmax hS hij hpW.2)
          _ = hW_fin.toFinset.card * Kmax g δ := by rw [Finset.sum_const, smul_eq_mul]
          _ = Wset.ncard * Kmax g δ := by rw [← Set.ncard_eq_toFinset_card _ hW_fin]
          _ ≤ 3 * Kmax g δ := Nat.mul_le_mul_right _ hw
      exact ⟨hle.trans hbi, hC_fin⟩
    have hU := ncard_iUnion_fin_le Cs (fun t => (hC_card t).2) (fun t => (hC_card t).1)
    have hsub : twoPairSlot g i j ⊆ ⋃ t : Fin m, Cs t := fun h hh => Set.mem_iUnion.mpr ((hcovC h).mp hh)
    have hle := (Set.ncard_le_ncard hsub hU.2).trans hU.1
    have hmul : m * (3 * Kmax g δ) ≤ 3 * (3 * Kmax g δ) := Nat.mul_le_mul_right _ hm3
    omega
  refine ⟨fun i j hij => ⟨fun h hh => ⟨hslot_rep i j hij h hh,
      hslot_rep j i hij.symm h (by change compPartition g h = {matchedPair j, matchedPair i}; rw [Finset.pair_comm]; exact hh)⟩,
    (walkCollapse_any_slot hS hW hij).1, (walkCollapse_any_slot hS hW hij).2⟩, ?_⟩
  -- `rhoContrib g hc (IsTwoPair g) ≤ 27 * Kmax g δ`
  have hcov_tp : ∀ h, IsBetti g h → IsTwoPair g h →
      h ∈ twoPairSlot g 0 1 ∨ h ∈ twoPairSlot g 0 2 ∨ h ∈ twoPairSlot g 1 2 := by
    intro h _ ⟨i, j, hij, hh⟩
    have hcomm : ∀ a b : Fin 3, twoPairSlot g a b = twoPairSlot g b a := fun a b => by
      ext x; change compPartition g x = {matchedPair a, matchedPair b} ↔ compPartition g x = {matchedPair b, matchedPair a}
      rw [Finset.pair_comm]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Or.inl hh
    · exact Or.inr (Or.inl hh)
    · rw [hcomm] at hh; exact Or.inl hh
    · exact absurd rfl hij
    · exact Or.inr (Or.inr hh)
    · rw [hcomm] at hh; exact Or.inr (Or.inl hh)
    · rw [hcomm] at hh; exact Or.inr (Or.inr hh)
    · exact absurd rfl hij
  have hrho_slot : ∀ i j : Fin 3, i ≠ j → rhoContrib g hc (fun h => h ∈ twoPairSlot g i j) ≤ 9 * Kmax g δ := by
    intro i j hij
    classical
    rw [rhoContrib_eq_sum]
    set S := (bettiFinset g hc).filter (fun h => h ∈ twoPairSlot g i j)
    have hmpne : matchedPair i ≠ matchedPair j := matchedPair_ne_of_ne hij
    have hfin : (twoPairSlot g i j).Finite := by
      refine (bettiFinset g hc).finite_toSet.subset fun h hh => ?_
      rw [Finset.mem_coe, mem_bettiFinset_iff hS.gen_pos hc]
      have hne : (compPartition g h).Nonempty := by rw [hh]; simp
      have hpos : 0 < h := by
        obtain ⟨A, hA⟩ := hne; obtain ⟨k, hk⟩ := compPartition_nonempty_mem hA
        have hm := intMem_nonneg (mem_rosales_of_mem_compPartition hA hk)
        have hgk := hS.gen_pos k; omega
      exact ⟨hpos, by rw [← compPartition_card_eq_compCount, hh, Finset.card_pair hmpne]⟩
    have hcard : S.card ≤ 9 * Kmax g δ := by
      have hsub : (S : Set ℕ) ⊆ twoPairSlot g i j := fun h hh => (Finset.mem_filter.mp hh).2
      have hle := Set.ncard_le_ncard hsub hfin
      rw [Set.ncard_coe_finset] at hle
      exact hle.trans (hslot_card i j hij)
    calc ∑ h ∈ S, (compCount g h - 1)
        ≤ ∑ _h ∈ S, 1 := Finset.sum_le_sum fun h hh => by
            have hh' := (Finset.mem_filter.mp hh).2
            rw [← compPartition_card_eq_compCount, hh', Finset.card_pair hmpne]
      _ = S.card := by simp
      _ ≤ 9 * Kmax g δ := hcard
  have hm := rhoContrib_mono g hc hcov_tp hS.gen_pos
  have hu1 := rhoContrib_or_le g hc (fun h => h ∈ twoPairSlot g 0 1) (fun h => h ∈ twoPairSlot g 0 2 ∨ h ∈ twoPairSlot g 1 2)
  have hu2 := rhoContrib_or_le g hc (fun h => h ∈ twoPairSlot g 0 2) (fun h => h ∈ twoPairSlot g 1 2)
  have s01 := hrho_slot 0 1 (by decide)
  have s02 := hrho_slot 0 2 (by decide)
  have s12 := hrho_slot 1 2 (by decide)
  omega

/-- Theorem 4.7 (rho contribution) given `WalkCollapseHyp`. -/
theorem theorem_4_7_rho_core {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g)))
    (hW : WalkCollapseHyp) :
    {h : ℕ | IsPairQuad g h ∧ ¬ IsSpecialFourSum g h}.ncard ≤ 27 * Kmax g δ + 21 ∧
    rhoContrib g hc (fun h => IsPairQuad g h ∧ ¬ IsSpecialFourSum g h) ≤ 27 * Kmax g δ + 21 := by
  have hcard := (theorem_4_7_c6_sharp_core hS hW).2
  refine ⟨hcard, ?_⟩
  classical
  rw [rhoContrib_eq_sum]
  set S := (bettiFinset g hc).filter (fun h => IsPairQuad g h ∧ ¬ IsSpecialFourSum g h)
  have hfin : {h : ℕ | IsPairQuad g h ∧ ¬ IsSpecialFourSum g h}.Finite := by
    refine (bettiFinset g hc).finite_toSet.subset fun h ⟨⟨i, hi⟩, _⟩ => ?_
    rw [Finset.mem_coe, mem_bettiFinset_iff hS.gen_pos hc]
    have hne : (compPartition g h).Nonempty := by rw [hi]; simp
    have hpos : 0 < h := by
      obtain ⟨A, hA⟩ := hne; obtain ⟨k, hk⟩ := compPartition_nonempty_mem hA
      have hm := intMem_nonneg (mem_rosales_of_mem_compPartition hA hk)
      have hgk := hS.gen_pos k; omega
    have hne_mp : matchedPair i ≠ Finset.univ \ matchedPair i := by fin_cases i <;> decide
    exact ⟨hpos, by rw [← compPartition_card_eq_compCount, hi, Finset.card_pair hne_mp]⟩
  have hS_card : S.card ≤ 27 * Kmax g δ + 21 := by
    have hsub : (S : Set ℕ) ⊆ {h : ℕ | IsPairQuad g h ∧ ¬ IsSpecialFourSum g h} :=
      fun h hh => (Finset.mem_filter.mp hh).2
    have hle := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset] at hle
    exact hle.trans hcard
  calc ∑ h ∈ S, (compCount g h - 1)
      ≤ ∑ _h ∈ S, 1 := Finset.sum_le_sum fun h hh => by
          obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hh).2.1
          have hne_mp : matchedPair i ≠ Finset.univ \ matchedPair i := by fin_cases i <;> decide
          rw [← compPartition_card_eq_compCount, hi, Finset.card_pair hne_mp]
    _ = S.card := by simp
    _ ≤ 27 * Kmax g δ + 21 := hS_card

/-- Proposition 4.5 (Two-pair walk-count budget): includes both `.ncard` and `rhoContrib` bounds. -/
theorem proposition_4_5_twopair_budget_of_walks {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g)))
    (hW : WalkCollapseHyp) :
    (∀ i j : Fin 3, i ≠ j →
      (∀ h ∈ twoPairSlot g i j,
        (∃! p : ℕ × ℕ, IsUnwrappedRep6 g i h p.1 p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2) ∧
        (∃! q : ℕ × ℕ, IsUnwrappedRep6 g j h q.1 q.2 ∧ 1 ≤ q.1 ∧ 1 ≤ q.2)) ∧
      (∃ (m : ℕ) (Cs : Fin m → Set ℕ), m ≤ 3 ∧
        (∀ t, IsSameOrientChain g δ i j (Cs t)) ∧
        (∀ t, ∃ r₀, Cs t ⊆ stepLine δ r₀) ∧
        (∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (Cs t₁) (Cs t₂)) ∧
        (∀ h, h ∈ twoPairSlot g i j ↔ ∃ t, h ∈ Cs t)) ∧
      (∀ C : Set ℕ, IsSameOrientChain g δ i j C →
        {p : ℕ × ℕ | p.1 ∈ C ∧ IsMaximalWalk (twoPairSlot g i j) δ p.1 p.2}.ncard ≤ 3 ∧
        {p : ℕ × ℕ | p.1 ∈ C ∧ IsMaximalWalk (twoPairSlot g i j) δ p.1 p.2 ∧
          IsUpperStopA H g δ p.1 p.2 (absentPair i j)}.ncard ≤ 2 ∧
        {p : ℕ × ℕ | p.1 ∈ C ∧ IsMaximalWalk (twoPairSlot g i j) δ p.1 p.2 ∧
          IsLowerStopA H g δ p.1 (absentPair i j)}.ncard ≤ 2)) ∧
    {h : ℕ | IsTwoPair g h}.ncard ≤ 27 * Kmax g δ ∧
    rhoContrib g hc (IsTwoPair g) ≤ 27 * Kmax g δ := by
  obtain ⟨hslots, hrho⟩ := proposition_4_5_twopair_core hS hc hW
  refine ⟨hslots, ?_, hrho⟩
  classical
  have hsub : {h : ℕ | IsTwoPair g h} ⊆ ((bettiFinset g hc).filter (IsTwoPair g) : Set ℕ) := by
    intro h ⟨i, j, hij, hh⟩
    rw [Finset.mem_coe, Finset.mem_filter, mem_bettiFinset_iff hS.gen_pos hc]
    have hmpne : matchedPair i ≠ matchedPair j := matchedPair_ne_of_ne hij
    have hne : (compPartition g h).Nonempty := by rw [hh]; simp
    have hpos : 0 < h := by
      obtain ⟨A, hA⟩ := hne; obtain ⟨k, hk⟩ := compPartition_nonempty_mem hA
      have hm := intMem_nonneg (mem_rosales_of_mem_compPartition hA hk)
      have hgk := hS.gen_pos k; omega
    exact ⟨⟨hpos, by rw [← compPartition_card_eq_compCount, hh, Finset.card_pair hmpne]⟩, ⟨i, j, hij, hh⟩⟩
  have hcard_le := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hcard_le
  have hsum_eq : ((bettiFinset g hc).filter (IsTwoPair g)).card = rhoContrib g hc (IsTwoPair g) := by
    rw [rhoContrib_eq_sum]
    symm
    calc ∑ h ∈ (bettiFinset g hc).filter (IsTwoPair g), (compCount g h - 1)
        = ∑ _h ∈ (bettiFinset g hc).filter (IsTwoPair g), 1 := Finset.sum_congr rfl fun h hh => by
            obtain ⟨i, j, hij, htp⟩ := (Finset.mem_filter.mp hh).2
            rw [← compPartition_card_eq_compCount, htp, Finset.card_pair (matchedPair_ne_of_ne hij)]
      _ = ((bettiFinset g hc).filter (IsTwoPair g)).card := by simp
  omega

/-- Theorem 4.7 (Three-Way Pair-Quadruple Reduction): per-chain, total `.ncard`, and `rhoContrib`. -/
theorem theorem_4_7_c6_sharp_of_walks {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g)))
    (hW : WalkCollapseHyp) :
    (∀ C : Set ℕ, IsSameOrientChain g δ 1 2 C →
      {h : ℕ | InSmain01 H g F δ h ∧
        ∃ y : ℕ, (y : ℤ) = pqDualImg01 H g F δ h ∧ y ∈ C}.ncard ≤ 3 * Kmax g δ + 1) ∧
    {h : ℕ | IsPairQuad g h ∧ ¬ IsSpecialFourSum g h}.ncard ≤ 27 * Kmax g δ + 21 ∧
    rhoContrib g hc (fun h => IsPairQuad g h ∧ ¬ IsSpecialFourSum g h) ≤ 27 * Kmax g δ + 21 :=
  ⟨(theorem_4_7_c6_sharp_core hS hW).1, theorem_4_7_rho_core hS hc hW⟩

end BresinskyB.Proofs
