/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import BresinskyB.Defs.Walks
import BresinskyB.Proofs.Foundations
import BresinskyB.Proofs.Sec3_Orbits
import BresinskyB.Proofs.Sec3_NonMatched
public import BresinskyB.Proofs.Sec4_PairQuad
import BresinskyB.Proofs.Sec6_NonAA
import BresinskyB.Proofs.Witnesses

/-!
# Assembly of Theorem 1.1 (Parts 2, 3, and Unified Main Theorem)

Reduces any two-pair slot `(i, j)` (`i ≠ j`) to `B_{01;45}` via an explicit
pair permutation `σ ∈ S₃`, combines the nine stop-type walk bounds with the
sharp witness semigroups to establish `K_max(H) ≤ 3` (sharp), and sums the
four Rosales presentation-budget buckets to prove
`ρ(H) ≤ 81 + 54 K_max(H) + 2 M₃(H) ≤ 249` and `S_CS(6) ≤ 249`.
-/

@[expose] public section

namespace BresinskyB.Proofs

open Bresinsky BresinskyB BresinskyB.Proofs.Sec6

/-! ### Pair permutation sending `{0, 2} ↦ {i, j}` and `1 ↦ absentPair i j` -/

private def pairPermFun (i j : Fin 3) (t : Fin 3) : Fin 3 :=
  if t = 0 then i else if t = 2 then j else absentPair i j

private theorem pairPermFun_bijective {i j : Fin 3} (hij : i ≠ j) :
    Function.Bijective (pairPermFun i j) := by
  fin_cases i <;> fin_cases j <;> simp_all [pairPermFun, absentPair] <;> decide

private noncomputable def pairPermTo02 (i j : Fin 3) (hij : i ≠ j) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (pairPermFun i j) (pairPermFun_bijective hij)

private theorem pairPermTo02_zero {i j : Fin 3} (hij : i ≠ j) :
    pairPermTo02 i j hij 0 = i := by
  simp [pairPermTo02, pairPermFun]

private theorem pairPermTo02_one {i j : Fin 3} (hij : i ≠ j) :
    pairPermTo02 i j hij 1 = absentPair i j := by
  simp [pairPermTo02, pairPermFun]

private theorem pairPermTo02_two {i j : Fin 3} (hij : i ≠ j) :
    pairPermTo02 i j hij 2 = j := by
  simp [pairPermTo02, pairPermFun]

private theorem image_symPerm_false_matchedPair (σ : Equiv.Perm (Fin 3)) (t : Fin 3) :
    (matchedPair t).image (symPerm σ false) = matchedPair (σ t) := by
  ext x
  simp only [Finset.mem_image, matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨y, rfl | rfl, rfl⟩
    · left; exact symPerm_false_even σ t
    · right; exact symPerm_false_odd σ t
  · rintro (rfl | rfl)
    · exact ⟨⟨2 * t.val, by omega⟩, Or.inl rfl, symPerm_false_even σ t⟩
    · exact ⟨⟨2 * t.val + 1, by omega⟩, Or.inr rfl, symPerm_false_odd σ t⟩

private theorem twoPairSlot_pairPermTo02 (g : Fin 6 → ℕ) {i j : Fin 3} (hij : i ≠ j) :
    B0145 (g ∘ symPerm (pairPermTo02 i j hij) false) = twoPairSlot g i j := by
  ext h
  set σ := pairPermTo02 i j hij
  show h ∈ twoPairSlot (g ∘ symPerm σ false) 0 2 ↔ h ∈ twoPairSlot g i j
  simp only [twoPairSlot, Set.mem_setOf_eq]
  have hact : actPartition σ false {matchedPair 0, matchedPair 2} = {matchedPair i, matchedPair j} := by
    simp only [actPartition, Finset.image_insert, Finset.image_singleton,
      image_symPerm_false_matchedPair, σ, pairPermTo02_zero, pairPermTo02_two]
  rw [← hact, compPartition_eq_act_iff]

private theorem lowerStopType_pairPermTo02 (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (δ h₁ : ℕ)
    {i j : Fin 3} (hij : i ≠ j) :
    lowerStopType H (g ∘ symPerm (pairPermTo02 i j hij) false) δ h₁ 0 2 =
      lowerStopType H g δ h₁ i j := by
  classical
  set σ := pairPermTo02 i j hij
  have habs02 : absentPair (0 : Fin 3) 2 = 1 := by decide
  have hA : IsLowerStopA H (g ∘ symPerm σ false) δ h₁ 1 ↔
      IsLowerStopA H g δ h₁ (absentPair i j) := by
    simp only [IsLowerStopA, Function.comp_apply, symPerm_false_odd, σ, pairPermTo02_one]
  have hC : IsLowerStopC H (g ∘ symPerm σ false) δ h₁ 0 2 1 ↔
      IsLowerStopC H g δ h₁ i j (absentPair i j) := by
    simp only [IsLowerStopC, hA, and_congr_right_iff]
    intro _
    constructor
    · rintro ⟨u, hu, v, hv, hmem⟩
      refine ⟨symPerm σ false u, ?_, symPerm σ false v, ?_, hmem⟩
      · have : symPerm σ false u ∈ (matchedPair 0).image (symPerm σ false) :=
          Finset.mem_image_of_mem _ hu
        rwa [image_symPerm_false_matchedPair, pairPermTo02_zero] at this
      · have : symPerm σ false v ∈ (matchedPair 2).image (symPerm σ false) :=
          Finset.mem_image_of_mem _ hv
        rwa [image_symPerm_false_matchedPair, pairPermTo02_two] at this
    · rintro ⟨u, hu, v, hv, hmem⟩
      rw [← pairPermTo02_zero hij, ← image_symPerm_false_matchedPair] at hu
      rw [← pairPermTo02_two hij, ← image_symPerm_false_matchedPair] at hv
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
      exact ⟨u', hu', v', hv', hmem⟩
  simp only [lowerStopType, habs02, hA, hC]

private theorem upperStopType_pairPermTo02 (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (δ h₁ K : ℕ)
    {i j : Fin 3} (hij : i ≠ j) :
    upperStopType H (g ∘ symPerm (pairPermTo02 i j hij) false) δ h₁ K 0 2 =
      upperStopType H g δ h₁ K i j := by
  classical
  set σ := pairPermTo02 i j hij
  have habs02 : absentPair (0 : Fin 3) 2 = 1 := by decide
  have hA : IsUpperStopA H (g ∘ symPerm σ false) δ h₁ K 1 ↔
      IsUpperStopA H g δ h₁ K (absentPair i j) := by
    simp only [IsUpperStopA, Function.comp_apply, symPerm_false_even, σ, pairPermTo02_one]
  have hC : IsUpperStopC H (g ∘ symPerm σ false) δ h₁ K 0 2 1 ↔
      IsUpperStopC H g δ h₁ K i j (absentPair i j) := by
    simp only [IsUpperStopC, hA, and_congr_right_iff]
    intro _
    constructor
    · rintro ⟨u, hu, v, hv, hmem⟩
      refine ⟨symPerm σ false u, ?_, symPerm σ false v, ?_, hmem⟩
      · have : symPerm σ false u ∈ (matchedPair 0).image (symPerm σ false) :=
          Finset.mem_image_of_mem _ hu
        rwa [image_symPerm_false_matchedPair, pairPermTo02_zero] at this
      · have : symPerm σ false v ∈ (matchedPair 2).image (symPerm σ false) :=
          Finset.mem_image_of_mem _ hv
        rwa [image_symPerm_false_matchedPair, pairPermTo02_two] at this
    · rintro ⟨u, hu, v, hv, hmem⟩
      rw [← pairPermTo02_zero hij, ← image_symPerm_false_matchedPair] at hu
      rw [← pairPermTo02_two hij, ← image_symPerm_false_matchedPair] at hv
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
      exact ⟨u', hu', v', hv', hmem⟩
  simp only [upperStopType, habs02, hA, hC]

/-! ### Theorem 1.1(2) assembly from the AA upper bound -/

theorem theorem_1_1_part2_of_aa
    (hAA : ∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ},
      SixConstantStep H g F δ →
      IsMaximalWalk (B0145 g) δ h₁ K →
      lowerStopType H g δ h₁ 0 2 = StopType.A →
      upperStopType H g δ h₁ K 0 2 = StopType.A →
      K ≤ 3) :
    (∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ},
      SixConstantStep H g F δ →
      (∀ (i j : Fin 3) (h₁ K : ℕ), i ≠ j → IsMaximalWalk (twoPairSlot g i j) δ h₁ K →
        ((lowerStopType H g δ h₁ i j = StopType.C ∨ upperStopType H g δ h₁ K i j = StopType.C) →
          K ≤ 1) ∧
        (lowerStopType H g δ h₁ i j = StopType.B → upperStopType H g δ h₁ K i j = StopType.B →
          K ≤ 2) ∧
        (((lowerStopType H g δ h₁ i j = StopType.B ∧ upperStopType H g δ h₁ K i j = StopType.A) ∨
          (lowerStopType H g δ h₁ i j = StopType.A ∧ upperStopType H g δ h₁ K i j = StopType.B)) →
          K ≤ 3) ∧
        (lowerStopType H g δ h₁ i j = StopType.A → upperStopType H g δ h₁ K i j = StopType.A →
          K ≤ 3)) ∧
      Kmax g δ ≤ 3) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) (i j : Fin 3) (h₁ : ℕ),
      SixConstantStep H g F δ ∧ i ≠ j ∧ IsMaximalWalk (twoPairSlot g i j) δ h₁ 2 ∧
      lowerStopType H g δ h₁ i j = StopType.B ∧ upperStopType H g δ h₁ 2 i j = StopType.B) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) (i j : Fin 3) (h₁ : ℕ),
      SixConstantStep H g F δ ∧ i ≠ j ∧ IsMaximalWalk (twoPairSlot g i j) δ h₁ 3 ∧
      lowerStopType H g δ h₁ i j = StopType.B ∧ upperStopType H g δ h₁ 3 i j = StopType.A) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) (i j : Fin 3) (h₁ : ℕ),
      SixConstantStep H g F δ ∧ i ≠ j ∧ IsMaximalWalk (twoPairSlot g i j) δ h₁ 3 ∧
      lowerStopType H g δ h₁ i j = StopType.A ∧ upperStopType H g δ h₁ 3 i j = StopType.B) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) (i j : Fin 3) (h₁ : ℕ),
      SixConstantStep H g F δ ∧ i ≠ j ∧ IsMaximalWalk (twoPairSlot g i j) δ h₁ 3 ∧
      lowerStopType H g δ h₁ i j = StopType.A ∧ upperStopType H g δ h₁ 3 i j = StopType.A) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ),
      SixConstantStep H g F δ ∧ Kmax g δ = 3) := by
  have huniv : ∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ},
      SixConstantStep H g F δ →
      (∀ (i j : Fin 3) (h₁ K : ℕ), i ≠ j → IsMaximalWalk (twoPairSlot g i j) δ h₁ K →
        ((lowerStopType H g δ h₁ i j = StopType.C ∨ upperStopType H g δ h₁ K i j = StopType.C) →
          K ≤ 1) ∧
        (lowerStopType H g δ h₁ i j = StopType.B → upperStopType H g δ h₁ K i j = StopType.B →
          K ≤ 2) ∧
        (((lowerStopType H g δ h₁ i j = StopType.B ∧ upperStopType H g δ h₁ K i j = StopType.A) ∨
          (lowerStopType H g δ h₁ i j = StopType.A ∧ upperStopType H g δ h₁ K i j = StopType.B)) →
          K ≤ 3) ∧
        (lowerStopType H g δ h₁ i j = StopType.A → upperStopType H g δ h₁ K i j = StopType.A →
          K ≤ 3)) ∧
      Kmax g δ ≤ 3 := by
    intro H g F δ hS
    have hslot : ∀ (i j : Fin 3) (h₁ K : ℕ), i ≠ j → IsMaximalWalk (twoPairSlot g i j) δ h₁ K →
        ((lowerStopType H g δ h₁ i j = StopType.C ∨ upperStopType H g δ h₁ K i j = StopType.C) →
          K ≤ 1) ∧
        (lowerStopType H g δ h₁ i j = StopType.B → upperStopType H g δ h₁ K i j = StopType.B →
          K ≤ 2) ∧
        (((lowerStopType H g δ h₁ i j = StopType.B ∧ upperStopType H g δ h₁ K i j = StopType.A) ∨
          (lowerStopType H g δ h₁ i j = StopType.A ∧ upperStopType H g δ h₁ K i j = StopType.B)) →
          K ≤ 3) ∧
        (lowerStopType H g δ h₁ i j = StopType.A → upperStopType H g δ h₁ K i j = StopType.A →
          K ≤ 3) := by
      intro i j h₁ K hij hwalk
      set σ := pairPermTo02 i j hij
      set g' := g ∘ symPerm σ false
      have hS' : SixConstantStep H g' F δ := sixConstantStep_perm hS σ
      have hwalk' : IsMaximalWalk (B0145 g') δ h₁ K := by
        rwa [twoPairSlot_pairPermTo02 g hij]
      have hlo : lowerStopType H g' δ h₁ 0 2 = lowerStopType H g δ h₁ i j :=
        lowerStopType_pairPermTo02 H g δ h₁ hij
      have hhi : upperStopType H g' δ h₁ K 0 2 = upperStopType H g δ h₁ K i j :=
        upperStopType_pairPermTo02 H g δ h₁ K hij
      refine ⟨fun hC => ?_, fun hloB hhiB => ?_, fun hBA => ?_, fun hloA hhiA => ?_⟩
      · exact proposition_6_2_c_kill_proved hS' hwalk' (by rwa [hlo, hhi])
      · exact proposition_6_5_bb_sharp_upper hS' hwalk' (by rwa [hlo]) (by rwa [hhi])
      · exact proposition_6_4_ba_sharp_upper hS' hwalk' (by rwa [hlo, hhi])
      · exact hAA hS' hwalk' (by rwa [hlo]) (by rwa [hhi])
    refine ⟨hslot, ?_⟩
    unfold Kmax
    by_cases hne : Set.Nonempty {K : ℕ | ∃ (i j : Fin 3) (h₁ : ℕ), i ≠ j ∧
      IsMaximalWalk (twoPairSlot g i j) δ h₁ K}
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
    refine csSup_le hne ?_
    rintro K ⟨i, j, h₁, hij, hwalk⟩
    have hcases := hslot i j h₁ K hij hwalk
    cases hlo : lowerStopType H g δ h₁ i j <;> cases hhi : upperStopType H g δ h₁ K i j
    · exact hcases.2.2.2 hlo hhi
    · exact hcases.2.2.1 (Or.inr ⟨hlo, hhi⟩)
    · exact (hcases.1 (Or.inr hhi)).trans (by omega)
    · exact hcases.2.2.1 (Or.inl ⟨hlo, hhi⟩)
    · exact (hcases.2.1 hlo hhi).trans (by omega)
    · exact (hcases.1 (Or.inr hhi)).trans (by omega)
    · exact (hcases.1 (Or.inl hlo)).trans (by omega)
    · exact (hcases.1 (Or.inl hlo)).trans (by omega)
    · exact (hcases.1 (Or.inl hlo)).trans (by omega)
  refine ⟨@huniv, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hS, hwalk, hlo, hhi⟩ := witness_6_5_bb_len_2_proved
    exact ⟨_, gWitnessBB, 323, 39, 0, 2, 159, hS, by decide, hwalk, hlo, hhi⟩
  · obtain ⟨hS, hwalk, hlo, hhi⟩ := witness_6_4_ba_len_3_proved
    exact ⟨_, gWitnessBA, 707, 13, 0, 2, 461, hS, by decide, hwalk, hlo, hhi⟩
  · obtain ⟨hS, _, hwalk, hlo, hhi⟩ := witness_6_4_ab_len_3_proved
    exact ⟨_, gWitnessAB, 407, 7, 0, 2, 299, hS, by decide, hwalk, hlo, hhi⟩
  · obtain ⟨hS, _, hwalk, hlo, hhi⟩ := witness_7_7_aa_len_3_rho_22_proved
    exact ⟨_, gWitnessAA, 605, 11, 0, 2, 411, hS, by decide, hwalk, hlo, hhi⟩
  · obtain ⟨hS, _, hwalk, _, _⟩ := witness_7_7_aa_len_3_rho_22_proved
    refine ⟨_, gWitnessAA, 605, 11, hS, ?_⟩
    have hle : Kmax gWitnessAA 11 ≤ 3 := (huniv hS).2
    have hge : 3 ≤ Kmax gWitnessAA 11 := by
      unfold Kmax
      have hbdd : BddAbove {K : ℕ | ∃ (i j : Fin 3) (h₁ : ℕ), i ≠ j ∧
          IsMaximalWalk (twoPairSlot gWitnessAA i j) 11 h₁ K} := by
        refine ⟨3, ?_⟩
        rintro K ⟨i, j, h₁, hij, hw⟩
        have hcases := (huniv hS).1 i j h₁ K hij hw
        cases hlo : lowerStopType (AddSubmonoid.closure (Set.range gWitnessAA)) gWitnessAA 11 h₁ i j <;>
        cases hhi : upperStopType (AddSubmonoid.closure (Set.range gWitnessAA)) gWitnessAA 11 h₁ K i j
        · exact hcases.2.2.2 hlo hhi
        · exact hcases.2.2.1 (Or.inr ⟨hlo, hhi⟩)
        · exact (hcases.1 (Or.inr hhi)).trans (by omega)
        · exact hcases.2.2.1 (Or.inl ⟨hlo, hhi⟩)
        · exact (hcases.2.1 hlo hhi).trans (by omega)
        · exact (hcases.1 (Or.inr hhi)).trans (by omega)
        · exact (hcases.1 (Or.inl hlo)).trans (by omega)
        · exact (hcases.1 (Or.inl hlo)).trans (by omega)
        · exact (hcases.1 (Or.inl hlo)).trans (by omega)
      exact le_csSup hbdd ⟨0, 2, 411, by decide, hwalk⟩
    omega

/-! ### Theorem 1.1(3) assembly from `M₃ ≤ 3`, `K_max ≤ 3`, and `WalkCollapseHyp` -/

theorem rhoContrib_B123_le {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    rhoContrib g hc (fun h => h ∈ B123 g) ≤ 2 * M3 g := by
  classical
  rw [rhoContrib_eq_sum]
  set S := (bettiFinset g hc).filter (fun h => h ∈ B123 g)
  have hfin : (B123 g).Finite := by
    refine (bettiFinset g hc).finite_toSet.subset fun h hh => ?_
    rw [Finset.mem_coe, mem_bettiFinset_iff hS.gen_pos hc]
    have hpart : compPartition g h = {matchedPair 0, matchedPair 1, matchedPair 2} := hh
    have hcard3 : ({matchedPair 0, matchedPair 1, matchedPair 2} : Finset (Finset (Fin 6))).card = 3 := by
      decide
    have hpos : 0 < h := by
      have hne : (compPartition g h).Nonempty := by rw [hpart]; simp
      obtain ⟨A, hA⟩ := hne; obtain ⟨k, hk⟩ := compPartition_nonempty_mem hA
      have hm := intMem_nonneg (mem_rosales_of_mem_compPartition hA hk)
      have hgk := hS.gen_pos k; omega
    exact ⟨hpos, by rw [← compPartition_card_eq_compCount, hpart, hcard3]; omega⟩
  have hcard : S.card ≤ M3 g := by
    have hsub : (S : Set ℕ) ⊆ B123 g := fun h hh => (Finset.mem_filter.mp hh).2
    have hle := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset] at hle
    exact hle
  calc ∑ h ∈ S, (compCount g h - 1)
      ≤ ∑ _h ∈ S, 2 := Finset.sum_le_sum fun h hh => by
          have hpart : compPartition g h = {matchedPair 0, matchedPair 1, matchedPair 2} :=
            (Finset.mem_filter.mp hh).2
          have hcard3 : ({matchedPair 0, matchedPair 1, matchedPair 2} : Finset (Finset (Fin 6))).card = 3 := by
            decide
          rw [← compPartition_card_eq_compCount, hpart, hcard3]
    _ = 2 * S.card := by simp [mul_comm]
    _ ≤ 2 * M3 g := by omega

theorem theorem_1_1_part3_of_bounds
    (hW : WalkCollapseHyp)
    (hM3 : ∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ},
      SixConstantStep H g F δ → M3 g ≤ 3)
    (hKmax : ∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ},
      SixConstantStep H g F δ → Kmax g δ ≤ 3) :
    (∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ},
      SixConstantStep H g F δ →
      presentationNumber g ≤ 81 + 54 * Kmax g δ + 2 * M3 g ∧
      81 + 54 * Kmax g δ + 2 * M3 g ≤ 249) ∧
    S_CS6 ≤ 249 := by
  have hbound : ∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ},
      SixConstantStep H g F δ →
      presentationNumber g ≤ 81 + 54 * Kmax g δ + 2 * M3 g ∧
      81 + 54 * Kmax g δ + 2 * M3 g ≤ 249 := by
    intro H g F δ hS
    have hc : HasConductor (AddSubmonoid.closure (Set.range g)) := by
      rw [hS.generates]; exact hS.hasConductor
    have hros : presentationNumber g = rhoContrib g hc (fun _ => True) := by
      rw [rosales_presentation_formula_proved hS.gen_pos hc, rhoContrib_eq_sum]
      simp
    have hcov : ∀ h, True →
        (¬ IsPureMatchedBetti g h) ∨
          (IsTwoPair g h ∨ ((IsPairQuad g h ∧ ¬ IsSpecialFourSum g h) ∨ h ∈ B123 g)) := by
      intro h _
      by_cases hp : IsPureMatchedBetti g h
      · exact Or.inr hp
      · exact Or.inl hp
    have hsplit0 := @rhoContrib_mono _ g hc (fun _ => True) _ (fun h _ _ => hcov h trivial) hS.gen_pos
    have hsplit1 := rhoContrib_or_le g hc
      (fun h => ¬ IsPureMatchedBetti g h)
      (fun h => IsTwoPair g h ∨ ((IsPairQuad g h ∧ ¬ IsSpecialFourSum g h) ∨ h ∈ B123 g))
    have hsplit2 := rhoContrib_or_le g hc
      (IsTwoPair g)
      (fun h => (IsPairQuad g h ∧ ¬ IsSpecialFourSum g h) ∨ h ∈ B123 g)
    have hsplit3 := rhoContrib_or_le g hc
      (fun h => IsPairQuad g h ∧ ¬ IsSpecialFourSum g h)
      (fun h => h ∈ B123 g)
    have h60 : rhoContrib g hc (fun h => ¬ IsPureMatchedBetti g h) ≤ 60 :=
      proposition_3_4_nonmatched_budget_proved hS hc
    have h2p : rhoContrib g hc (IsTwoPair g) ≤ 27 * Kmax g δ :=
      (proposition_4_5_twopair_budget_of_walks hS hc hW).2.2
    have hpq : rhoContrib g hc (fun h => IsPairQuad g h ∧ ¬ IsSpecialFourSum g h) ≤
        27 * Kmax g δ + 21 :=
      (theorem_4_7_c6_sharp_of_walks hS hc hW).2.2
    have h3p : rhoContrib g hc (fun h => h ∈ B123 g) ≤ 2 * M3 g :=
      rhoContrib_B123_le hS hc
    have hm3 := hM3 hS
    have hkm := hKmax hS
    omega
  refine ⟨@hbound, ?_⟩
  unfold S_CS6
  apply sSup_le
  rintro r ⟨H, g, F, δ, hS, rfl⟩
  have hle := hbound hS
  exact_mod_cast (hle.1.trans hle.2)

/-- From a strictly positive off-diagonal Herzog relation `m₁ g₁ = r₁(1) g₃ + r₁(2) g₅`
(`r₁(1), r₁(2) ≥ 1`), neither CI relation `m₁ g₁ = m₅ g₅` nor `m₁ g₁ = m₃ g₃` can hold. -/
theorem herzog_pos_rel0_rules_out_ci {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {r₁ : Fin 3 → ℕ}
    (hr₁ : IsHerzogRel3 (gUp g) 0 r₁) (hr1_1 : 1 ≤ r₁ 1) (hr1_2 : 1 ≤ r₁ 2) :
    minMult3 (gUp g) 0 * g 1 ≠ minMult3 (gUp g) 2 * g 5 ∧
    minMult3 (gUp g) 0 * g 1 ≠ minMult3 (gUp g) 1 * g 3 := by
  have hrel : minMult3 (gUp g) 0 * g 1 = r₁ 1 * g 3 + r₁ 2 * g 5 := by
    have h := hr₁.2
    change minMult3 (gUp g) 0 * g 1 = r₁ 0 * g 1 + r₁ 1 * g 3 + r₁ 2 * g 5 at h
    rw [hr₁.1, zero_mul, zero_add] at h
    exact h
  have hg3 : 0 < g 3 := hS.gen_pos 3
  have hg5 : 0 < g 5 := hS.gen_pos 5
  constructor
  · intro heq
    have hlt : r₁ 2 < minMult3 (gUp g) 2 := by nlinarith only [hrel, heq, hr1_1, hg3, hg5]
    have hle := minMult3_le (v := gUp g) (i := 2) (m := minMult3 (gUp g) 2 - r₁ 2)
      (r := ![0, r₁ 1, 0]) (by omega) (by simp) (by
        change (minMult3 (gUp g) 2 - r₁ 2) * g 5 = 0 * g 1 + r₁ 1 * g 3 + 0 * g 5
        have hsub : (minMult3 (gUp g) 2 - r₁ 2) * g 5 + r₁ 2 * g 5 = minMult3 (gUp g) 2 * g 5 := by
          rw [← add_mul, Nat.sub_add_cancel (by omega)]
        omega)
    omega
  · intro heq
    have hlt : r₁ 1 < minMult3 (gUp g) 1 := by nlinarith only [hrel, heq, hr1_2, hg3, hg5]
    have hle := minMult3_le (v := gUp g) (i := 1) (m := minMult3 (gUp g) 1 - r₁ 1)
      (r := ![0, 0, r₁ 2]) (by omega) (by simp) (by
        change (minMult3 (gUp g) 1 - r₁ 1) * g 3 = 0 * g 1 + 0 * g 3 + r₁ 2 * g 5
        have hsub : (minMult3 (gUp g) 1 - r₁ 1) * g 3 + r₁ 1 * g 3 = minMult3 (gUp g) 1 * g 3 := by
          rw [← add_mul, Nat.sub_add_cancel (by omega)]
        omega)
    omega

/-- Section 2 binary-submonoid properties: (1) an unwrapped representation in `S_{2i, 2i+1}`
is unique among all nonnegative combinations of `g_{2i}, g_{2i+1}`; (2) Sylvester symmetry
on `Γ_i ℤ` with Frobenius threshold `F_i = c_{2i,2i+1} g_{2i} - g_{2i} - g_{2i+1}`;
(3) `F_i` is the largest gap of `S_{2i, 2i+1}` in `Γ_i ℤ`. -/
theorem sec2_pair_unwrapped_unique_and_sylvester_proved {k : ℕ} {H : AddSubmonoid ℕ}
    {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) (i : Fin k) :
    (∀ x a₁ b₁ a₂ b₂ : ℕ,
      IsUnwrappedRep g i x a₁ b₁ →
      a₂ * g ⟨2 * i.val, by omega⟩ + b₂ * g ⟨2 * i.val + 1, by omega⟩ = x →
      a₁ = a₂ ∧ b₁ = b₂) ∧
    (∀ y : ℤ, (pairGcd g i : ℤ) ∣ y →
      (¬ IntMem (pairSubmonoid g i) y ↔
       IntMem (pairSubmonoid g i)
         ((cLo g i * g ⟨2 * i.val, by omega⟩ : ℕ) - (g ⟨2 * i.val, by omega⟩ : ℤ) -
           (g ⟨2 * i.val + 1, by omega⟩ : ℤ) - y))) ∧
    (¬ IntMem (pairSubmonoid g i)
        ((cLo g i * g ⟨2 * i.val, by omega⟩ : ℕ) - (g ⟨2 * i.val, by omega⟩ : ℤ) -
          (g ⟨2 * i.val + 1, by omega⟩ : ℤ)) ∧
     ∀ y : ℤ, (pairGcd g i : ℤ) ∣ y →
       ((cLo g i * g ⟨2 * i.val, by omega⟩ : ℕ) - (g ⟨2 * i.val, by omega⟩ : ℤ) -
         (g ⟨2 * i.val + 1, by omega⟩ : ℤ) < y) →
       IntMem (pairSubmonoid g i) y) := by
  refine ⟨?_, fun y hdvd => sylvester_pair_symm hS i hdvd, ?_, ?_⟩
  · intro x a₁ b₁ a₂ b₂ h1 h2
    have hΓ := pairGcd_pos hS i
    have ha : pairGcd g i ∣ g ⟨2 * i.val, by omega⟩ := Nat.gcd_dvd_left _ _
    have hb : pairGcd g i ∣ g ⟨2 * i.val + 1, by omega⟩ := Nat.gcd_dvd_right _ _
    have hmul1 : cHi g i * pairGcd g i = g ⟨2 * i.val, by omega⟩ := Nat.div_mul_cancel ha
    have hmul2 : cLo g i * pairGcd g i = g ⟨2 * i.val + 1, by omega⟩ := Nat.div_mul_cancel hb
    have heq : a₁ * cHi g i + b₁ * cLo g i = a₂ * cHi g i + b₂ * cLo g i := by
      have hraw := h1.2.2.trans h2.symm
      nlinarith
    have hcop : Nat.Coprime (cHi g i) (cLo g i) := cHi_coprime_cLo hS i
    have hdiv : (cLo g i : ℤ) ∣ ((a₂ : ℤ) - (a₁ : ℤ)) * (cHi g i : ℤ) := by
      refine ⟨(b₁ : ℤ) - (b₂ : ℤ), ?_⟩
      linarith [show ((a₁ * cHi g i + b₁ * cLo g i : ℕ) : ℤ) =
        ((a₂ * cHi g i + b₂ * cLo g i : ℕ) : ℤ) by exact_mod_cast heq]
    have hdiva : (cLo g i : ℤ) ∣ ((a₂ : ℤ) - (a₁ : ℤ)) :=
      (Nat.isCoprime_iff_coprime.mpr hcop.symm).dvd_of_dvd_mul_right hdiv
    obtain ⟨q, hq⟩ := hdiva
    have hcHi_pos : 0 < cHi g i := cHi_pos hS i
    have hcLo_pos : 0 < cLo g i := by have := cHi_lt_cLo hS i; omega
    have hq0 : q = 0 := by
      have hlt1 : a₁ < cLo g i := h1.1
      have hlt2 : b₁ < cHi g i := h1.2.1
      have hqb : (b₁ : ℤ) - (b₂ : ℤ) = q * (cHi g i : ℤ) := by
        have hZ : ((a₁ : ℤ) * cHi g i + (b₁ : ℤ) * cLo g i) =
            ((a₂ : ℤ) * cHi g i + (b₂ : ℤ) * cLo g i) := by exact_mod_cast heq
        nlinarith only [hZ, hq, hcLo_pos]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have : (a₂ : ℤ) - (a₁ : ℤ) ≤ -(cLo g i : ℤ) := by nlinarith only [hq, hneg, hcLo_pos]
        omega
      · have : (cHi g i : ℤ) ≤ (b₁ : ℤ) - (b₂ : ℤ) := by nlinarith only [hqb, hpos, hcHi_pos]
        omega
    rw [hq0, mul_zero] at hq
    have haeq : a₁ = a₂ := by omega
    have hbeq : b₁ = b₂ := by nlinarith only [heq, haeq, hcLo_pos]
    exact ⟨haeq, hbeq⟩
  · have hsym := sylvester_pair_symm hS i (y := 0) (dvd_zero _)
    have h0 : IntMem (pairSubmonoid g i) 0 := ⟨0, AddSubmonoid.zero_mem _, rfl⟩
    intro hmem
    have h0' : ¬ IntMem (pairSubmonoid g i) 0 := hsym.mpr (by simpa using hmem)
    exact h0' h0
  · intro y hdvd hgt
    have hsym := sylvester_pair_symm hS i hdvd
    by_contra hnot
    have hneg := hsym.mp hnot
    obtain ⟨m, _, hmeq⟩ := hneg
    omega

/-- Finiteness of the set of all maximal contiguous two-pair walks `(h₁, K)` in any
two-pair slot `twoPairSlot g i j` (`i ≠ j`), guaranteeing that all walk-count `Set.ncard`
bounds in Lemmas 4.3–4.4 and Proposition 4.5 count finite sets. -/
theorem maximal_walks_finite_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (i j : Fin 3) (hij : i ≠ j) :
    {p : ℕ × ℕ | IsMaximalWalk (twoPairSlot g i j) δ p.1 p.2}.Finite := by
  have hc : HasConductor (AddSubmonoid.closure (Set.range g)) := by
    rw [hS.generates]; exact hS.hasConductor
  set B := bettiFinset g hc
  have hslot_sub : ∀ h ∈ twoPairSlot g i j, h ∈ B := by
    intro h hh
    rw [mem_bettiFinset_iff hS.gen_pos hc]
    have hmpne : matchedPair i ≠ matchedPair j := by fin_cases i <;> fin_cases j <;> simp_all [matchedPair, matchedPairK] <;> decide
    have hne : (compPartition g h).Nonempty := by rw [hh]; simp
    have hpos : 0 < h := by
      obtain ⟨A, hA⟩ := hne; obtain ⟨k, hk⟩ := compPartition_nonempty_mem hA
      have hm := intMem_nonneg (mem_rosales_of_mem_compPartition hA hk)
      have hgk := hS.gen_pos k; omega
    exact ⟨hpos, by rw [← compPartition_card_eq_compCount, hh, Finset.card_pair hmpne]⟩
  refine ((B ×ˢ Finset.range (B.card + 1) : Finset (ℕ × ℕ)).finite_toSet).subset ?_
  rintro ⟨h₁, K⟩ hwalk
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
  have hh1 : h₁ ∈ B := hslot_sub h₁ (by simpa using hwalk.1.2 0 hwalk.1.1)
  have hK_le : K ≤ B.card := by
    have hinj : Function.Injective (fun r : Fin K => h₁ + r.val * δ) := fun r₁ r₂ hEq => by
      have hδ := hS.hδ
      exact Fin.ext (by nlinarith only [hEq, hδ])
    have hsub : Finset.univ.image (fun r : Fin K => h₁ + r.val * δ) ⊆ B := by
      intro x hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      exact hslot_sub _ (hwalk.1.2 r.val r.isLt)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hcard
    exact hcard
  exact ⟨hh1, by omega⟩

end BresinskyB.Proofs
