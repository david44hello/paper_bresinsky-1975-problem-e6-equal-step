/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import BresinskyB.Proofs.Sec7_AA_GammaPos
import all Bresinsky.GeneratorGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Section 7: Double-Stopped (`AA`) Walks (`K ≤ 3`) — Lemma 7.5 and Theorem 7.7
-/

@[expose] public section

namespace BresinskyB.Proofs.Sec7

open Bresinsky BresinskyB BresinskyB.Proofs BresinskyB.Proofs.Sec6

/-! ### Lemma 7.5: Eliminating Simultaneous Exceeding Corners When `g₀ = max` or `g₄ = max` -/

/-- Helper for Lemma 7.5 Case 2 (`g₄ = max`): extracts `r₅` (`1 ≤ r₅ 1`) and `r₃`
from `r₁` (`1 ≤ r₁ 1 < m₃`, `1 ≤ r₁ 2`), handling both non-CI and CI (`m₃ g₃ = m₅ g₅`). -/
private theorem aa_g4_herzog_up {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {r₁ : Fin 3 → ℕ}
    (hr1_rel : IsHerzogRel3 (gUp g) 0 r₁) (hr1_1 : 1 ≤ r₁ 1) (hr1_2 : 1 ≤ r₁ 2)
    (hr1_1_lt : r₁ 1 < minMult3 (gUp g) 1) :
    ∃ (r₅ r₃ : Fin 3 → ℕ),
      IsHerzogRel3 (gUp g) 2 r₅ ∧ 1 ≤ r₅ 1 ∧
      IsHerzogRel3 (gUp g) 1 r₃ ∧
      ((1 ≤ r₃ 0 ∧ r₁ 2 + r₃ 2 = minMult3 (gUp g) 2) ∨
       (r₃ 0 = 0 ∧ r₃ 2 = minMult3 (gUp g) 2)) := by
  have hr1_e : minMult3 (gUp g) 0 * g 1 = r₁ 1 * g 3 + r₁ 2 * g 5 := by
    have h := hr1_rel.2
    change minMult3 (gUp g) 0 * g 1 = r₁ 0 * g 1 + r₁ 1 * g 3 + r₁ 2 * g 5 at h
    rw [hr1_rel.1, zero_mul, zero_add] at h; exact h
  rcases herzog_three_gen_proved (gUp g) (gUp_pos hS) (gUp_min hS) with
    ⟨_, i, j, k, _, hij, hik, hjk, hci_eq, _, _⟩ |
    ⟨_, r, hr_spec, hr_pos, hr_uniq, hv_sum, _⟩
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · -- `k = 0`: `m₃ g 3 = m₅ g 5`
      have hm35 : minMult3 (gUp g) 1 * g 3 = minMult3 (gUp g) 2 * g 5 := by
        have hij_c : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by fin_cases i <;> fin_cases j <;> simp at hij hik hjk ⊢
        rcases hij_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [gUp] using hci_eq
        · simpa [gUp] using hci_eq.symm
      have hm3_pos : 1 ≤ minMult3 (gUp g) 1 := (minMult3_spec (gUp g) (gUp_pos hS) 1).1
      refine ⟨![0, minMult3 (gUp g) 1, 0], ![0, 0, minMult3 (gUp g) 2],
        ⟨by simp, by change minMult3 (gUp g) 2 * g 5 = 0 * g 1 + minMult3 (gUp g) 1 * g 3 + 0 * g 5; linarith only [hm35]⟩,
        by simpa using hm3_pos,
        ⟨by simp, by change minMult3 (gUp g) 1 * g 3 = 0 * g 1 + 0 * g 3 + minMult3 (gUp g) 2 * g 5; linarith only [hm35]⟩,
        Or.inr ⟨by simp, by simp⟩⟩
    · -- `k = 1`: `m₁ g 1 = m₅ g 5`, impossible since `1 ≤ r₁ 1 < m₃`
      exfalso
      have hm15 : minMult3 (gUp g) 0 * g 1 = minMult3 (gUp g) 2 * g 5 := by
        have hij_c : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by fin_cases i <;> fin_cases j <;> simp at hij hik hjk ⊢
        rcases hij_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [gUp] using hci_eq
        · simpa [gUp] using hci_eq.symm
      have hpos3 : 0 < r₁ 1 * g 3 := Nat.mul_pos hr1_1 (hS.gen_pos 3)
      have hr12_lt : r₁ 2 < minMult3 (gUp g) 2 :=
        Nat.lt_of_mul_lt_mul_right (show r₁ 2 * g 5 < minMult3 (gUp g) 2 * g 5 by linarith only [hm15, hr1_e, hpos3])
      have hm3_le : minMult3 (gUp g) 1 ≤ r₁ 1 := by
        apply minMult3_le (r := ![0, 0, minMult3 (gUp g) 2 - r₁ 2]) hr1_1 (by simp)
        change r₁ 1 * g 3 = 0 * g 1 + 0 * g 3 + (minMult3 (gUp g) 2 - r₁ 2) * g 5
        have hsub : minMult3 (gUp g) 2 * g 5 = (minMult3 (gUp g) 2 - r₁ 2) * g 5 + r₁ 2 * g 5 := by
          have : minMult3 (gUp g) 2 = (minMult3 (gUp g) 2 - r₁ 2) + r₁ 2 := (Nat.sub_add_cancel (by omega)).symm
          conv_lhs => rw [this, add_mul]
        linarith only [hm15, hr1_e, hsub]
      omega
    · -- `k = 2`: `m₁ g 1 = m₃ g 3`, impossible since `(m₃ - r₁ 1) g 3 = r₁ 2 g 5`
      exfalso
      have hm13 : minMult3 (gUp g) 0 * g 1 = minMult3 (gUp g) 1 * g 3 := by
        have hij_c : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by fin_cases i <;> fin_cases j <;> simp at hij hik hjk ⊢
        rcases hij_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [gUp] using hci_eq
        · simpa [gUp] using hci_eq.symm
      have hm3_le : minMult3 (gUp g) 1 ≤ minMult3 (gUp g) 1 - r₁ 1 := by
        apply minMult3_le (r := ![0, 0, r₁ 2]) (by omega) (by simp)
        change (minMult3 (gUp g) 1 - r₁ 1) * g 3 = 0 * g 1 + 0 * g 3 + r₁ 2 * g 5
        have hsub : minMult3 (gUp g) 1 * g 3 = (minMult3 (gUp g) 1 - r₁ 1) * g 3 + r₁ 1 * g 3 := by
          have : minMult3 (gUp g) 1 = (minMult3 (gUp g) 1 - r₁ 1) + r₁ 1 := (Nat.sub_add_cancel (by omega)).symm
          conv_lhs => rw [this, add_mul]
        linarith only [hm13, hr1_e, hsub]
      omega
  · have hu0 : r₁ = r 0 := hr_uniq 0 r₁ hr1_rel
    have hsum2 := hv_sum 2
    simp only [herzogVec3, ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] at hsum2
    have h02 : r 0 2 = r₁ 2 := by rw [hu0]
    refine ⟨r 2, r 1, hr_spec 2, hr_pos 2 1 (by decide), hr_spec 1, Or.inl ⟨hr_pos 1 0 (by decide), ?_⟩⟩
    rw [h02] at hsum2; omega

/-- DN mirror of `aa_g4_herzog_up`. -/
private theorem aa_g4_herzog_dn {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {r'₀ : Fin 3 → ℕ}
    (hr0_rel : IsHerzogRel3 (gDn g) 0 r'₀) (hr0_1 : 1 ≤ r'₀ 1) (hr0_2 : 1 ≤ r'₀ 2)
    (hr0_1_lt : r'₀ 1 < minMult3 (gDn g) 1) :
    ∃ (r'₄ r'₂ : Fin 3 → ℕ),
      IsHerzogRel3 (gDn g) 2 r'₄ ∧ 1 ≤ r'₄ 1 ∧
      IsHerzogRel3 (gDn g) 1 r'₂ ∧
      ((1 ≤ r'₂ 0 ∧ r'₀ 2 + r'₂ 2 = minMult3 (gDn g) 2) ∨
       (r'₂ 0 = 0 ∧ r'₂ 2 = minMult3 (gDn g) 2)) := by
  have hr0_e : minMult3 (gDn g) 0 * g 0 = r'₀ 1 * g 2 + r'₀ 2 * g 4 := by
    have h := hr0_rel.2
    change minMult3 (gDn g) 0 * g 0 = r'₀ 0 * g 0 + r'₀ 1 * g 2 + r'₀ 2 * g 4 at h
    rw [hr0_rel.1, zero_mul, zero_add] at h; exact h
  rcases herzog_three_gen_proved (gDn g) (gDn_pos hS) (gDn_min hS) with
    ⟨_, i, j, k, _, hij, hik, hjk, hci_eq, _, _⟩ |
    ⟨_, r, hr_spec, hr_pos, hr_uniq, hv_sum, _⟩
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · have hm24 : minMult3 (gDn g) 1 * g 2 = minMult3 (gDn g) 2 * g 4 := by
        have hij_c : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by fin_cases i <;> fin_cases j <;> simp at hij hik hjk ⊢
        rcases hij_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [gDn] using hci_eq
        · simpa [gDn] using hci_eq.symm
      have hm2_pos : 1 ≤ minMult3 (gDn g) 1 := (minMult3_spec (gDn g) (gDn_pos hS) 1).1
      refine ⟨![0, minMult3 (gDn g) 1, 0], ![0, 0, minMult3 (gDn g) 2],
        ⟨by simp, by change minMult3 (gDn g) 2 * g 4 = 0 * g 0 + minMult3 (gDn g) 1 * g 2 + 0 * g 4; linarith only [hm24]⟩,
        by simpa using hm2_pos,
        ⟨by simp, by change minMult3 (gDn g) 1 * g 2 = 0 * g 0 + 0 * g 2 + minMult3 (gDn g) 2 * g 4; linarith only [hm24]⟩,
        Or.inr ⟨by simp, by simp⟩⟩
    · exfalso
      have hm04 : minMult3 (gDn g) 0 * g 0 = minMult3 (gDn g) 2 * g 4 := by
        have hij_c : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by fin_cases i <;> fin_cases j <;> simp at hij hik hjk ⊢
        rcases hij_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [gDn] using hci_eq
        · simpa [gDn] using hci_eq.symm
      have hpos2 : 0 < r'₀ 1 * g 2 := Nat.mul_pos hr0_1 (hS.gen_pos 2)
      have hr02_lt : r'₀ 2 < minMult3 (gDn g) 2 :=
        Nat.lt_of_mul_lt_mul_right (show r'₀ 2 * g 4 < minMult3 (gDn g) 2 * g 4 by linarith only [hm04, hr0_e, hpos2])
      have hm2_le : minMult3 (gDn g) 1 ≤ r'₀ 1 := by
        apply minMult3_le (r := ![0, 0, minMult3 (gDn g) 2 - r'₀ 2]) hr0_1 (by simp)
        change r'₀ 1 * g 2 = 0 * g 0 + 0 * g 2 + (minMult3 (gDn g) 2 - r'₀ 2) * g 4
        have hsub : minMult3 (gDn g) 2 * g 4 = (minMult3 (gDn g) 2 - r'₀ 2) * g 4 + r'₀ 2 * g 4 := by
          have : minMult3 (gDn g) 2 = (minMult3 (gDn g) 2 - r'₀ 2) + r'₀ 2 := (Nat.sub_add_cancel (by omega)).symm
          conv_lhs => rw [this, add_mul]
        linarith only [hm04, hr0_e, hsub]
      omega
    · exfalso
      have hm02 : minMult3 (gDn g) 0 * g 0 = minMult3 (gDn g) 1 * g 2 := by
        have hij_c : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by fin_cases i <;> fin_cases j <;> simp at hij hik hjk ⊢
        rcases hij_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [gDn] using hci_eq
        · simpa [gDn] using hci_eq.symm
      have hm2_le : minMult3 (gDn g) 1 ≤ minMult3 (gDn g) 1 - r'₀ 1 := by
        apply minMult3_le (r := ![0, 0, r'₀ 2]) (by omega) (by simp)
        change (minMult3 (gDn g) 1 - r'₀ 1) * g 2 = 0 * g 0 + 0 * g 2 + r'₀ 2 * g 4
        have hsub : minMult3 (gDn g) 1 * g 2 = (minMult3 (gDn g) 1 - r'₀ 1) * g 2 + r'₀ 1 * g 2 := by
          have : minMult3 (gDn g) 1 = (minMult3 (gDn g) 1 - r'₀ 1) + r'₀ 1 := (Nat.sub_add_cancel (by omega)).symm
          conv_lhs => rw [this, add_mul]
        linarith only [hm02, hr0_e, hsub]
      omega
  · have hu0 : r'₀ = r 0 := hr_uniq 0 r'₀ hr0_rel
    have hsum2 := hv_sum 2
    simp only [herzogVec3, ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] at hsum2
    have h02 : r 0 2 = r'₀ 2 := by rw [hu0]
    refine ⟨r 2, r 1, hr_spec 2, hr_pos 2 1 (by decide), hr_spec 1, Or.inl ⟨hr_pos 1 0 (by decide), ?_⟩⟩
    rw [h02] at hsum2; omega

/-- Step 2.0 UP: when `g₀, g₂ < g₄` and `r₅ 1 ≥ 1`, we have `c₁ + d₁ + ε₁ + 1 ≤ m₅`. -/
private theorem aa_g4_step20_up {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (hK4 : 4 ≤ K)
    {c₁ d₁ cK dK β₁ ε₁ : ℕ}
    (hK_no2 : ¬ IntMem H (((h₁ + (K - 1) * δ : ℕ) : ℤ) - g 2))
    (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁) (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK)
    (hcK : 1 ≤ cK) (hd1 : 1 ≤ d₁) (hsc : cK + (K - 1) = c₁) (hsd : dK = d₁ + (K - 1))
    (hW1 : ((β₁ * g 1 + ε₁ * g 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ)) (hsum : β₁ + ε₁ = K)
    (hm5_bd : dK + 1 ≤ minMult3 (gUp g) 2)
    (hg04 : g 0 < g 4) (hg24 : g 2 < g 4)
    {r₅ : Fin 3 → ℕ} (hr5_rel : IsHerzogRel3 (gUp g) 2 r₅) (hr5_1 : 1 ≤ r₅ 1) :
    c₁ + d₁ + ε₁ + 1 ≤ minMult3 (gUp g) 2 := by
  have hs0 : g 1 = g 0 + δ := hS.step 0
  have hs1 : g 3 = g 2 + δ := hS.step 1
  have hs2 : g 5 = g 4 + δ := hS.step 2
  have hr5_e : minMult3 (gUp g) 2 * g 5 = r₅ 0 * g 1 + r₅ 1 * g 3 := by
    have h := hr5_rel.2
    change minMult3 (gUp g) 2 * g 5 = r₅ 0 * g 1 + r₅ 1 * g 3 + r₅ 2 * g 5 at h
    rw [hr5_rel.1, zero_mul, add_zero] at h; exact h
  have hr5_sum_gt : minMult3 (gUp g) 2 < r₅ 0 + r₅ 1 := by
    have h1 : r₅ 0 * g 1 ≤ r₅ 0 * g 5 := Nat.mul_le_mul_left _ (by omega)
    have h2 : r₅ 1 * g 3 < r₅ 1 * g 5 := Nat.mul_lt_mul_of_pos_left (by omega) hr5_1
    have h3 : minMult3 (gUp g) 2 * g 5 < (r₅ 0 + r₅ 1) * g 5 := by rw [add_mul]; omega
    exact Nat.lt_of_mul_lt_mul_right h3
  have hk0_ge : cK + 1 ≤ minMult3 (gUp g) 2 - dK := by
    by_contra hlt
    set k0 := minMult3 (gUp g) 2 - dK
    have hk0_pos : 1 ≤ k0 := by omega
    set j3 := min k0 (r₅ 1)
    have hj3_pos : 1 ≤ j3 := by omega
    set j1 := k0 - j3
    apply hK_no2
    refine ⟨j1 * g 0 + (r₅ 0 - j1) * g 1 + (j3 - 1) * g 2 + (r₅ 1 - j3) * g 3 + (cK - k0) * g 4,
      by simpa only [zero_mul, add_zero, zero_add] using
        linComb_mem hS j1 (r₅ 0 - j1) (j3 - 1) (r₅ 1 - j3) (cK - k0) 0, ?_⟩
    have eK2 : (cK : ℤ) * g 4 + dK * g 5 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_2.2.2
    have hr5z : (minMult3 (gUp g) 2 : ℤ) * g 5 = r₅ 0 * g 1 + r₅ 1 * g 3 := by exact_mod_cast hr5_e
    have _c0 : ((r₅ 0 - j1 : ℕ) : ℤ) = (r₅ 0 : ℤ) - j1 := by omega
    have _c1 : ((j3 - 1 : ℕ) : ℤ) = (j3 : ℤ) - 1 := by omega
    have _c2 : ((r₅ 1 - j3 : ℕ) : ℤ) = (r₅ 1 : ℤ) - j3 := by omega
    have _c3 : ((cK - k0 : ℕ) : ℤ) = (cK : ℤ) - ((minMult3 (gUp g) 2 : ℤ) - dK) := by omega
    have _cj : (j1 : ℤ) = ((minMult3 (gUp g) 2 : ℤ) - dK) - j3 := by omega
    push_cast at eK2 hr5z ⊢; simp only [_c0, _c1, _c2, _c3, _cj,
      show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
      show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1,
      show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at eK2 hr5z ⊢
    ring_nf at eK2 hr5z ⊢; linarith only [eK2, hr5z]
  by_contra hlt
  set k := minMult3 (gUp g) 2 - (d₁ + ε₁)
  have hk_ge : 1 ≤ k := by omega
  have hk_le_c1 : k ≤ c₁ := by omega
  have hk_le_r : k ≤ r₅ 0 + (r₅ 1 - 1) := by omega
  set k1 := min k (r₅ 0)
  set k3 := k - k1
  apply hS.symmetric.greatest_gap.1
  refine ⟨k1 * g 0 + (β₁ + (r₅ 0 - k1)) * g 1 + k3 * g 2 + (r₅ 1 - 1 - k3) * g 3 + (c₁ - k) * g 4,
    by simpa only [zero_mul, add_zero, zero_add] using
      linComb_mem hS k1 (β₁ + (r₅ 0 - k1)) k3 (r₅ 1 - 1 - k3) (c₁ - k) 0, ?_⟩
  have e12 : (c₁ : ℤ) * g 4 + d₁ * g 5 = h₁ := by exact_mod_cast hrep1_2.2.2
  have hr5z : (minMult3 (gUp g) 2 : ℤ) * g 5 = r₅ 0 * g 1 + r₅ 1 * g 3 := by exact_mod_cast hr5_e
  have _c0 : ((r₅ 0 - k1 : ℕ) : ℤ) = (r₅ 0 : ℤ) - k1 := by omega
  have _c1 : ((r₅ 1 - 1 - k3 : ℕ) : ℤ) = (r₅ 1 : ℤ) - 1 - k3 := by omega
  have _c2 : ((c₁ - k : ℕ) : ℤ) = (c₁ : ℤ) - ((minMult3 (gUp g) 2 : ℤ) - (d₁ + ε₁)) := by omega
  have _ck3 : (k3 : ℤ) = ((minMult3 (gUp g) 2 : ℤ) - (d₁ + ε₁)) - k1 := by omega
  push_cast at hW1 ⊢; simp only [_c0, _c1, _c2, _ck3,
    show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
    show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1,
    show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at e12 hr5z hW1 ⊢
  ring_nf at e12 hr5z hW1 ⊢; linarith only [e12, hr5z, hW1]

/-- Step 2.0 DN: when `g₀, g₂ < g₄` and `r'₄ 1 ≥ 1`, we have `c₁ + d₁ + ε₁ + 1 ≤ m'₄`. -/
private theorem aa_g4_step20_dn {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (hK4 : 4 ≤ K)
    {c₁ d₁ cK dK β₁ ε₁ : ℕ}
    (h1_no3 : ¬ IntMem H ((h₁ : ℤ) - g 3))
    (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁) (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK)
    (hcK : 1 ≤ cK) (hd1 : 1 ≤ d₁) (hsc : cK + (K - 1) = c₁) (hsd : dK = d₁ + (K - 1))
    (hWK : ((β₁ * g 0 + ε₁ * g 4 : ℕ) : ℤ) = F - ((h₁ + (K - 1) * δ : ℕ) : ℤ) + (g 2 : ℤ)) (hsum : β₁ + ε₁ = K)
    (hm4'_bd : c₁ + 1 ≤ minMult3 (gDn g) 2)
    (hg04 : g 0 < g 4) (hg24 : g 2 < g 4)
    {r'₄ : Fin 3 → ℕ} (hr4_rel : IsHerzogRel3 (gDn g) 2 r'₄) (hr4_1 : 1 ≤ r'₄ 1) :
    c₁ + d₁ + ε₁ + 1 ≤ minMult3 (gDn g) 2 := by
  have hs0 : g 1 = g 0 + δ := hS.step 0
  have hs1 : g 3 = g 2 + δ := hS.step 1
  have hs2 : g 5 = g 4 + δ := hS.step 2
  have hr4_e : minMult3 (gDn g) 2 * g 4 = r'₄ 0 * g 0 + r'₄ 1 * g 2 := by
    have h := hr4_rel.2
    change minMult3 (gDn g) 2 * g 4 = r'₄ 0 * g 0 + r'₄ 1 * g 2 + r'₄ 2 * g 4 at h
    rw [hr4_rel.1, zero_mul, add_zero] at h; exact h
  have hr4_sum_gt : minMult3 (gDn g) 2 < r'₄ 0 + r'₄ 1 := by
    have h1 : r'₄ 0 * g 0 ≤ r'₄ 0 * g 4 := Nat.mul_le_mul_left _ (by omega)
    have h2 : r'₄ 1 * g 2 < r'₄ 1 * g 4 := Nat.mul_lt_mul_of_pos_left hg24 hr4_1
    have h3 : minMult3 (gDn g) 2 * g 4 < (r'₄ 0 + r'₄ 1) * g 4 := by rw [add_mul]; omega
    exact Nat.lt_of_mul_lt_mul_right h3
  have hk0'_ge : d₁ + 1 ≤ minMult3 (gDn g) 2 - c₁ := by
    by_contra hlt
    set k0 := minMult3 (gDn g) 2 - c₁
    have hk0_pos : 1 ≤ k0 := by omega
    set j2 := min k0 (r'₄ 1)
    have hj2_pos : 1 ≤ j2 := by omega
    set j0 := k0 - j2
    apply h1_no3
    refine ⟨(r'₄ 0 - j0) * g 0 + j0 * g 1 + (r'₄ 1 - j2) * g 2 + (j2 - 1) * g 3 + (d₁ - k0) * g 5,
      by simpa only [zero_mul, add_zero, zero_add] using
        linComb_mem hS (r'₄ 0 - j0) j0 (r'₄ 1 - j2) (j2 - 1) 0 (d₁ - k0), ?_⟩
    have e12 : (c₁ : ℤ) * g 4 + d₁ * g 5 = h₁ := by exact_mod_cast hrep1_2.2.2
    have hr4z : (minMult3 (gDn g) 2 : ℤ) * g 4 = r'₄ 0 * g 0 + r'₄ 1 * g 2 := by exact_mod_cast hr4_e
    have _c0 : ((r'₄ 0 - j0 : ℕ) : ℤ) = (r'₄ 0 : ℤ) - j0 := by omega
    have _c1 : ((j2 - 1 : ℕ) : ℤ) = (j2 : ℤ) - 1 := by omega
    have _c2 : ((r'₄ 1 - j2 : ℕ) : ℤ) = (r'₄ 1 : ℤ) - j2 := by omega
    have _c3 : ((d₁ - k0 : ℕ) : ℤ) = (d₁ : ℤ) - ((minMult3 (gDn g) 2 : ℤ) - c₁) := by omega
    have _cj : (j0 : ℤ) = ((minMult3 (gDn g) 2 : ℤ) - c₁) - j2 := by omega
    push_cast at e12 hr4z ⊢; simp only [_c0, _c1, _c2, _c3, _cj,
      show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
      show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1,
      show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at e12 hr4z ⊢
    ring_nf at e12 hr4z ⊢; linarith only [e12, hr4z]
  by_contra hlt
  set k' := minMult3 (gDn g) 2 - (cK + ε₁)
  have hk'_ge : 1 ≤ k' := by omega
  have hk'_le_dK : k' ≤ dK := by omega
  have hk'_le_r : k' ≤ r'₄ 0 + (r'₄ 1 - 1) := by omega
  set k0 := min k' (r'₄ 0)
  set k2 := k' - k0
  apply hS.symmetric.greatest_gap.1
  refine ⟨(β₁ + (r'₄ 0 - k0)) * g 0 + k0 * g 1 + (r'₄ 1 - 1 - k2) * g 2 + k2 * g 3 + (dK - k') * g 5,
    by simpa only [zero_mul, add_zero, zero_add] using
      linComb_mem hS (β₁ + (r'₄ 0 - k0)) k0 (r'₄ 1 - 1 - k2) k2 0 (dK - k'), ?_⟩
  have eK2 : (cK : ℤ) * g 4 + dK * g 5 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_2.2.2
  have hr4z : (minMult3 (gDn g) 2 : ℤ) * g 4 = r'₄ 0 * g 0 + r'₄ 1 * g 2 := by exact_mod_cast hr4_e
  have _c0 : ((r'₄ 0 - k0 : ℕ) : ℤ) = (r'₄ 0 : ℤ) - k0 := by omega
  have _c1 : ((r'₄ 1 - 1 - k2 : ℕ) : ℤ) = (r'₄ 1 : ℤ) - 1 - k2 := by omega
  have _c2 : ((dK - k' : ℕ) : ℤ) = (dK : ℤ) - ((minMult3 (gDn g) 2 : ℤ) - (cK + ε₁)) := by omega
  have _ck2 : (k2 : ℤ) = ((minMult3 (gDn g) 2 : ℤ) - (cK + ε₁)) - k0 := by omega
  push_cast at eK2 hWK ⊢; simp only [_c0, _c1, _c2, _ck2,
    show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
    show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1,
    show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at eK2 hr4z hWK ⊢
  ring_nf at eK2 hr4z hWK ⊢; linarith only [eK2, hr4z, hWK]

/-- Subcase 2a kill (UP): `κ g₃ = (β₁ + 1) g₁ + (ε₁ + 1) g₅` is impossible under Step 2.0. -/
private theorem aa_g4_kill_kappa_up {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ K : ℕ}
    (hS : SixConstantStep H g F δ) (hK4 : 4 ≤ K)
    {c₁ d₁ cK β₁ ε₁ s κ : ℕ}
    (hcK : 1 ≤ cK) (hd1 : 1 ≤ d₁) (hs_le : s ≤ d₁) (hsc : cK + (K - 1) = c₁) (hsum : β₁ + ε₁ = K)
    (hg04 : g 0 < g 4) (hm5_ge : c₁ + d₁ + ε₁ + 1 ≤ minMult3 (gUp g) 2)
    (hnot_bd : ¬ (cK = 1 ∧ β₁ = 0 ∧ s = d₁))
    {r₁ r₃ : Fin 3 → ℕ} (hr1_2_le : r₁ 2 ≤ ε₁ + s)
    (hr3_rel : IsHerzogRel3 (gUp g) 1 r₃)
    (hr3_split : (1 ≤ r₃ 0 ∧ r₁ 2 + r₃ 2 = minMult3 (gUp g) 2) ∨ (r₃ 0 = 0 ∧ r₃ 2 = minMult3 (gUp g) 2))
    (hκ1 : 1 ≤ κ) (hκ_eq : (β₁ + 1) * g 1 + (ε₁ + 1) * g 5 = κ * g 3) : False := by
  have hs0 : g 1 = g 0 + δ := hS.step 0
  have hs2 : g 5 = g 4 + δ := hS.step 2
  have hg15 : g 1 < g 5 := by omega
  have hm3_le : minMult3 (gUp g) 1 ≤ κ := by
    apply minMult3_le (r := ![β₁ + 1, 0, ε₁ + 1]) hκ1 (by simp)
    change κ * g 3 = (β₁ + 1) * g 1 + 0 * g 3 + (ε₁ + 1) * g 5; linarith only [hκ_eq]
  have hr3_e : minMult3 (gUp g) 1 * g 3 = r₃ 0 * g 1 + r₃ 2 * g 5 := by
    have h := hr3_rel.2
    change minMult3 (gUp g) 1 * g 3 = r₃ 0 * g 1 + r₃ 1 * g 3 + r₃ 2 * g 5 at h
    rw [hr3_rel.1, zero_mul, add_zero] at h; exact h
  have hr3_2_ge : c₁ + (d₁ - s) + 1 ≤ r₃ 2 := by
    rcases hr3_split with ⟨_, hsum5⟩ | ⟨_, heq5⟩ <;> omega
  by_cases hge : β₁ + 1 ≤ r₃ 0
  · have h1 : (β₁ + 1) * g 1 ≤ r₃ 0 * g 1 := Nat.mul_le_mul_right _ hge
    have h2 : (ε₁ + 1) * g 5 ≤ r₃ 2 * g 5 := Nat.mul_le_mul_right _ (by omega)
    have h3 : minMult3 (gUp g) 1 * g 3 ≤ κ * g 3 := Nat.mul_le_mul_right _ hm3_le
    have h5eq : r₃ 2 * g 5 = (ε₁ + 1) * g 5 := by linarith only [h1, h2, h3, hr3_e, hκ_eq]
    have hr32_eq : r₃ 2 = ε₁ + 1 := Nat.eq_of_mul_eq_mul_right (hS.gen_pos 5) h5eq
    exact hnot_bd (by omega)
  · have hdiff : (r₃ 2 - (ε₁ + 1)) * g 5 + (κ - minMult3 (gUp g) 1) * g 3 = (β₁ + 1 - r₃ 0) * g 1 := by
      have h1 : r₃ 2 * g 5 = (r₃ 2 - (ε₁ + 1)) * g 5 + (ε₁ + 1) * g 5 := by
        have : r₃ 2 = (r₃ 2 - (ε₁ + 1)) + (ε₁ + 1) := (Nat.sub_add_cancel (by omega)).symm
        conv_lhs => rw [this, add_mul]
      have h2 : κ * g 3 = (κ - minMult3 (gUp g) 1) * g 3 + minMult3 (gUp g) 1 * g 3 := by
        have : κ = (κ - minMult3 (gUp g) 1) + minMult3 (gUp g) 1 := (Nat.sub_add_cancel hm3_le).symm
        conv_lhs => rw [this, add_mul]
      have h3 : (β₁ + 1) * g 1 = (β₁ + 1 - r₃ 0) * g 1 + r₃ 0 * g 1 := by
        have : β₁ + 1 = (β₁ + 1 - r₃ 0) + r₃ 0 := (Nat.sub_add_cancel (by omega)).symm
        conv_lhs => rw [this, add_mul]
      linarith only [hκ_eq, hr3_e, h1, h2, h3]
    have hle_coeff : β₁ + 1 - r₃ 0 ≤ r₃ 2 - (ε₁ + 1) := by
      rcases hr3_split with ⟨hpos, _⟩ | ⟨hz, heq5⟩ <;> omega
    have hlt1 : (β₁ + 1 - r₃ 0) * g 1 < (β₁ + 1 - r₃ 0) * g 5 :=
      Nat.mul_lt_mul_of_pos_left hg15 (by omega)
    have hle2 : (β₁ + 1 - r₃ 0) * g 5 ≤ (r₃ 2 - (ε₁ + 1)) * g 5 := Nat.mul_le_mul_right _ hle_coeff
    omega

/-- Subcase 2a kill (DN mirror): `κ' g₂ = (β₁ + 1) g₀ + (ε₁ + 1) g₄` is impossible under Step 2.0. -/
private theorem aa_g4_kill_kappa_dn {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ K : ℕ}
    (hS : SixConstantStep H g F δ) (hK4 : 4 ≤ K)
    {c₁ d₁ cK dK β₁ ε₁ s' κ' : ℕ}
    (hcK : 1 ≤ cK) (hd1 : 1 ≤ d₁) (hs'_le : s' ≤ cK)
    (hsc : cK + (K - 1) = c₁) (hsd : dK = d₁ + (K - 1)) (hsum : β₁ + ε₁ = K)
    (hg04 : g 0 < g 4) (hm4'_ge : c₁ + d₁ + ε₁ + 1 ≤ minMult3 (gDn g) 2)
    (hnot_bd_dn : ¬ (d₁ = 1 ∧ β₁ = 0 ∧ s' = cK))
    {r'₀ r'₂ : Fin 3 → ℕ} (hr'0_2_le : r'₀ 2 ≤ ε₁ + s')
    (hr'2_rel : IsHerzogRel3 (gDn g) 1 r'₂)
    (hr'2_split : (1 ≤ r'₂ 0 ∧ r'₀ 2 + r'₂ 2 = minMult3 (gDn g) 2) ∨ (r'₂ 0 = 0 ∧ r'₂ 2 = minMult3 (gDn g) 2))
    (hκ'1 : 1 ≤ κ') (hκ'_eq : (β₁ + 1) * g 0 + (ε₁ + 1) * g 4 = κ' * g 2) : False := by
  have hm2'_le : minMult3 (gDn g) 1 ≤ κ' := by
    apply minMult3_le (r := ![β₁ + 1, 0, ε₁ + 1]) hκ'1 (by simp)
    change κ' * g 2 = (β₁ + 1) * g 0 + 0 * g 2 + (ε₁ + 1) * g 4; linarith only [hκ'_eq]
  have hr2'_e : minMult3 (gDn g) 1 * g 2 = r'₂ 0 * g 0 + r'₂ 2 * g 4 := by
    have h := hr'2_rel.2
    change minMult3 (gDn g) 1 * g 2 = r'₂ 0 * g 0 + r'₂ 1 * g 2 + r'₂ 2 * g 4 at h
    rw [hr'2_rel.1, zero_mul, add_zero] at h; exact h
  have hr2'_2_ge : dK + (cK - s') + 1 ≤ r'₂ 2 := by
    rcases hr'2_split with ⟨_, hsum4⟩ | ⟨_, heq4⟩ <;> omega
  by_cases hge : β₁ + 1 ≤ r'₂ 0
  · have h1 : (β₁ + 1) * g 0 ≤ r'₂ 0 * g 0 := Nat.mul_le_mul_right _ hge
    have h2 : (ε₁ + 1) * g 4 ≤ r'₂ 2 * g 4 := Nat.mul_le_mul_right _ (by omega)
    have h3 : minMult3 (gDn g) 1 * g 2 ≤ κ' * g 2 := Nat.mul_le_mul_right _ hm2'_le
    have h4eq : r'₂ 2 * g 4 = (ε₁ + 1) * g 4 := by linarith only [h1, h2, h3, hr2'_e, hκ'_eq]
    have hr22_eq : r'₂ 2 = ε₁ + 1 := Nat.eq_of_mul_eq_mul_right (hS.gen_pos 4) h4eq
    exact hnot_bd_dn (by omega)
  · have hdiff : (r'₂ 2 - (ε₁ + 1)) * g 4 + (κ' - minMult3 (gDn g) 1) * g 2 = (β₁ + 1 - r'₂ 0) * g 0 := by
      have h1 : r'₂ 2 * g 4 = (r'₂ 2 - (ε₁ + 1)) * g 4 + (ε₁ + 1) * g 4 := by
        have : r'₂ 2 = (r'₂ 2 - (ε₁ + 1)) + (ε₁ + 1) := (Nat.sub_add_cancel (by omega)).symm
        conv_lhs => rw [this, add_mul]
      have h2 : κ' * g 2 = (κ' - minMult3 (gDn g) 1) * g 2 + minMult3 (gDn g) 1 * g 2 := by
        have : κ' = (κ' - minMult3 (gDn g) 1) + minMult3 (gDn g) 1 := (Nat.sub_add_cancel hm2'_le).symm
        conv_lhs => rw [this, add_mul]
      have h3 : (β₁ + 1) * g 0 = (β₁ + 1 - r'₂ 0) * g 0 + r'₂ 0 * g 0 := by
        have : β₁ + 1 = (β₁ + 1 - r'₂ 0) + r'₂ 0 := (Nat.sub_add_cancel (by omega)).symm
        conv_lhs => rw [this, add_mul]
      linarith only [hκ'_eq, hr2'_e, h1, h2, h3]
    have hle_coeff : β₁ + 1 - r'₂ 0 ≤ r'₂ 2 - (ε₁ + 1) := by
      rcases hr'2_split with ⟨hpos, _⟩ | ⟨hz, heq4⟩ <;> omega
    have hlt1 : (β₁ + 1 - r'₂ 0) * g 0 < (β₁ + 1 - r'₂ 0) * g 4 :=
      Nat.mul_lt_mul_of_pos_left hg04 (by omega)
    have hle2 : (β₁ + 1 - r'₂ 0) * g 4 ≤ (r'₂ 2 - (ε₁ + 1)) * g 4 := Nat.mul_le_mul_right _ hle_coeff
    omega

set_option maxHeartbeats 800000 in
/-- Subcase 2b of Lemma 7.5 (`g₄ = max` and both sides have a zero coordinate). -/
private theorem aa_g4_subcase2b {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K) (hK4 : 4 ≤ K)
    {a₁ b₁ c₁ d₁ aK bK cK dK β₁ ε₁ : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK)
    (hW1 : ((β₁ * g 1 + ε₁ * g 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ))
    (hWK : ((β₁ * g 0 + ε₁ * g 4 : ℕ) : ℤ) = F - ((h₁ + (K - 1) * δ : ℕ) : ℤ) + (g 2 : ℤ))
    (hsum : β₁ + ε₁ = K)
    (hg04 : g 0 < g 4) (hg24 : g 2 < g 4)
    (hP2 : ![β₁ + D.p, D.q, ε₁ + D.s] ∈ Z_UP g (F - δ))
    (hnot_bd : ¬ (cK = 1 ∧ β₁ = 0 ∧ D.s = d₁))
    (hnot_bd_dn : ¬ (d₁ = 1 ∧ β₁ = 0 ∧ D.s' = cK))
    {r₁ r'₀ : Fin 3 → ℕ}
    (hr1_rel : IsHerzogRel3 (gUp g) 0 r₁) (hr1_1 : 1 ≤ r₁ 1) (hr1_2 : 1 ≤ r₁ 2)
    (hr1_1_le : r₁ 1 ≤ D.q) (hr1_2_le : r₁ 2 ≤ ε₁ + D.s)
    (hr'0_rel : IsHerzogRel3 (gDn g) 0 r'₀) (hr'0_1 : 1 ≤ r'₀ 1) (hr'0_2 : 1 ≤ r'₀ 2)
    (hr'0_1_le : r'₀ 1 ≤ D.q') (hr'0_2_le : r'₀ 2 ≤ ε₁ + D.s')
    (hm5_ge : c₁ + d₁ + ε₁ + 1 ≤ minMult3 (gUp g) 2)
    (hm4'_ge : c₁ + d₁ + ε₁ + 1 ≤ minMult3 (gDn g) 2) : False := by
  have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by omega)
  have hcont := D.hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  obtain ⟨ha1, hb1⟩ := (B0145_rep_pos' hS hh1).1 a₁ b₁ hrep1_0
  obtain ⟨hc1, hd1⟩ := (B0145_rep_pos' hS hh1).2 c₁ d₁ hrep1_2
  obtain ⟨haK, hbK⟩ := (B0145_rep_pos' hS hhK).1 aK bK hrepK_0
  obtain ⟨hcK, hdK⟩ := (B0145_rep_pos' hS hhK).2 cK dK hrepK_2
  obtain ⟨hsa, hsb, hsc, hsd⟩ := walk_shift_ends hS hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨_, _, hp_le, hs_le, hp'_le, hs'_le⟩ := aa_basic_bounds hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨x₁, γ₁, η₁, hx1, hrepX1⟩ := (B0145_reps' hS hh1).2.2
  obtain ⟨xK, γK, ηK, hxK, hrepXK⟩ := (B0145_reps' hS hhK).2.2
  obtain ⟨hγ_sh, hη_sh⟩ := aa_x_linear_shift hS hcont hx1 hrepX1 hxK hrepXK
  obtain ⟨hηK, hγ1⟩ := (lemma_7_3_aa_uxkill_eta0_proved hS D hK4 hW1 hsum hx1 hrepX1 hxK hrepXK).2
  have ⟨hm1_bd, hm0'_bd, hDUP_d, hDDN_c⟩ :
      bK + 1 ≤ minMult3 (gUp g) 0 ∧ a₁ + 1 ≤ minMult3 (gDn g) 0 ∧
      ![0, 0, dK - 1] ∈ D_UP g F δ ∧ ![0, 0, c₁ - 1] ∈ D_DN g F δ := by
    have h61 := lemma_6_1_6axis_proved hS D.hK hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK
    exact ⟨h61.2.1.1, h61.2.1.2.2.1, h61.2.2.1.1.2.1, h61.2.2.1.1.2.2.2⟩
  have hs0 : g 1 = g 0 + δ := hS.step 0
  have hs1 : g 3 = g 2 + δ := hS.step 1
  have hs2 : g 5 = g 4 + δ := hS.step 2
  set A := γK + 2
  set B := ηK - 1
  set A' := γ₁ - 1
  set B' := η₁ + 2
  -- `A' g 2 + B' g 3 = (β₁ + 1) g 1 + (ε₁ + 1) g 5` and `A g 2 + B g 3 = (β₁ + 1) g 0 + (ε₁ + 1) g 4`
  have hAB'_eq : A' * g 2 + B' * g 3 = (β₁ + 1) * g 1 + (ε₁ + 1) * g 5 := by
    have hxe : γ₁ * g 2 + η₁ * g 3 = x₁ := hrepX1.2.2
    have hγs : γ₁ * g 2 = A' * g 2 + g 2 := by
      have : γ₁ = A' + 1 := (Nat.sub_add_cancel hγ1).symm
      conv_lhs => rw [this, add_mul, one_mul]
    have hz : ((A' * g 2 + B' * g 3 : ℕ) : ℤ) = (((β₁ + 1) * g 1 + (ε₁ + 1) * g 5 : ℕ) : ℤ) := by
      have hxez : (γ₁ : ℤ) * g 2 + η₁ * g 3 = x₁ := by exact_mod_cast hxe
      have hγz : (γ₁ : ℤ) * g 2 = A' * g 2 + g 2 := by exact_mod_cast hγs
      have hBz : (B' : ℤ) = (η₁ : ℤ) + 2 := by push_cast [B']; ring
      have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
      have hs1z : (g 3 : ℤ) = g 2 + δ := by exact_mod_cast hs1
      unfold W05 at hx1; push_cast at hW1 ⊢; rw [hBz]; linarith only [hxez, hγz, hx1, hW1, hs0z, hs1z]
    exact_mod_cast hz
  have hAB_eq : A * g 2 + B * g 3 = (β₁ + 1) * g 0 + (ε₁ + 1) * g 4 := by
    have hxe : γK * g 2 + ηK * g 3 = xK := hrepXK.2.2
    have hηs : ηK * g 3 = B * g 3 + g 3 := by
      have : ηK = B + 1 := (Nat.sub_add_cancel hηK).symm
      conv_lhs => rw [this, add_mul, one_mul]
    have hz : ((A * g 2 + B * g 3 : ℕ) : ℤ) = (((β₁ + 1) * g 0 + (ε₁ + 1) * g 4 : ℕ) : ℤ) := by
      have hxez : (γK : ℤ) * g 2 + ηK * g 3 = xK := by exact_mod_cast hxe
      have hηz : (ηK : ℤ) * g 3 = B * g 3 + g 3 := by exact_mod_cast hηs
      have hAz : (A : ℤ) = (γK : ℤ) + 2 := by push_cast [A]; ring
      have hs1z : (g 3 : ℤ) = g 2 + δ := by exact_mod_cast hs1
      have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
      unfold W05 at hxK; push_cast at hWK hxK ⊢; rw [hAz]; linarith only [hxez, hηz, hxK, hWK, hs1z, hs2z]
    exact_mod_cast hz
  have hr1_e : minMult3 (gUp g) 0 * g 1 = r₁ 1 * g 3 + r₁ 2 * g 5 := by
    have h := hr1_rel.2
    change minMult3 (gUp g) 0 * g 1 = r₁ 0 * g 1 + r₁ 1 * g 3 + r₁ 2 * g 5 at h
    rw [hr1_rel.1, zero_mul, zero_add] at h; exact h
  have hr'0_e : minMult3 (gDn g) 0 * g 0 = r'₀ 1 * g 2 + r'₀ 2 * g 4 := by
    have h := hr'0_rel.2
    change minMult3 (gDn g) 0 * g 0 = r'₀ 0 * g 0 + r'₀ 1 * g 2 + r'₀ 2 * g 4 at h
    rw [hr'0_rel.1, zero_mul, zero_add] at h; exact h
  -- Prove `B' ≤ r₁ 1` (hence `η₁ + 2 ≤ D.q`)
  have hB'_le_r11 : B' ≤ r₁ 1 := by
    by_contra hgt; push Not at hgt
    have hr12_lt_m1 : r₁ 2 < minMult3 (gUp g) 0 := by
      have h1 : r₁ 2 * g 1 < r₁ 2 * g 5 := Nat.mul_lt_mul_of_pos_left (by omega) hr1_2
      have h2 : r₁ 2 * g 1 < minMult3 (gUp g) 0 * g 1 := by omega
      exact Nat.lt_of_mul_lt_mul_right h2
    have e12 : (c₁ : ℤ) * g 4 + d₁ * g 5 = h₁ := by exact_mod_cast hrep1_2.2.2
    have hr1z : (minMult3 (gUp g) 0 : ℤ) * g 1 = r₁ 1 * g 3 + r₁ 2 * g 5 := by exact_mod_cast hr1_e
    have hAB'z : (A' : ℤ) * g 2 + B' * g 3 = ((β₁ + 1 : ℕ) : ℤ) * g 1 + ((ε₁ + 1 : ℕ) : ℤ) * g 5 := by
      exact_mod_cast hAB'_eq
    apply hS.symmetric.greatest_gap.1
    by_cases hk : r₁ 2 + 1 ≤ d₁
    · refine ⟨(minMult3 (gUp g) 0 - 1) * g 1 + A' * g 2 + (B' - r₁ 1 - 1) * g 3 + c₁ * g 4 + (d₁ - (r₁ 2 + 1)) * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using
          linComb_mem hS 0 (minMult3 (gUp g) 0 - 1) A' (B' - r₁ 1 - 1) c₁ (d₁ - (r₁ 2 + 1)), ?_⟩
      have _cm : ((minMult3 (gUp g) 0 - 1 : ℕ) : ℤ) = (minMult3 (gUp g) 0 : ℤ) - 1 := by omega
      have _c3 : ((B' - r₁ 1 - 1 : ℕ) : ℤ) = (B' : ℤ) - r₁ 1 - 1 := by omega
      have _c5 : ((d₁ - (r₁ 2 + 1) : ℕ) : ℤ) = (d₁ : ℤ) - (r₁ 2 + 1) := by omega
      push_cast at hW1 hAB'z ⊢; rw [_cm, _c3, _c5]; linarith only [e12, hr1z, hAB'z, hW1]
    · set k := r₁ 2 + 1 - d₁
      have hk_le_m1 : k ≤ minMult3 (gUp g) 0 - 1 := by omega
      have hk_le_c1 : k ≤ c₁ := by
        by_contra hgt2
        exact hnot_bd (by omega)
      refine ⟨k * g 0 + (minMult3 (gUp g) 0 - 1 - k) * g 1 + A' * g 2 + (B' - r₁ 1 - 1) * g 3 + (c₁ - k) * g 4,
        by simpa only [zero_mul, add_zero, zero_add] using
          linComb_mem hS k (minMult3 (gUp g) 0 - 1 - k) A' (B' - r₁ 1 - 1) (c₁ - k) 0, ?_⟩
      have _ck : (k : ℤ) = (r₁ 2 : ℤ) + 1 - d₁ := by omega
      have _cm : ((minMult3 (gUp g) 0 - 1 - k : ℕ) : ℤ) = (minMult3 (gUp g) 0 : ℤ) - 1 - k := by omega
      have _c3 : ((B' - r₁ 1 - 1 : ℕ) : ℤ) = (B' : ℤ) - r₁ 1 - 1 := by omega
      have _c4 : ((c₁ - k : ℕ) : ℤ) = (c₁ : ℤ) - k := by omega
      push_cast at hW1 hAB'z ⊢
      simp only [_cm, _c3, _c4, _ck, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
        show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at e12 hr1z hAB'z hW1 ⊢
      ring_nf at e12 hr1z hAB'z hW1 ⊢; linarith only [e12, hr1z, hAB'z, hW1]
  -- Prove `A ≤ r'₀ 1` (hence `γ₁ + K + 1 ≤ D.q'`)
  have hA_le_r01 : A ≤ r'₀ 1 := by
    by_contra hgt; push Not at hgt
    have hr02_lt_m0 : r'₀ 2 < minMult3 (gDn g) 0 := by
      have h1 : r'₀ 2 * g 0 < r'₀ 2 * g 4 := Nat.mul_lt_mul_of_pos_left hg04 hr'0_2
      have h2 : r'₀ 2 * g 0 < minMult3 (gDn g) 0 * g 0 := by omega
      exact Nat.lt_of_mul_lt_mul_right h2
    have eK2 : (cK : ℤ) * g 4 + dK * g 5 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_2.2.2
    have hr0z : (minMult3 (gDn g) 0 : ℤ) * g 0 = r'₀ 1 * g 2 + r'₀ 2 * g 4 := by exact_mod_cast hr'0_e
    have hABz : (A : ℤ) * g 2 + B * g 3 = ((β₁ + 1 : ℕ) : ℤ) * g 0 + ((ε₁ + 1 : ℕ) : ℤ) * g 4 := by
      exact_mod_cast hAB_eq
    apply hS.symmetric.greatest_gap.1
    by_cases hk : r'₀ 2 + 1 ≤ cK
    · refine ⟨(minMult3 (gDn g) 0 - 1) * g 0 + (A - r'₀ 1 - 1) * g 2 + B * g 3 + (cK - (r'₀ 2 + 1)) * g 4 + dK * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using
          linComb_mem hS (minMult3 (gDn g) 0 - 1) 0 (A - r'₀ 1 - 1) B (cK - (r'₀ 2 + 1)) dK, ?_⟩
      have _cm : ((minMult3 (gDn g) 0 - 1 : ℕ) : ℤ) = (minMult3 (gDn g) 0 : ℤ) - 1 := by omega
      have _c2 : ((A - r'₀ 1 - 1 : ℕ) : ℤ) = (A : ℤ) - r'₀ 1 - 1 := by omega
      have _c4 : ((cK - (r'₀ 2 + 1) : ℕ) : ℤ) = (cK : ℤ) - (r'₀ 2 + 1) := by omega
      push_cast at eK2 hWK hABz ⊢; rw [_cm, _c2, _c4]; linarith only [eK2, hr0z, hABz, hWK]
    · set k := r'₀ 2 + 1 - cK
      have hk_le_m0 : k ≤ minMult3 (gDn g) 0 - 1 := by omega
      have hk_le_dK : k ≤ dK := by
        by_contra hgt2
        exact hnot_bd_dn (by omega)
      refine ⟨(minMult3 (gDn g) 0 - 1 - k) * g 0 + k * g 1 + (A - r'₀ 1 - 1) * g 2 + B * g 3 + (dK - k) * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using
          linComb_mem hS (minMult3 (gDn g) 0 - 1 - k) k (A - r'₀ 1 - 1) B 0 (dK - k), ?_⟩
      have _ck : (k : ℤ) = (r'₀ 2 : ℤ) + 1 - cK := by omega
      have _cm : ((minMult3 (gDn g) 0 - 1 - k : ℕ) : ℤ) = (minMult3 (gDn g) 0 : ℤ) - 1 - k := by omega
      have _c2 : ((A - r'₀ 1 - 1 : ℕ) : ℤ) = (A : ℤ) - r'₀ 1 - 1 := by omega
      have _c5 : ((dK - k : ℕ) : ℤ) = (dK : ℤ) - k := by omega
      push_cast at eK2 hWK hABz ⊢
      simp only [_cm, _c2, _c5, _ck, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
        show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at eK2 hr0z hABz hWK ⊢
      ring_nf at eK2 hr0z hABz hWK ⊢; linarith only [eK2, hr0z, hABz, hWK]
  -- Now prove `![0, 0, m₅] ∈ I_UP` → `d₁ + β₁ ≤ D.s + 2`
  have hpqs' : (D.p' : ℤ) * g 0 + D.q' * g 2 + D.s' * g 4 = ((h₁ + K * δ : ℕ) : ℤ) - g 2 := by
    have h := D.hpqs'; unfold Z_DN dot3 gDn at h
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
  have ht'_eq : (cK - D.s') * g 4 + dK * g 5 + δ = D.p' * g 0 + (D.q' + 1) * g 2 := by
    have eK2 : cK * g 4 + dK * g 5 = h₁ + (K - 1) * δ := hrepK_2.2.2
    have hsub : (cK - D.s') * g 4 + D.s' * g 4 = cK * g 4 := by
      rw [← add_mul, Nat.sub_add_cancel hs'_le]
    have hq's : (D.q' + 1) * g 2 = D.q' * g 2 + g 2 := by rw [add_mul, one_mul]
    have hKs : (K - 1) * δ + δ = K * δ := by conv_rhs => rw [← hK1, add_mul, one_mul]
    omega
  have hI_m5 : ![0, 0, minMult3 (gUp g) 2] ∈ I_UP H g δ := by
    set t := cK - D.s'
    have ht_le : t ≤ D.p' + (D.q' + 1) := by
      have h1 : D.p' * g 0 ≤ D.p' * g 4 := Nat.mul_le_mul_left _ (by omega)
      have h2 : (D.q' + 1) * g 2 < (D.q' + 1) * g 4 := Nat.mul_lt_mul_of_pos_left hg24 (by omega)
      have h3 : t * g 4 < (D.p' + (D.q' + 1)) * g 4 := by rw [add_mul]; have := hS.hδ; omega
      have : t < D.p' + (D.q' + 1) := Nat.lt_of_mul_lt_mul_right h3
      omega
    set ta := min t D.p'
    set tb := t - ta
    change IntMem H (((0 * g 1 + 0 * g 3 + minMult3 (gUp g) 2 * g 5 : ℕ) : ℤ) + δ)
    refine ⟨(D.p' - ta) * g 0 + ta * g 1 + (D.q' + 1 - tb) * g 2 + tb * g 3 +
        (minMult3 (gUp g) 2 - (dK + t)) * g 5,
      by simpa only [zero_mul, add_zero, zero_add] using
        linComb_mem hS (D.p' - ta) ta (D.q' + 1 - tb) tb 0 (minMult3 (gUp g) 2 - (dK + t)), ?_⟩
    have ht_eq_z : (t : ℤ) * g 4 + dK * g 5 + δ = D.p' * g 0 + ((D.q' + 1 : ℕ) : ℤ) * g 2 := by
      exact_mod_cast ht'_eq
    have _c0 : ((D.p' - ta : ℕ) : ℤ) = (D.p' : ℤ) - ta := by omega
    have _c2 : ((D.q' + 1 - tb : ℕ) : ℤ) = (D.q' : ℤ) + 1 - tb := by omega
    have _c5 : ((minMult3 (gUp g) 2 - (dK + t) : ℕ) : ℤ) = (minMult3 (gUp g) 2 : ℤ) - (dK + t) := by omega
    have _ctb : (tb : ℤ) = (t : ℤ) - ta := by omega
    push_cast at ht_eq_z ⊢; simp only [_c0, _c2, _c5, _ctb,
      show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
      show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1,
      show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at ht_eq_z ⊢
    ring_nf at ht_eq_z ⊢; linarith only [ht_eq_z]
  have hd1_β_le : d₁ + β₁ ≤ D.s + 2 := by
    obtain ⟨Pw, hPwZ, hPwdom⟩ := hDUP_d
    have hPw2_ge : dK - 1 ≤ Pw 2 := by simpa using hPwdom 2
    have hPw2_le : Pw 2 ≤ ε₁ + D.s := by
      by_contra hgt; push Not at hgt
      -- Apply `lemma_7_1` to `aa_swap02 hS D` to get `minMult3 (gUp g) 2 ≤ Pw 2`, contradicting `hI_m5`!
      have hm5_le_Pw2 : minMult3 (gUp g) 2 ≤ Pw 2 := by
        let g' := gSwap02 g
        have hS' : SixConstantStep H g' F δ := sixConstantStep_swap02 hS
        let D' := aa_swap02 hS D
        obtain ⟨β'₀, ε'₀, _, _, _, huniq1', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hexceed_w⟩ :=
          lemma_7_1_aa_setup_proved hS' D' (swap02_rep0 hrep1_2) (swap02_rep2 hrep1_0)
            (swap02_rep0 hrepK_2) (swap02_rep2 hrepK_0)
        have hW1' : ((ε₁ * g' 1 + β₁ * g' 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g' 3 : ℤ) := by
          dsimp only [g']; rw [gSwap02_1, gSwap02_5, gSwap02_3]; push_cast at hW1 ⊢; linarith only [hW1]
        have hβε' : ε₁ = β'₀ ∧ β₁ = ε'₀ := by
          have h := huniq1' ![0, ε₁, 0, 0, 0, β₁] (by unfold weightedDegree; rw [Fin.sum_univ_six]; simpa using hW1')
          exact ⟨by have t := h.2.1; simp at t; exact t, by have t := h.2.2.2.2.2; simp at t; exact t⟩
        have hPw' : ![Pw 2, Pw 1, Pw 0] ∈ Z_UP g' (F - δ) := swap02_ZUP hPwZ
        have hDp' : D'.p = D.s := rfl
        obtain ⟨_, _, xw, r₅', hxw1, _, _, _, hPw_eq⟩ := hexceed_w _ hPw' (by simp [hDp']; omega)
        have h0 := hPw_eq 0
        simp only [herzogVec3, ↓reduceIte, Matrix.cons_val_zero] at h0
        have hm5_eq : minMult3 (gUp g') 0 = minMult3 (gUp g) 2 := swap02_minMult_up0 g
        rw [hm5_eq, mul_neg] at h0
        have h1 : (minMult3 (gUp g) 2 : ℤ) ≤ (xw : ℤ) * minMult3 (gUp g) 2 := by
          have hm5_pos : 1 ≤ minMult3 (gUp g) 2 := (minMult3_spec (gUp g) (gUp_pos hS) 2).1
          nlinarith only [hxw1, hm5_pos]
        have h2 : (minMult3 (gUp g) 2 : ℤ) ≤ Pw 2 := by linarith only [h0, h1, show (0 : ℤ) ≤ ((β'₀ + D'.p : ℕ) : ℤ) by positivity]
        exact_mod_cast h2
      have hdom : ![0, 0, minMult3 (gUp g) 2] ∈ D_UP g F δ := ⟨Pw, hPwZ, fun t => by fin_cases t <;> simp <;> omega⟩
      exact ((proposition_2_4_z3dual_proved hS).1.1 ![0, 0, minMult3 (gUp g) 2]).mp hI_m5 hdom
    omega
  -- Now prove `![0, 0, m'₄] ∈ I_DN` → `cK + β₁ ≤ D.s' + 2`
  have hpqs : (D.p : ℤ) * g 1 + D.q * g 3 + D.s * g 5 = (h₁ : ℤ) - δ - g 3 := by
    have h := D.hpqs; unfold Z_UP dot3 gUp at h
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
  have hI_m4' : ![0, 0, minMult3 (gDn g) 2] ∈ I_DN H g δ := by
    set tu := d₁ - D.s
    have htu_eq : c₁ * g 4 + tu * g 5 = D.p * g 1 + (D.q + 1) * g 3 + δ := by
      have e12 : c₁ * g 4 + d₁ * g 5 = h₁ := hrep1_2.2.2
      have hsub : tu * g 5 + D.s * g 5 = d₁ * g 5 := by rw [← add_mul, Nat.sub_add_cancel hs_le]
      have hqs : (D.q + 1) * g 3 = D.q * g 3 + g 3 := by rw [add_mul, one_mul]
      omega
    have htu_le : tu ≤ D.p + (D.q + 1) := by
      by_contra hgt
      have h1 : (D.p + (D.q + 1) + 1) * δ ≤ tu * δ := Nat.mul_le_mul_right _ (by omega)
      have h2 : D.p * g 0 ≤ D.p * g 4 := Nat.mul_le_mul_left _ (by omega)
      have h3 : (D.q + 1) * g 2 < (D.q + 1) * g 4 := Nat.mul_lt_mul_of_pos_left hg24 (by omega)
      have h4 : (D.p + (D.q + 1)) * g 4 < (c₁ + tu) * g 4 := Nat.mul_lt_mul_of_pos_right (by omega) (hS.gen_pos 4)
      have hL : c₁ * g 4 + tu * g 5 = (c₁ + tu) * g 4 + tu * δ := by rw [hs2, mul_add, add_mul]; omega
      have hR : D.p * g 1 + (D.q + 1) * g 3 + δ = D.p * g 0 + (D.q + 1) * g 2 + (D.p + (D.q + 1) + 1) * δ := by
        rw [hs0, hs1, mul_add, mul_add, add_mul, add_mul, one_mul]; omega
      rw [add_mul] at h4; omega
    set ta := min tu D.p
    set tb := tu - ta
    change IntMem H (((0 * g 0 + 0 * g 2 + minMult3 (gDn g) 2 * g 4 : ℕ) : ℤ) - δ)
    refine ⟨ta * g 0 + (D.p - ta) * g 1 + tb * g 2 + (D.q + 1 - tb) * g 3 +
        (minMult3 (gDn g) 2 - (c₁ + tu)) * g 4,
      by simpa only [zero_mul, add_zero, zero_add] using
        linComb_mem hS ta (D.p - ta) tb (D.q + 1 - tb) (minMult3 (gDn g) 2 - (c₁ + tu)) 0, ?_⟩
    have htu_z : (c₁ : ℤ) * g 4 + tu * g 5 = D.p * g 1 + ((D.q + 1 : ℕ) : ℤ) * g 3 + δ := by
      exact_mod_cast htu_eq
    have _c1 : ((D.p - ta : ℕ) : ℤ) = (D.p : ℤ) - ta := by omega
    have _c3 : ((D.q + 1 - tb : ℕ) : ℤ) = (D.q : ℤ) + 1 - tb := by omega
    have _c4 : ((minMult3 (gDn g) 2 - (c₁ + tu) : ℕ) : ℤ) = (minMult3 (gDn g) 2 : ℤ) - (c₁ + tu) := by omega
    have _ctb : (tb : ℤ) = (tu : ℤ) - ta := by omega
    push_cast at htu_z ⊢; simp only [_c1, _c3, _c4, _ctb,
      show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
      show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1,
      show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at htu_z ⊢
    ring_nf at htu_z ⊢; linarith only [htu_z]
  have hcK_β_le : cK + β₁ ≤ D.s' + 2 := by
    obtain ⟨Qw, hQwZ, hQwdom⟩ := hDDN_c
    have hQw2_ge : c₁ - 1 ≤ Qw 2 := by simpa using hQwdom 2
    have hQw2_le : Qw 2 ≤ ε₁ + D.s' := by
      by_contra hgt; push Not at hgt
      have hm4'_le_Qw2 : minMult3 (gDn g) 2 ≤ Qw 2 := by
        let g' := gSwap02 g
        have hS' : SixConstantStep H g' F δ := sixConstantStep_swap02 hS
        let D' := aa_swap02 hS D
        have hW1' : ((ε₁ * g' 1 + β₁ * g' 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g' 3 : ℤ) := by
          dsimp only [g']; rw [gSwap02_1, gSwap02_5, gSwap02_3]; push_cast at hW1 ⊢; linarith only [hW1]
        have hQw' : ![Qw 2, Qw 1, Qw 0] ∈ Z_DN g' (F + δ) := swap02_ZDN hQwZ
        have hDp'' : D'.p' = D.s' := rfl
        obtain ⟨_, _, xw, r'₄, hxw1, _, _, _, hQw_eq⟩ :=
          aa_dn_exceeding_corner hS' D' (swap02_rep0 hrep1_2) (swap02_rep2 hrep1_0)
            (swap02_rep0 hrepK_2) (swap02_rep2 hrepK_0) hW1' (by omega) hQw' (by simp [hDp'']; omega)
        have h0 := hQw_eq 0
        simp only [herzogVec3, ↓reduceIte, Matrix.cons_val_zero] at h0
        have hm4_eq : minMult3 (gDn g') 0 = minMult3 (gDn g) 2 := swap02_minMult_dn0 g
        rw [hm4_eq, mul_neg] at h0
        have h1 : (minMult3 (gDn g) 2 : ℤ) ≤ (xw : ℤ) * minMult3 (gDn g) 2 := by
          have hm4_pos : 1 ≤ minMult3 (gDn g) 2 := (minMult3_spec (gDn g) (gDn_pos hS) 2).1
          nlinarith only [hxw1, hm4_pos]
        have h2 : (minMult3 (gDn g) 2 : ℤ) ≤ Qw 2 := by linarith only [h0, h1, show (0 : ℤ) ≤ ((ε₁ + D'.p' : ℕ) : ℤ) by positivity]
        exact_mod_cast h2
      have hdom : ![0, 0, minMult3 (gDn g) 2] ∈ D_DN g F δ := ⟨Qw, hQwZ, fun t => by fin_cases t <;> simp <;> omega⟩
      exact ((proposition_2_4_z3dual_proved hS).1.2 ![0, 0, minMult3 (gDn g) 2]).mp hI_m4' hdom
    omega
  -- Unified explicit `F ∈ H` identity for all `t' := cK - D.s' ∈ {0, 1, 2}`!
  set t' := cK - D.s'
  have ht'_le2 : t' ≤ 2 := by omega
  have hβ_le2 : β₁ ≤ 2 := by omega
  have hε_ge2 : 2 ≤ ε₁ := by omega
  have hq_ge : η₁ + 2 ≤ D.q := by omega
  have hq'_ge : γ₁ + K + 1 ≤ D.q' := by omega
  have h5_ge : d₁ + β₁ + t' ≤ ε₁ + D.s + 2 := by omega
  apply hS.symmetric.greatest_gap.1
  refine ⟨D.p' * g 0 + (2 * β₁ + D.p + 1) * g 1 + (D.q' - γ₁ + 2 - t') * g 2 +
      (D.q - (η₁ + 2) + t') * g 3 + (ε₁ + D.s + 2 - (d₁ + β₁ + t')) * g 5,
    by simpa only [zero_mul, add_zero, zero_add] using
      linComb_mem hS D.p' (2 * β₁ + D.p + 1) (D.q' - γ₁ + 2 - t') (D.q - (η₁ + 2) + t') 0
        (ε₁ + D.s + 2 - (d₁ + β₁ + t')), ?_⟩
  have hP2_dot : ((β₁ + D.p : ℕ) : ℤ) * g 1 + D.q * g 3 + ((ε₁ + D.s : ℕ) : ℤ) * g 5 = F - δ := by
    have h := hP2; unfold Z_UP dot3 gUp at h
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
  have ht'_z : (t' : ℤ) * g 4 + dK * g 5 + δ = D.p' * g 0 + ((D.q' + 1 : ℕ) : ℤ) * g 2 := by
    exact_mod_cast ht'_eq
  have hAB'z : (A' : ℤ) * g 2 + B' * g 3 = ((β₁ + 1 : ℕ) : ℤ) * g 1 + ((ε₁ + 1 : ℕ) : ℤ) * g 5 := by
    exact_mod_cast hAB'_eq
  have _cA' : (A' : ℤ) = (γ₁ : ℤ) - 1 := by omega
  have _cB' : (B' : ℤ) = (η₁ : ℤ) + 2 := by push_cast [B']; ring
  have _cdK : (dK : ℤ) = (d₁ : ℤ) + β₁ + ε₁ - 1 := by omega
  have _c2 : ((D.q' - γ₁ + 2 - t' : ℕ) : ℤ) = (D.q' : ℤ) - γ₁ + 2 - t' := by omega
  have _c3 : ((D.q - (η₁ + 2) : ℕ) : ℤ) = (D.q : ℤ) - (η₁ + 2) := by omega
  have _c5 : ((ε₁ + D.s + 2 - (d₁ + β₁ + t') : ℕ) : ℤ) = (ε₁ : ℤ) + D.s + 2 - (d₁ + β₁ + t') := by omega
  push_cast at hP2_dot ht'_z hAB'z ⊢
  rw [_cA', _cB'] at hAB'z; rw [_cdK] at ht'_z
  simp only [_c2, _c3, _c5, show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1,
    show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at hP2_dot ht'_z hAB'z ⊢
  ring_nf at hP2_dot ht'_z hAB'z ⊢; linarith only [hP2_dot, ht'_z, hAB'z]

/-- Lemma 7.5: Eliminating Simultaneous Exceeding Corners When `g₀ = max` or `g₄ = max`. -/
theorem lemma_7_5_aa_g0_g4_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K) (hK4 : 4 ≤ K)
    (hzero : D.p = 0 ∨ D.s = 0 ∨ D.p' = 0 ∨ D.s' = 0)
    {β₁ ε₁ : ℕ}
    (hW1 : ((β₁ * g 1 + ε₁ * g 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ))
    (hsum : β₁ + ε₁ = K)
    (hup : ∃ Pstar ∈ Z_UP g (F - δ), β₁ + D.p < Pstar 0)
    (hdn : ∃ Qstar ∈ Z_DN g (F + δ), β₁ + D.p' < Qstar 0)
    (hmax : (g 2 ≤ g 0 ∧ g 4 ≤ g 0) ∨ (g 0 ≤ g 4 ∧ g 2 ≤ g 4)) :
    False := by
  have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by omega)
  have hcont := D.hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  obtain ⟨⟨a₁, b₁, hrep1_0, ha1, hb1⟩, ⟨c₁, d₁, hrep1_2, hc1, hd1⟩, ⟨x₁, γ₁, η₁, hx1, hrepX1⟩⟩ :=
    B0145_reps' hS hh1
  obtain ⟨⟨aK, bK, hrepK_0, haK, hbK⟩, ⟨cK, dK, hrepK_2, hcK, hdK⟩, ⟨xK, γK, ηK, hxK, hrepXK⟩⟩ :=
    B0145_reps' hS hhK
  obtain ⟨_, _, _, _, _, _, h1_no3, _⟩ := B0145_spec' hS hh1
  obtain ⟨_, _, _, _, _, hK_no2, _, _⟩ := B0145_spec' hS hhK
  obtain ⟨hsa, hsb, hsc, hsd⟩ := walk_shift_ends hS hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨hq_lt, hq'_lt, hp_le, hs_le, hp'_le, hs'_le⟩ := aa_basic_bounds hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  have ⟨hm5_bd, hm4'_bd⟩ : dK + 1 ≤ minMult3 (gUp g) 2 ∧ c₁ + 1 ≤ minMult3 (gDn g) 2 := by
    have h61 := lemma_6_1_6axis_proved hS D.hK hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK
    exact ⟨h61.2.1.2.1, h61.2.1.2.2.2.1⟩
  obtain ⟨Pu, hPuZ, hPu_gt⟩ := hup
  obtain ⟨Qu, hQuZ, hQu_gt⟩ := hdn
  have ⟨hWK, hP2, hnot_bd, hκ_up, xu, r₁, hxu1, hr1_rel, hr1_1, hr1_2, hPu_eq⟩ :
      ((β₁ * g 0 + ε₁ * g 4 : ℕ) : ℤ) = F - ((h₁ + (K - 1) * δ : ℕ) : ℤ) + (g 2 : ℤ) ∧
      ![β₁ + D.p, D.q, ε₁ + D.s] ∈ Z_UP g (F - δ) ∧
      ¬ (cK = 1 ∧ β₁ = 0 ∧ D.s = d₁) ∧
      (1 ≤ D.p → 1 ≤ D.s → ∃ κ, 1 ≤ κ ∧ (β₁ + 1) * g 1 + (ε₁ + 1) * g 5 = κ * g 3) ∧
      ∃ (xu : ℕ) (r₁ : Fin 3 → ℕ), 1 ≤ xu ∧ IsHerzogRel3 (gUp g) 0 r₁ ∧ 1 ≤ r₁ 1 ∧ 1 ≤ r₁ 2 ∧
        ∀ t : Fin 3, (Pu t : ℤ) = (![β₁ + D.p, D.q, ε₁ + D.s] t : ℤ) - xu * herzogVec3 (gUp g) 0 r₁ t := by
    obtain ⟨β₀, ε₀, _, _, hWK0, huniq10, _, hP2, _, _, _, _, _, _, _, _, _, hnot_bd, _, hκ0, _, hexceed⟩ :=
      lemma_7_1_aa_setup_proved hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
    have hβε : β₁ = β₀ ∧ ε₁ = ε₀ := by
      have h1 := huniq10 ![0, β₁, 0, 0, 0, ε₁] (by unfold weightedDegree; rw [Fin.sum_univ_six]; simpa using hW1)
      exact ⟨by have t := h1.2.1; simp at t; exact t, by have t := h1.2.2.2.2.2; simp at t; exact t⟩
    rcases hβε with ⟨rfl, rfl⟩
    obtain ⟨_, _, xu, r₁, h⟩ := hexceed Pu hPuZ hPu_gt
    exact ⟨hWK0, hP2, hnot_bd, fun hp hs => by obtain ⟨κ, hκ1, _, heq⟩ := hκ0 hp hs; exact ⟨κ, hκ1, heq⟩, xu, r₁, h⟩
  obtain ⟨_, _, x'u, r'₀, hx'u1, hr'0_rel, hr'0_1, hr'0_2, hQu_eq⟩ :=
    aa_dn_exceeding_corner hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2 hW1 hsum hQuZ hQu_gt
  have hPu0_ge : minMult3 (gUp g) 0 ≤ Pu 0 := by
    have h := hPu_eq 0; simp only [herzogVec3, ↓reduceIte, Matrix.cons_val_zero] at h
    rw [mul_neg] at h
    have hm_pos : 1 ≤ minMult3 (gUp g) 0 := (minMult3_spec (gUp g) (gUp_pos hS) 0).1
    have h1 : (minMult3 (gUp g) 0 : ℤ) ≤ (xu : ℤ) * minMult3 (gUp g) 0 := by nlinarith only [hxu1, hm_pos]
    have h2 : (minMult3 (gUp g) 0 : ℤ) ≤ Pu 0 := by linarith only [h, h1, show (0 : ℤ) ≤ ((β₁ + D.p : ℕ) : ℤ) by positivity]
    exact_mod_cast h2
  have hQu0_ge : minMult3 (gDn g) 0 ≤ Qu 0 := by
    have h := hQu_eq 0; simp only [herzogVec3, ↓reduceIte, Matrix.cons_val_zero] at h
    rw [mul_neg] at h
    have hm_pos : 1 ≤ minMult3 (gDn g) 0 := (minMult3_spec (gDn g) (gDn_pos hS) 0).1
    have h1 : (minMult3 (gDn g) 0 : ℤ) ≤ (x'u : ℤ) * minMult3 (gDn g) 0 := by nlinarith only [hx'u1, hm_pos]
    have h2 : (minMult3 (gDn g) 0 : ℤ) ≤ Qu 0 := by linarith only [h, h1, show (0 : ℤ) ≤ ((β₁ + D.p' : ℕ) : ℤ) by positivity]
    exact_mod_cast h2
  have hr1_1_le : r₁ 1 ≤ D.q := by
    have h := hPu_eq 1
    simp only [herzogVec3, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    have : (r₁ 1 : ℤ) ≤ (xu : ℤ) * r₁ 1 := by nlinarith only [hxu1, hr1_1]
    omega
  have hr1_2_le : r₁ 2 ≤ ε₁ + D.s := by
    have h := hPu_eq 2
    simp only [herzogVec3, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    have : (r₁ 2 : ℤ) ≤ (xu : ℤ) * r₁ 2 := by nlinarith only [hxu1, hr1_2]
    omega
  have hr'0_1_le : r'₀ 1 ≤ D.q' := by
    have h := hQu_eq 1
    simp only [herzogVec3, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    have : (r'₀ 1 : ℤ) ≤ (x'u : ℤ) * r'₀ 1 := by nlinarith only [hx'u1, hr'0_1]
    omega
  have hr'0_2_le : r'₀ 2 ≤ ε₁ + D.s' := by
    have h := hQu_eq 2
    simp only [herzogVec3, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    have : (r'₀ 2 : ℤ) ≤ (x'u : ℤ) * r'₀ 2 := by nlinarith only [hx'u1, hr'0_2]
    omega
  have hr1_eq : minMult3 (gUp g) 0 * g 1 = r₁ 1 * g 3 + r₁ 2 * g 5 := by
    have h := hr1_rel.2; change minMult3 (gUp g) 0 * g 1 = r₁ 0 * g 1 + r₁ 1 * g 3 + r₁ 2 * g 5 at h
    rw [hr1_rel.1, zero_mul, zero_add] at h; exact h
  have hr'0_eq : minMult3 (gDn g) 0 * g 0 = r'₀ 1 * g 2 + r'₀ 2 * g 4 := by
    have h := hr'0_rel.2; change minMult3 (gDn g) 0 * g 0 = r'₀ 0 * g 0 + r'₀ 1 * g 2 + r'₀ 2 * g 4 at h
    rw [hr'0_rel.1, zero_mul, zero_add] at h; exact h
  have hs0 : g 1 = g 0 + δ := hS.step 0
  have hs1 : g 3 = g 2 + δ := hS.step 1
  have hs2 : g 5 = g 4 + δ := hS.step 2
  rcases hmax with ⟨hg20_le, hg40_le⟩ | ⟨hg04_le, hg24_le⟩
  · -- Case 1: `g₀ = max(g₀, g₂, g₄)` → `m₁ ≤ Pu 0 < m'₀ ≤ Qu 0 < m₁` cycle!
    have hg20 : g 2 < g 0 := lt_of_le_of_ne hg20_le (fun h => by have := hS.injective h; simp at this)
    have hg40 : g 4 < g 0 := lt_of_le_of_ne hg40_le (fun h => by have := hS.injective h; simp at this)
    have hr1_sum_gt : minMult3 (gUp g) 0 < r₁ 1 + r₁ 2 := by
      have h1 : r₁ 1 * g 3 < r₁ 1 * g 1 := Nat.mul_lt_mul_of_pos_left (by omega) hr1_1
      have h2 : r₁ 2 * g 5 < r₁ 2 * g 1 := Nat.mul_lt_mul_of_pos_left (by omega) hr1_2
      have h3 : minMult3 (gUp g) 0 * g 1 < (r₁ 1 + r₁ 2) * g 1 := by rw [add_mul]; omega
      exact Nat.lt_of_mul_lt_mul_right h3
    have hr'0_sum_gt : minMult3 (gDn g) 0 < r'₀ 1 + r'₀ 2 := by
      have h1 : r'₀ 1 * g 2 < r'₀ 1 * g 0 := Nat.mul_lt_mul_of_pos_left hg20 hr'0_1
      have h2 : r'₀ 2 * g 4 < r'₀ 2 * g 0 := Nat.mul_lt_mul_of_pos_left hg40 hr'0_2
      have h3 : minMult3 (gDn g) 0 * g 0 < (r'₀ 1 + r'₀ 2) * g 0 := by rw [add_mul]; omega
      exact Nat.lt_of_mul_lt_mul_right h3
    have hI_dn_m1 : ![minMult3 (gUp g) 0, 0, 0] ∈ I_DN H g δ := by
      set j3 := min (minMult3 (gUp g) 0 + 1) (r₁ 1)
      set j5 := minMult3 (gUp g) 0 + 1 - j3
      unfold I_DN W_DN dot3 gDn
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        zero_mul, add_zero]
      refine ⟨j3 * g 2 + (r₁ 1 - j3) * g 3 + j5 * g 4 + (r₁ 2 - j5) * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 0 j3 (r₁ 1 - j3) j5 (r₁ 2 - j5), ?_⟩
      have hr1z : (minMult3 (gUp g) 0 : ℤ) * g 1 = r₁ 1 * g 3 + r₁ 2 * g 5 := by exact_mod_cast hr1_eq
      have _c1 : ((r₁ 1 - j3 : ℕ) : ℤ) = (r₁ 1 : ℤ) - j3 := by omega
      have _c2 : ((r₁ 2 - j5 : ℕ) : ℤ) = (r₁ 2 : ℤ) - j5 := by omega
      have _cj5 : (j5 : ℤ) = (minMult3 (gUp g) 0 : ℤ) + 1 - j3 := by omega
      push_cast; simp only [_c1, _c2, _cj5,
        show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
        show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1,
        show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at hr1z ⊢
      ring_nf at hr1z ⊢; linarith only [hr1z]
    have hI_up_m0' : ![minMult3 (gDn g) 0, 0, 0] ∈ I_UP H g δ := by
      set j2 := min (minMult3 (gDn g) 0 + 1) (r'₀ 1)
      set j4 := minMult3 (gDn g) 0 + 1 - j2
      unfold I_UP W_UP dot3 gUp
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        zero_mul, add_zero]
      refine ⟨(r'₀ 1 - j2) * g 2 + j2 * g 3 + (r'₀ 2 - j4) * g 4 + j4 * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 0 (r'₀ 1 - j2) j2 (r'₀ 2 - j4) j4, ?_⟩
      have hr0z : (minMult3 (gDn g) 0 : ℤ) * g 0 = r'₀ 1 * g 2 + r'₀ 2 * g 4 := by exact_mod_cast hr'0_eq
      have _c1 : ((r'₀ 1 - j2 : ℕ) : ℤ) = (r'₀ 1 : ℤ) - j2 := by omega
      have _c2 : ((r'₀ 2 - j4 : ℕ) : ℤ) = (r'₀ 2 : ℤ) - j4 := by omega
      have _cj4 : (j4 : ℤ) = (minMult3 (gDn g) 0 : ℤ) + 1 - j2 := by omega
      push_cast; simp only [_c1, _c2, _cj4,
        show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
        show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1,
        show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at hr0z ⊢
      ring_nf at hr0z ⊢; linarith only [hr0z]
    have hQu0_lt : Qu 0 < minMult3 (gUp g) 0 := by
      by_contra hge
      have hdom : ![minMult3 (gUp g) 0, 0, 0] ∈ D_DN g F δ := ⟨Qu, hQuZ, fun t => by fin_cases t <;> simp <;> omega⟩
      exact ((proposition_2_4_z3dual_proved hS).1.2 ![minMult3 (gUp g) 0, 0, 0]).mp hI_dn_m1 hdom
    have hPu0_lt : Pu 0 < minMult3 (gDn g) 0 := by
      by_contra hge
      have hdom : ![minMult3 (gDn g) 0, 0, 0] ∈ D_UP g F δ := ⟨Pu, hPuZ, fun t => by fin_cases t <;> simp <;> omega⟩
      exact ((proposition_2_4_z3dual_proved hS).1.1 ![minMult3 (gDn g) 0, 0, 0]).mp hI_up_m0' hdom
    omega
  · -- Case 2: `g₄ = max(g₀, g₂, g₄)`
    have hg04 : g 0 < g 4 := lt_of_le_of_ne hg04_le (fun h => by have := hS.injective h; simp at this)
    have hg24 : g 2 < g 4 := lt_of_le_of_ne hg24_le (fun h => by have := hS.injective h; simp at this)
    obtain ⟨r₅, r₃, hr5_rel, hr5_1, hr3_rel, hr3_split⟩ :=
      aa_g4_herzog_up hS hr1_rel hr1_1 hr1_2 (by omega)
    obtain ⟨r'₄, r'₂, hr4_rel, hr4_1, hr'2_rel, hr'2_split⟩ :=
      aa_g4_herzog_dn hS hr'0_rel hr'0_1 hr'0_2 (by omega)
    have hm5_ge : c₁ + d₁ + ε₁ + 1 ≤ minMult3 (gUp g) 2 :=
      aa_g4_step20_up hS hK4 hK_no2 hrep1_2 hrepK_2 hcK hd1 hsc hsd hW1 hsum hm5_bd hg04 hg24 hr5_rel hr5_1
    have hm4'_ge : c₁ + d₁ + ε₁ + 1 ≤ minMult3 (gDn g) 2 :=
      aa_g4_step20_dn hS hK4 h1_no3 hrep1_2 hrepK_2 hcK hd1 hsc hsd hWK hsum hm4'_bd hg04 hg24 hr4_rel hr4_1
    have hnot_bd_dn : ¬ (d₁ = 1 ∧ β₁ = 0 ∧ D.s' = cK) := by
      rintro ⟨hd1_1, hβ0, hs'cK⟩
      have hεK : ε₁ = K := by omega
      have hdK_eq : dK = K := by omega
      have hpqs' : (D.p' : ℤ) * g 0 + D.q' * g 2 + D.s' * g 4 = ((h₁ + K * δ : ℕ) : ℤ) - g 2 := by
        have h := D.hpqs'; unfold Z_DN dot3 gDn at h
        simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
      have eK2 : (cK : ℤ) * g 4 + dK * g 5 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_2.2.2
      have hW1_δ : IntMem H (F - ((h₁ : ℤ) - δ - g 3)) := by
        refine ⟨D.p' * g 0 + (D.q' + 1) * g 2,
          by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS D.p' 0 (D.q' + 1) 0 0 0, ?_⟩
        have hKs : ((h₁ + K * δ : ℕ) : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) + δ := by
          have : (K - 1) * δ + δ = K * δ := by conv_rhs => rw [← hK1, add_mul, one_mul]
          omega
        rw [hβ0, hεK, zero_mul, zero_add] at hW1; rw [hs'cK] at hpqs'; rw [hdK_eq] at eK2
        push_cast at hW1 ⊢; linarith only [hW1, hpqs', eK2, hKs]
      exact (hS.symmetric _).mp D.hloA hW1_δ
    -- Subcase 2a: one side positive (`1 ≤ D.p ∧ 1 ≤ D.s` or `1 ≤ D.p' ∧ 1 ≤ D.s'`)
    by_cases hps : 1 ≤ D.p ∧ 1 ≤ D.s
    · obtain ⟨κ, hκ1, hκ_eq⟩ := hκ_up hps.1 hps.2
      exact aa_g4_kill_kappa_up hS hK4 hcK hd1 hs_le hsc hsum hg04 hm5_ge hnot_bd hr1_2_le hr3_rel hr3_split hκ1 hκ_eq
    · by_cases hps' : 1 ≤ D.p' ∧ 1 ≤ D.s'
      · -- Construct `κ' g 2 = (β₁ + 1) g 0 + (ε₁ + 1) g 4` via `D_DN` box duality (exact DN mirror of `lemma_7_1(2)`)!
        have hpqs' : (D.p' : ℤ) * g 0 + D.q' * g 2 + D.s' * g 4 = ((h₁ + K * δ : ℕ) : ℤ) - g 2 := by
          have h := D.hpqs'; unfold Z_DN dot3 gDn at h
          simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
        obtain ⟨_, _, _, _, _, _, _, hK_nc⟩ := B0145_spec' hS hhK
        have hKs : ((h₁ + K * δ : ℕ) : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) + δ := by
          have : (K - 1) * δ + δ = K * δ := by conv_rhs => rw [← hK1, add_mul, one_mul]
          omega
        have hnotI : ![D.p' - 1, D.q' + 1, D.s' - 1] ∉ I_DN H g δ := by
          intro hI
          change IntMem H ((((D.p' - 1) * g 0 + (D.q' + 1) * g 2 + (D.s' - 1) * g 4 : ℕ) : ℤ) - δ) at hI
          apply hK_nc 0 (by decide) 4 (by decide)
          have _cp : ((D.p' - 1 : ℕ) : ℤ) = (D.p' : ℤ) - 1 := by omega
          have _cs : ((D.s' - 1 : ℕ) : ℤ) = (D.s' : ℤ) - 1 := by omega
          have heq : ((((D.p' - 1) * g 0 + (D.q' + 1) * g 2 + (D.s' - 1) * g 4 : ℕ) : ℤ) - δ) =
              ((h₁ + (K - 1) * δ : ℕ) : ℤ) - g 0 - g 4 := by
            push_cast at hpqs' hKs ⊢; rw [_cp, _cs]; linarith only [hpqs', hKs]
          rwa [heq] at hI
        have hdom_ex : ![D.p' - 1, D.q' + 1, D.s' - 1] ∈ D_DN g F δ := by
          by_contra hnotD; exact hnotI (((proposition_2_4_z3dual_proved hS).1.2 _).mpr hnotD)
        obtain ⟨Q1, hQ1Z, hQ1dom⟩ := hdom_ex
        have hI1 : ![D.p', D.q' + 1, D.s' - 1] ∈ I_DN H g δ := by
          change IntMem H (((D.p' * g 0 + (D.q' + 1) * g 2 + (D.s' - 1) * g 4 : ℕ) : ℤ) - δ)
          have hK_4 : IntMem H (((h₁ + (K - 1) * δ : ℕ) : ℤ) - g 4) := (B0145_spec' hS hhK).2.2.2.1
          have _cs : ((D.s' - 1 : ℕ) : ℤ) = (D.s' : ℤ) - 1 := by omega
          have heq : (((D.p' * g 0 + (D.q' + 1) * g 2 + (D.s' - 1) * g 4 : ℕ) : ℤ) - δ) =
              ((h₁ + (K - 1) * δ : ℕ) : ℤ) - g 4 := by push_cast at hpqs' hKs ⊢; rw [_cs]; linarith only [hpqs', hKs]
          rwa [heq]
        have hI2 : ![D.p' - 1, D.q' + 1, D.s'] ∈ I_DN H g δ := by
          change IntMem H ((((D.p' - 1) * g 0 + (D.q' + 1) * g 2 + D.s' * g 4 : ℕ) : ℤ) - δ)
          have hK_0 : IntMem H (((h₁ + (K - 1) * δ : ℕ) : ℤ) - g 0) := (B0145_spec' hS hhK).2.1
          have _cp : ((D.p' - 1 : ℕ) : ℤ) = (D.p' : ℤ) - 1 := by omega
          have heq : ((((D.p' - 1) * g 0 + (D.q' + 1) * g 2 + D.s' * g 4 : ℕ) : ℤ) - δ) =
              ((h₁ + (K - 1) * δ : ℕ) : ℤ) - g 0 := by push_cast at hpqs' hKs ⊢; rw [_cp]; linarith only [hpqs', hKs]
          rwa [heq]
        have hQ10_eq : Q1 0 = D.p' - 1 := by
          have hge : D.p' - 1 ≤ Q1 0 := by simpa using hQ1dom 0
          have hlt : ¬ D.p' ≤ Q1 0 := fun h =>
            ((proposition_2_4_z3dual_proved hS).1.2 _).mp hI1 ⟨Q1, hQ1Z, fun t => by have ht := hQ1dom t; fin_cases t <;> simp at ht ⊢ <;> omega⟩
          omega
        have hQ12_eq : Q1 2 = D.s' - 1 := by
          have hge : D.s' - 1 ≤ Q1 2 := by simpa using hQ1dom 2
          have hlt : ¬ D.s' ≤ Q1 2 := fun h =>
            ((proposition_2_4_z3dual_proved hS).1.2 _).mp hI2 ⟨Q1, hQ1Z, fun t => by have ht := hQ1dom t; fin_cases t <;> simp at ht ⊢ <;> omega⟩
          omega
        have hQ11_ge : D.q' + 1 ≤ Q1 1 := by simpa using hQ1dom 1
        set κ' := Q1 1 - D.q'
        have hκ'_eq : (β₁ + 1) * g 0 + (ε₁ + 1) * g 4 = κ' * g 2 := by
          have hQ1d : (Q1 0 : ℤ) * g 0 + Q1 1 * g 2 + Q1 2 * g 4 = F + δ := by
            have h := hQ1Z; unfold Z_DN dot3 gDn at h; simpa using h
          have _cp : ((D.p' - 1 : ℕ) : ℤ) = (D.p' : ℤ) - 1 := by omega
          have _cs : ((D.s' - 1 : ℕ) : ℤ) = (D.s' : ℤ) - 1 := by omega
          have _cκ : (κ' : ℤ) = (Q1 1 : ℤ) - D.q' := by omega
          rw [hQ10_eq, hQ12_eq] at hQ1d
          have hz : (((β₁ + 1) * g 0 + (ε₁ + 1) * g 4 : ℕ) : ℤ) = ((κ' * g 2 : ℕ) : ℤ) := by
            push_cast at hWK hpqs' hKs ⊢; rw [_cp, _cs] at hQ1d; rw [_cκ]; linarith only [hQ1d, hpqs', hKs, hWK]
          exact_mod_cast hz
        exact aa_g4_kill_kappa_dn hS hK4 hcK hd1 hs'_le hsc hsd hsum hg04 hm4'_ge hnot_bd_dn
          hr'0_2_le hr'2_rel hr'2_split (by omega) hκ'_eq
      · -- Subcase 2b: both sides have a zero!
        exact aa_g4_subcase2b hS D hK4 hrep1_0 hrep1_2 hrepK_0 hrepK_2 hW1 hWK hsum hg04 hg24
          hP2 hnot_bd hnot_bd_dn hr1_rel hr1_1 hr1_2 hr1_1_le hr1_2_le
          hr'0_rel hr'0_1 hr'0_2 hr'0_1_le hr'0_2_le hm5_ge hm4'_ge

/-! ### Theorem 7.7: Sharp Bound for Double-Stopped (`AA`) Walks (`K ≤ 3`) -/

/-- Universal upper bound of Theorem 7.7: every maximal `AA` walk in `B0145` has `K ≤ 3`. -/
theorem theorem_7_7_aa_sharp_upper {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ)
    (hwalk : IsMaximalWalk (B0145 g) δ h₁ K)
    (hloA : lowerStopType H g δ h₁ 0 2 = StopType.A)
    (hhiA : upperStopType H g δ h₁ K 0 2 = StopType.A) :
    K ≤ 3 := by
  by_contra hK4; push Not at hK4
  have hK2 : 2 ≤ K := by omega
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
  -- Build `AAWalkData` by minimizing `q` on `Z_UP(h₀ - g₃)` and `q'` on `Z_DN(h_{K+1} - g₂)`
  have hs0 : g 1 = g 0 + δ := hS.step 0
  have hs1 : g 3 = g 2 + δ := hS.step 1
  have hs2 : g 5 = g 4 + δ := hS.step 2
  obtain ⟨_, _, _, _, _, _, h1_no3, _⟩ := B0145_spec' hS hh1
  obtain ⟨_, _, _, _, _, hK_no2, _, _⟩ := B0145_spec' hS hhK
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
    have hKs : (K - 1) * δ + δ = K * δ := by conv_rhs => rw [← hK1, add_mul, one_mul]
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
  let D : AAWalkData H g F δ h₁ K := ⟨hK2, hwalk, hloA_mem, hhiA_mem, p, q, s, hpqs, hq_min, p', q', s', hpqs', hq'_min⟩
  -- Eliminate interior case (`Prop 7.2`) and `g₂ = max` (`Lemma 7.4`)
  have hzero : D.p = 0 ∨ D.s = 0 ∨ D.p' = 0 ∨ D.s' = 0 := by
    by_contra hpos; push Not at hpos
    have := proposition_7_2_aa_interior_proved hS D (by omega) (by omega) (by omega) (by omega)
    omega
  have hmax : (g 2 ≤ g 0 ∧ g 4 ≤ g 0) ∨ (g 0 ≤ g 4 ∧ g 2 ≤ g 4) := by
    have hnot2 : ¬ (g 0 ≤ g 2 ∧ g 4 ≤ g 2) := fun h => by
      have := lemma_7_4_aa_xjump_g2_proved hS D h; omega
    omega
  obtain ⟨⟨a₁, b₁, hrep1_0, ha1, hb1⟩, ⟨c₁, d₁, hrep1_2, hc1, hd1⟩, ⟨x₁, γ₁, η₁, hx1, hrepX1⟩⟩ :=
    B0145_reps' hS hh1
  obtain ⟨⟨aK, bK, hrepK_0, haK, hbK⟩, ⟨cK, dK, hrepK_2, hcK, hdK⟩, ⟨xK, γK, ηK, hxK, hrepXK⟩⟩ :=
    B0145_reps' hS hhK
  obtain ⟨hsa, hsb, hsc, hsd⟩ := walk_shift_ends hS hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨_, _, hp_le, hs_le, hp'_le, hs'_le⟩ := aa_basic_bounds hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨β₁, ε₁, hsum, hW1, _⟩ := lemma_7_1_aa_setup_proved hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  have ⟨hDUP_b, hDUP_d, hDDN_a, hDDN_c⟩ :
      ![bK - 1, 0, 0] ∈ D_UP g F δ ∧ ![0, 0, dK - 1] ∈ D_UP g F δ ∧
      ![a₁ - 1, 0, 0] ∈ D_DN g F δ ∧ ![0, 0, c₁ - 1] ∈ D_DN g F δ :=
    (lemma_6_1_6axis_proved hS D.hK hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK).2.2.1.1
  obtain ⟨hsat_p', hsat_p, hsat_s', hsat_s⟩ :=
    lemma_7_6_boundary_sat_proved hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2 hW1 hsum
  -- No simultaneous exceeding corners on `u`-axis (`Lemma 7.5`) or `w`-axis (`Lemma 7.5` via `aa_swap02`)!
  have hno_both_u : ¬ ((∃ P ∈ Z_UP g (F - δ), β₁ + D.p < P 0) ∧ (∃ Q ∈ Z_DN g (F + δ), β₁ + D.p' < Q 0)) :=
    fun ⟨hup, hdn⟩ => lemma_7_5_aa_g0_g4_proved hS D hK4 hzero hW1 hsum hup hdn hmax
  have hno_both_w : ¬ ((∃ P ∈ Z_UP g (F - δ), ε₁ + D.s < P 2) ∧ (∃ Q ∈ Z_DN g (F + δ), ε₁ + D.s' < Q 2)) := by
    rintro ⟨⟨Pw, hPwZ, hPw_gt⟩, ⟨Qw, hQwZ, hQw_gt⟩⟩
    let g' := gSwap02 g
    have hS' : SixConstantStep H g' F δ := sixConstantStep_swap02 hS
    let D' := aa_swap02 hS D
    have hW1' : ((ε₁ * g' 1 + β₁ * g' 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g' 3 : ℤ) := by
      dsimp only [g']; rw [gSwap02_1, gSwap02_5, gSwap02_3]; push_cast at hW1 ⊢; linarith only [hW1]
    have hzero' : D'.p = 0 ∨ D'.s = 0 ∨ D'.p' = 0 ∨ D'.s' = 0 := by
      dsimp only [D', aa_swap02]; rcases hzero with h | h | h | h <;> simp [h]
    have hmax' : (g' 2 ≤ g' 0 ∧ g' 4 ≤ g' 0) ∨ (g' 0 ≤ g' 4 ∧ g' 2 ≤ g' 4) := by
      dsimp only [g']; rw [gSwap02_0, gSwap02_2, gSwap02_4]; rcases hmax with h | h
      · exact Or.inr ⟨h.2, h.1⟩
      · exact Or.inl ⟨h.2, h.1⟩
    exact lemma_7_5_aa_g0_g4_proved hS' D' hK4 hzero' hW1' (by omega)
      ⟨![Pw 2, Pw 1, Pw 0], swap02_ZUP hPwZ, by simp [D', aa_swap02]; omega⟩
      ⟨![Qw 2, Qw 1, Qw 0], swap02_ZDN hQwZ, by simp [D', aa_swap02]; omega⟩ hmax'
  -- Bound `β₁ ≤ 2` and `ε₁ ≤ 2` unconditionally from `hno_both_w` and `hno_both_u`
  have hβ_le2 : β₁ ≤ 2 := by
    by_cases hw_up : ∃ P ∈ Z_UP g (F - δ), ε₁ + D.s < P 2
    · have hno_dn : ∀ Q ∈ Z_DN g (F + δ), Q 2 ≤ ε₁ + D.s' := fun Q hQZ => by
        by_contra hgt; push Not at hgt; exact hno_both_w ⟨hw_up, Q, hQZ, hgt⟩
      obtain ⟨Q, hQZ, hQdom⟩ := hDDN_c
      have h1 : c₁ - 1 ≤ Q 2 := by simpa using hQdom 2
      have h2 := hno_dn Q hQZ; omega
    · obtain ⟨P, hPZ, hPdom⟩ := hDUP_d
      have h1 : dK - 1 ≤ P 2 := by simpa using hPdom 2
      have h2 : P 2 ≤ ε₁ + D.s := by by_contra hgt; push Not at hgt; exact hw_up ⟨P, hPZ, hgt⟩
      omega
  have hε_le2 : ε₁ ≤ 2 := by
    by_cases hu_up : ∃ P ∈ Z_UP g (F - δ), β₁ + D.p < P 0
    · have hno_dn : ∀ Q ∈ Z_DN g (F + δ), Q 0 ≤ β₁ + D.p' := fun Q hQZ => by
        by_contra hgt; push Not at hgt; exact hno_both_u ⟨hu_up, Q, hQZ, hgt⟩
      obtain ⟨Q, hQZ, hQdom⟩ := hDDN_a
      have h1 : a₁ - 1 ≤ Q 0 := by simpa using hQdom 0
      have h2 := hno_dn Q hQZ; omega
    · obtain ⟨P, hPZ, hPdom⟩ := hDUP_b
      have h1 : bK - 1 ≤ P 0 := by simpa using hPdom 0
      have h2 : P 0 ≤ β₁ + D.p := by by_contra hgt; push Not at hgt; exact hu_up ⟨P, hPZ, hgt⟩
      omega
  -- Now use the zero coordinate + Lemma 7.6 to tighten one of `ε₁, β₁` to `≤ 1`!
  rcases hzero with hp0 | hs0z | hp'0 | hs'0
  · -- `D.p = 0` → `ε₁ ≤ 1`
    by_cases hu_up : ∃ P ∈ Z_UP g (F - δ), β₁ + D.p < P 0
    · have hp'_lt : D.p' < aK := by
        by_contra hge; have heq : D.p' = aK := by omega
        obtain ⟨P, hPZ, hgt⟩ := hu_up; have := hsat_p' heq P hPZ; omega
      have hno_dn : ∀ Q ∈ Z_DN g (F + δ), Q 0 ≤ β₁ + D.p' := fun Q hQZ => by
        by_contra hgt; push Not at hgt; exact hno_both_u ⟨hu_up, Q, hQZ, hgt⟩
      obtain ⟨Q, hQZ, hQdom⟩ := hDDN_a
      have h1 : a₁ - 1 ≤ Q 0 := by simpa using hQdom 0
      have h2 := hno_dn Q hQZ; omega
    · obtain ⟨P, hPZ, hPdom⟩ := hDUP_b
      have h1 : bK - 1 ≤ P 0 := by simpa using hPdom 0
      have h2 : P 0 ≤ β₁ + D.p := by by_contra hgt; push Not at hgt; exact hu_up ⟨P, hPZ, hgt⟩
      omega
  · -- `D.s = 0` → `β₁ ≤ 1`
    by_cases hw_up : ∃ P ∈ Z_UP g (F - δ), ε₁ + D.s < P 2
    · have hs'_lt : D.s' < cK := by
        by_contra hge; have heq : D.s' = cK := by omega
        obtain ⟨P, hPZ, hgt⟩ := hw_up; have := hsat_s' heq P hPZ; omega
      have hno_dn : ∀ Q ∈ Z_DN g (F + δ), Q 2 ≤ ε₁ + D.s' := fun Q hQZ => by
        by_contra hgt; push Not at hgt; exact hno_both_w ⟨hw_up, Q, hQZ, hgt⟩
      obtain ⟨Q, hQZ, hQdom⟩ := hDDN_c
      have h1 : c₁ - 1 ≤ Q 2 := by simpa using hQdom 2
      have h2 := hno_dn Q hQZ; omega
    · obtain ⟨P, hPZ, hPdom⟩ := hDUP_d
      have h1 : dK - 1 ≤ P 2 := by simpa using hPdom 2
      have h2 : P 2 ≤ ε₁ + D.s := by by_contra hgt; push Not at hgt; exact hw_up ⟨P, hPZ, hgt⟩
      omega
  · -- `D.p' = 0` → `ε₁ ≤ 1`
    by_cases hu_dn : ∃ Q ∈ Z_DN g (F + δ), β₁ + D.p' < Q 0
    · have hp_lt : D.p < b₁ := by
        by_contra hge; have heq : D.p = b₁ := by omega
        obtain ⟨Q, hQZ, hgt⟩ := hu_dn; have := hsat_p heq Q hQZ; omega
      have hno_up : ∀ P ∈ Z_UP g (F - δ), P 0 ≤ β₁ + D.p := fun P hPZ => by
        by_contra hgt; push Not at hgt; exact hno_both_u ⟨⟨P, hPZ, hgt⟩, hu_dn⟩
      obtain ⟨P, hPZ, hPdom⟩ := hDUP_b
      have h1 : bK - 1 ≤ P 0 := by simpa using hPdom 0
      have h2 := hno_up P hPZ; omega
    · obtain ⟨Q, hQZ, hQdom⟩ := hDDN_a
      have h1 : a₁ - 1 ≤ Q 0 := by simpa using hQdom 0
      have h2 : Q 0 ≤ β₁ + D.p' := by by_contra hgt; push Not at hgt; exact hu_dn ⟨Q, hQZ, hgt⟩
      omega
  · -- `D.s' = 0` → `β₁ ≤ 1`
    by_cases hw_dn : ∃ Q ∈ Z_DN g (F + δ), ε₁ + D.s' < Q 2
    · have hs_lt : D.s < d₁ := by
        by_contra hge; have heq : D.s = d₁ := by omega
        obtain ⟨Q, hQZ, hgt⟩ := hw_dn; have := hsat_s heq Q hQZ; omega
      have hno_up : ∀ P ∈ Z_UP g (F - δ), P 2 ≤ ε₁ + D.s := fun P hPZ => by
        by_contra hgt; push Not at hgt; exact hno_both_w ⟨⟨P, hPZ, hgt⟩, hw_dn⟩
      obtain ⟨P, hPZ, hPdom⟩ := hDUP_d
      have h1 : dK - 1 ≤ P 2 := by simpa using hPdom 2
      have h2 := hno_up P hPZ; omega
    · obtain ⟨Q, hQZ, hQdom⟩ := hDDN_c
      have h1 : c₁ - 1 ≤ Q 2 := by simpa using hQdom 2
      have h2 : Q 2 ≤ ε₁ + D.s' := by by_contra hgt; push Not at hgt; exact hw_dn ⟨Q, hQZ, hgt⟩
      omega

/-- Theorem 7.7 (Sharp Bound for Double-Stopped Walks): every maximal `AA` walk in `B0145`
satisfies `K ≤ 3`, and equality is attained. -/
theorem theorem_7_7_aa_sharp_proved :
    (∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ} {h₁ K : ℕ},
      SixConstantStep H g F δ →
      IsMaximalWalk (B0145 g) δ h₁ K →
      lowerStopType H g δ h₁ 0 2 = StopType.A →
      upperStopType H g δ h₁ K 0 2 = StopType.A →
      K ≤ 3) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ h₁ : ℕ),
      SixConstantStep H g F δ ∧
      IsMaximalWalk (B0145 g) δ h₁ 3 ∧
      lowerStopType H g δ h₁ 0 2 = StopType.A ∧
      upperStopType H g δ h₁ 3 0 2 = StopType.A) :=
  ⟨fun hS hwalk hloA hhiA => theorem_7_7_aa_sharp_upper hS hwalk hloA hhiA,
   ⟨_, _, _, _, _, witness_7_7_aa_len_3_rho_22_proved.1, witness_7_7_aa_len_3_rho_22_proved.2.2⟩⟩

end BresinskyB.Proofs.Sec7

