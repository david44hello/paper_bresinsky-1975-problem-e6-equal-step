/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import BresinskyB.Proofs.Sec7_AA_Boundary
import all Bresinsky.GeneratorGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Section 7 (Part 3): Interior Case for Double-Stopped (`AA`) Walks (Proposition 7.2)
-/

@[expose] public section

namespace BresinskyB.Proofs.Sec7

open Bresinsky BresinskyB BresinskyB.Proofs BresinskyB.Proofs.Sec6

/-! ### Proposition 7.2: Interior Case (`p, s, p', s' ≥ 1 → K ≤ 3`) -/

set_option maxHeartbeats 800000 in
/-- Helper for Proposition 7.2: if `S_UP` is non-CI and `Pstar` is a `u`-exceeding corner
and `Qstar` is a `w`-exceeding corner on `Z_UP(F - δ)` (two-sided exceeding corners on UP),
and `1 ≤ D.p, D.s, D.p', D.s'`, `4 ≤ K`, contradiction! -/
theorem aa_interior_twosided_up {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K) (hK4 : 4 ≤ K)
    (hp : 1 ≤ D.p) (hs : 1 ≤ D.s) (hp' : 1 ≤ D.p') (hs' : 1 ≤ D.s')
    {a₁ b₁ c₁ d₁ aK bK cK dK β₁ ε₁ : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK)
    (hW1 : ((β₁ * g 1 + ε₁ * g 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ))
    (hsum : β₁ + ε₁ = K)
    (hgcd : Nat.gcd (β₁ + 1) (ε₁ + 1) = 1)
    (hm3 : minMult3 (gUp g) 1 = K + 2)
    (hr3 : IsHerzogRel3 (gUp g) 1 ![β₁ + 1, 0, ε₁ + 1])
    (hu_ex : ∃ Pstar ∈ Z_UP g (F - δ), β₁ + D.p < Pstar 0)
    (hw_ex : ∃ Pstar ∈ Z_UP g (F - δ), ε₁ + D.s < Pstar 2) : False := by
  have hK2 := D.hK
  have hcont := D.hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  obtain ⟨_, _, _, _, _, hK_no2, _, _⟩ := B0145_spec' hS hhK
  obtain ⟨ha1, hb1⟩ := (B0145_rep_pos' hS hh1).1 a₁ b₁ hrep1_0
  obtain ⟨hc1, hd1⟩ := (B0145_rep_pos' hS hh1).2 c₁ d₁ hrep1_2
  obtain ⟨haK, hbK⟩ := (B0145_rep_pos' hS hhK).1 aK bK hrepK_0
  obtain ⟨hcK, hdK⟩ := (B0145_rep_pos' hS hhK).2 cK dK hrepK_2
  obtain ⟨hsa, hsb, hsc, hsd⟩ := walk_shift_ends hS hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨hq_lt, _, hp_le, hs_le, _, _⟩ := aa_basic_bounds hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨x₁, γ₁, η₁, hx1, hrepX1⟩ := (B0145_reps' hS hh1).2.2
  obtain ⟨xK, γK, ηK, hxK, hrepXK⟩ := (B0145_reps' hS hhK).2.2
  have h61 := lemma_6_1_6axis_proved hS D.hK hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK
  have hm1_bd : bK + 1 ≤ minMult3 (gUp g) 0 := h61.2.1.1
  have hm5_bd : dK + 1 ≤ minMult3 (gUp g) 2 := h61.2.1.2.1
  clear h61 hrepX1 hrepXK hx1 hxK x₁ γ₁ η₁ xK γK ηK
  have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by linarith only [hK4])
  obtain ⟨Pu, hPuZ, hPu_gt⟩ := hu_ex
  have ⟨xu, r₁, hxu1, hr1_rel, hr1_1, hr1_2, hPu_eq⟩ :
      ∃ (xu : ℕ) (r₁ : Fin 3 → ℕ), 1 ≤ xu ∧ IsHerzogRel3 (gUp g) 0 r₁ ∧ 1 ≤ r₁ 1 ∧ 1 ≤ r₁ 2 ∧
        ∀ t : Fin 3, (Pu t : ℤ) = (![β₁ + D.p, D.q, ε₁ + D.s] t : ℤ) - xu * herzogVec3 (gUp g) 0 r₁ t := by
    obtain ⟨β₀, ε₀, _, _, _, huniq10, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hexceed_u⟩ :=
      lemma_7_1_aa_setup_proved hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
    have hβε : β₁ = β₀ ∧ ε₁ = ε₀ := by
      have h1 := huniq10 ![0, β₁, 0, 0, 0, ε₁] (by unfold weightedDegree; rw [Fin.sum_univ_six]; simpa using hW1)
      exact ⟨by have t := h1.2.1; simp at t; exact t, by have t := h1.2.2.2.2.2; simp at t; exact t⟩
    rcases hβε with ⟨rfl, rfl⟩
    obtain ⟨_, _, xu, r₁, h⟩ := hexceed_u Pu hPuZ hPu_gt
    exact ⟨xu, r₁, h⟩
  let g' := gSwap02 g
  obtain ⟨Pw, hPwZ, hPw_gt⟩ := hw_ex
  have ⟨xw, r₅', hxw1, hr5'_rel, hr5'_1, hr5'_2, hPw_eq⟩ :
      ∃ (xw : ℕ) (r₅' : Fin 3 → ℕ), 1 ≤ xw ∧ IsHerzogRel3 (gUp g') 0 r₅' ∧ 1 ≤ r₅' 1 ∧ 1 ≤ r₅' 2 ∧
        ∀ t : Fin 3, ((![Pw 2, Pw 1, Pw 0] t : ℕ) : ℤ) =
          ((![ε₁ + D.s, D.q, β₁ + D.p] t : ℕ) : ℤ) - xw * herzogVec3 (gUp g') 0 r₅' t := by
    have hS' : SixConstantStep H g' F δ := sixConstantStep_swap02 hS
    let D' := aa_swap02 hS D
    have hrep1_0' : IsUnwrappedRep6 g' 0 h₁ c₁ d₁ := swap02_rep0 hrep1_2
    have hrep1_2' : IsUnwrappedRep6 g' 2 h₁ a₁ b₁ := swap02_rep2 hrep1_0
    have hrepK_0' : IsUnwrappedRep6 g' 0 (h₁ + (K - 1) * δ) cK dK := swap02_rep0 hrepK_2
    have hrepK_2' : IsUnwrappedRep6 g' 2 (h₁ + (K - 1) * δ) aK bK := swap02_rep2 hrepK_0
    obtain ⟨β'₀, ε'₀, _, _, _, huniq1', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hexceed_w⟩ :=
      lemma_7_1_aa_setup_proved hS' D' hrep1_0' hrep1_2' hrepK_0' hrepK_2'
    have hW1' : ((ε₁ * g' 1 + β₁ * g' 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g' 3 : ℤ) := by
      dsimp only [g']; rw [gSwap02_1, gSwap02_5, gSwap02_3]; push_cast at hW1 ⊢; linarith only [hW1]
    have hβε' : ε₁ = β'₀ ∧ β₁ = ε'₀ := by
      have h := huniq1' ![0, ε₁, 0, 0, 0, β₁] (by unfold weightedDegree; rw [Fin.sum_univ_six]; simpa using hW1')
      exact ⟨by have t := h.2.1; simp at t; exact t, by have t := h.2.2.2.2.2; simp at t; exact t⟩
    have hPw' : ![Pw 2, Pw 1, Pw 0] ∈ Z_UP g' (F - δ) := swap02_ZUP hPwZ
    have hDp' : D'.p = D.s := rfl
    have hDq' : D'.q = D.q := rfl
    have hDs' : D'.s = D.p := rfl
    obtain ⟨_, _, xw, r₅', hxw1, hr5'_rel, hr5'_1, hr5'_2, hPw_eq⟩ := hexceed_w _ hPw' (by simp [hDp']; omega)
    rw [← hβε'.1, ← hβε'.2, hDp', hDq', hDs'] at hPw_eq
    exact ⟨xw, r₅', hxw1, hr5'_rel, hr5'_1, hr5'_2, hPw_eq⟩
  -- `gUp g` must be non-CI! (Since `hr3` has all entries nonzero, CI would force `m₁ g 1 = m₅ g 5`, contradicting `hr1_1 ≥ 1`!)
  rcases herzog_three_gen_proved (gUp g) (gUp_pos hS) (gUp_min hS) with
    ⟨_, i, j, k, rk, hij, hik, hjk, hci_eq, hrk, hgen⟩ |
    ⟨_, r, hr_spec, hr_pos, hr_uniq, hv_sum, _⟩
  · -- CI case impossible: `r₁`, `r₃`, `r₅` ALL have positive off-diagonal entries!
    exfalso
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · -- `k = 0`: `m₃ g 3 = m₅ g 5`!
      have hm35 : minMult3 (gUp g) 1 * g 3 = minMult3 (gUp g) 2 * g 5 := by
        have hij_c : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by fin_cases i <;> fin_cases j <;> simp at hij hik hjk ⊢
        rcases hij_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [gUp] using hci_eq
        · simpa [gUp] using hci_eq.symm
      have hhr3 : (K + 2) * g 3 = (β₁ + 1) * g 1 + (ε₁ + 1) * g 5 := by
        have h := hr3.2; rw [hm3] at h; unfold dot3 gUp at h
        simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
      have hm1_le : minMult3 (gUp g) 0 ≤ β₁ + 1 := by
        apply minMult3_le (r := ![0, 0, minMult3 (gUp g) 2 - (ε₁ + 1)]) (by omega) (by simp)
        change (β₁ + 1) * g 1 = 0 * g 1 + 0 * g 3 + (minMult3 (gUp g) 2 - (ε₁ + 1)) * g 5
        have hsub : minMult3 (gUp g) 2 * g 5 = (minMult3 (gUp g) 2 - (ε₁ + 1)) * g 5 + (ε₁ + 1) * g 5 := by
          have : minMult3 (gUp g) 2 = (minMult3 (gUp g) 2 - (ε₁ + 1)) + (ε₁ + 1) :=
            (Nat.sub_add_cancel (by linarith only [hm5_bd, hsd, hd1, hsum, hK1])).symm
          conv_lhs => rw [this, add_mul]
        rw [hm3] at hm35; linarith only [hm35, hhr3, hsub]
      have hε0 : ε₁ = 0 := by linarith only [hm1_le, hm1_bd, hsb, hb1, hsum, hK1]
      have hm1_eq : minMult3 (gUp g) 0 = β₁ + 1 := by linarith only [hm1_le, hm1_bd, hsb, hb1, hsum, hK1]
      have hPu2_eq := hPu_eq 2; have hPu1_eq := hPu_eq 1
      simp only [herzogVec3, show (2 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hPu1_eq hPu2_eq
      have hr1_1_lt : r₁ 1 < minMult3 (gUp g) 1 := by
        have h1 : (r₁ 1 : ℤ) ≤ (xu : ℤ) * r₁ 1 := by nlinarith only [hxu1, hr1_1]
        have h2 : (0 : ℤ) ≤ Pu 1 := by positivity
        have h3 : (D.q : ℤ) < minMult3 (gUp g) 1 := by exact_mod_cast hq_lt
        have : (r₁ 1 : ℤ) < minMult3 (gUp g) 1 := by linarith only [hPu1_eq, h1, h2, h3]
        exact_mod_cast this
      have hr1_2_lt : r₁ 2 < minMult3 (gUp g) 2 - (ε₁ + 1) := by
        have h1 : (r₁ 2 : ℤ) ≤ (xu : ℤ) * r₁ 2 := by nlinarith only [hxu1, hr1_2]
        have h2 : (0 : ℤ) ≤ Pu 2 := by positivity
        have hr12_le : r₁ 2 ≤ ε₁ + D.s := by
          have : (r₁ 2 : ℤ) ≤ ((ε₁ + D.s : ℕ) : ℤ) := by linarith only [hPu2_eq, h1, h2]
          exact_mod_cast this
        have hsub_m5 : minMult3 (gUp g) 2 - (ε₁ + 1) + (ε₁ + 1) = minMult3 (gUp g) 2 :=
          Nat.sub_add_cancel (by linarith only [hm5_bd, hsd, hd1, hsum, hK1])
        linarith only [hr12_le, hs_le, hsd, hm5_bd, hε0, hK4, hK1, hsub_m5]
      have hm3_le' : minMult3 (gUp g) 1 ≤ r₁ 1 := by
        apply minMult3_le (r := ![0, 0, minMult3 (gUp g) 2 - (ε₁ + 1) - r₁ 2]) hr1_1 (by simp)
        change r₁ 1 * g 3 = 0 * g 1 + 0 * g 3 + (minMult3 (gUp g) 2 - (ε₁ + 1) - r₁ 2) * g 5
        have hr1_e := hr1_rel.2
        change minMult3 (gUp g) 0 * g 1 = r₁ 0 * g 1 + r₁ 1 * g 3 + r₁ 2 * g 5 at hr1_e
        simp only [hr1_rel.1, zero_mul, zero_add] at hr1_e
        rw [hm1_eq] at hr1_e; rw [hm3] at hm35
        have hsub : minMult3 (gUp g) 2 * g 5 =
            (minMult3 (gUp g) 2 - (ε₁ + 1) - r₁ 2) * g 5 + (ε₁ + 1) * g 5 + r₁ 2 * g 5 := by
          have h1 := Nat.sub_add_cancel (show r₁ 2 ≤ minMult3 (gUp g) 2 - (ε₁ + 1) by linarith only [hr1_2_lt])
          have h2 := Nat.sub_add_cancel (show ε₁ + 1 ≤ minMult3 (gUp g) 2 by linarith only [hm5_bd, hsd, hd1, hsum, hK1])
          have : minMult3 (gUp g) 2 = (minMult3 (gUp g) 2 - (ε₁ + 1) - r₁ 2) + (ε₁ + 1) + r₁ 2 := by linarith only [h1, h2]
          conv_lhs => rw [this, add_mul, add_mul]
        linarith only [hm35, hhr3, hr1_e, hsub]
      linarith only [hm3_le', hr1_1_lt]
    · -- `k = 1`: `m₁ g 1 = m₅ g 5`! Contradicts `hr1_1 ≥ 1` and `r₁ 1 < m₃`!
      have hm15 : minMult3 (gUp g) 0 * g 1 = minMult3 (gUp g) 2 * g 5 := by
        have hij_c : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by fin_cases i <;> fin_cases j <;> simp at hij hik hjk ⊢
        rcases hij_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [gUp] using hci_eq
        · simpa [gUp] using hci_eq.symm
      have hr1_e := hr1_rel.2
      change minMult3 (gUp g) 0 * g 1 = r₁ 0 * g 1 + r₁ 1 * g 3 + r₁ 2 * g 5 at hr1_e
      simp only [hr1_rel.1, zero_mul, zero_add] at hr1_e
      have hPu1_eq := hPu_eq 1
      simp only [herzogVec3, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hPu1_eq
      have hr1_1_lt : r₁ 1 < minMult3 (gUp g) 1 := by
        have h1 : (r₁ 1 : ℤ) ≤ (xu : ℤ) * r₁ 1 := by nlinarith only [hxu1, hr1_1]
        have h2 : (0 : ℤ) ≤ Pu 1 := by positivity
        have h3 : (D.q : ℤ) < minMult3 (gUp g) 1 := by exact_mod_cast hq_lt
        have : (r₁ 1 : ℤ) < minMult3 (gUp g) 1 := by linarith only [hPu1_eq, h1, h2, h3]
        exact_mod_cast this
      have hr1_2_lt : r₁ 2 < minMult3 (gUp g) 2 := by
        have hpos3 : 0 < r₁ 1 * g 3 := Nat.mul_pos hr1_1 (hS.gen_pos 3)
        have hlt : r₁ 2 * g 5 < minMult3 (gUp g) 2 * g 5 := by linarith only [hm15, hr1_e, hpos3]
        exact Nat.lt_of_mul_lt_mul_right hlt
      have hm3_le' : minMult3 (gUp g) 1 ≤ r₁ 1 := by
        apply minMult3_le (r := ![0, 0, minMult3 (gUp g) 2 - r₁ 2]) hr1_1 (by simp)
        change r₁ 1 * g 3 = 0 * g 1 + 0 * g 3 + (minMult3 (gUp g) 2 - r₁ 2) * g 5
        have hsub : minMult3 (gUp g) 2 * g 5 = (minMult3 (gUp g) 2 - r₁ 2) * g 5 + r₁ 2 * g 5 := by
          have : minMult3 (gUp g) 2 = (minMult3 (gUp g) 2 - r₁ 2) + r₁ 2 :=
            (Nat.sub_add_cancel (by linarith only [hr1_2_lt])).symm
          conv_lhs => rw [this, add_mul]
        linarith only [hm15, hr1_e, hsub]
      linarith only [hm3_le', hr1_1_lt]
    · -- `k = 2`: `m₁ g 1 = m₃ g 3`! Mirror of `k = 0`!
      have hm13 : minMult3 (gUp g) 0 * g 1 = minMult3 (gUp g) 1 * g 3 := by
        have hij_c : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by fin_cases i <;> fin_cases j <;> simp at hij hik hjk ⊢
        rcases hij_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [gUp] using hci_eq
        · simpa [gUp] using hci_eq.symm
      have hhr3 : (K + 2) * g 3 = (β₁ + 1) * g 1 + (ε₁ + 1) * g 5 := by
        have h := hr3.2; rw [hm3] at h; unfold dot3 gUp at h
        simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
      have hm5_le : minMult3 (gUp g) 2 ≤ ε₁ + 1 := by
        apply minMult3_le (r := ![minMult3 (gUp g) 0 - (β₁ + 1), 0, 0]) (by omega) (by simp)
        change (ε₁ + 1) * g 5 = (minMult3 (gUp g) 0 - (β₁ + 1)) * g 1 + 0 * g 3 + 0 * g 5
        have hsub : minMult3 (gUp g) 0 * g 1 = (minMult3 (gUp g) 0 - (β₁ + 1)) * g 1 + (β₁ + 1) * g 1 := by
          have : minMult3 (gUp g) 0 = (minMult3 (gUp g) 0 - (β₁ + 1)) + (β₁ + 1) :=
            (Nat.sub_add_cancel (by linarith only [hm1_bd, hsb, hb1, hsum, hK1])).symm
          conv_lhs => rw [this, add_mul]
        rw [hm3] at hm13; linarith only [hm13, hhr3, hsub]
      have hβ0 : β₁ = 0 := by linarith only [hm5_le, hm5_bd, hsd, hd1, hsum, hK1]
      have hm5_eq : minMult3 (gUp g) 2 = ε₁ + 1 := by linarith only [hm5_le, hm5_bd, hsd, hd1, hsum, hK1]
      have hPw1_eq := hPw_eq 1; have hPw2_eq := hPw_eq 2
      simp only [herzogVec3, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hPw1_eq hPw2_eq
      have hr5'_1_lt : r₅' 1 < minMult3 (gUp g) 1 := by
        have h1 : (r₅' 1 : ℤ) ≤ (xw : ℤ) * r₅' 1 := by nlinarith only [hxw1, hr5'_1]
        have h2 : (0 : ℤ) ≤ Pw 1 := by positivity
        have h3 : (D.q : ℤ) < minMult3 (gUp g) 1 := by exact_mod_cast hq_lt
        have : (r₅' 1 : ℤ) < minMult3 (gUp g) 1 := by linarith only [hPw1_eq, h1, h2, h3]
        exact_mod_cast this
      have hr5'_2_lt : r₅' 2 < minMult3 (gUp g) 0 - (β₁ + 1) := by
        have h1 : (r₅' 2 : ℤ) ≤ (xw : ℤ) * r₅' 2 := by nlinarith only [hxw1, hr5'_2]
        have h2 : (0 : ℤ) ≤ Pw 0 := by positivity
        have hr52_le : r₅' 2 ≤ β₁ + D.p := by
          have : (r₅' 2 : ℤ) ≤ ((β₁ + D.p : ℕ) : ℤ) := by linarith only [hPw2_eq, h1, h2]
          exact_mod_cast this
        have hsub_m1 : minMult3 (gUp g) 0 - (β₁ + 1) + (β₁ + 1) = minMult3 (gUp g) 0 :=
          Nat.sub_add_cancel (by linarith only [hm1_bd, hsb, hb1, hsum, hK1])
        linarith only [hr52_le, hp_le, hsb, hm1_bd, hβ0, hK4, hK1, hsub_m1]
      have hm5_g'_eq : minMult3 (gUp g') 0 = minMult3 (gUp g) 2 := swap02_minMult_up0 g
      have hr5'_e : (ε₁ + 1) * g 5 = r₅' 1 * g 3 + r₅' 2 * g 1 := by
        have h := hr5'_rel.2; rw [hm5_g'_eq, hm5_eq] at h
        change (ε₁ + 1) * gSwap02 g 1 = r₅' 0 * gSwap02 g 1 + r₅' 1 * gSwap02 g 3 + r₅' 2 * gSwap02 g 5 at h
        rw [gSwap02_1, gSwap02_3, gSwap02_5, hr5'_rel.1, zero_mul, zero_add] at h
        exact h
      have hm3_le' : minMult3 (gUp g) 1 ≤ r₅' 1 := by
        apply minMult3_le (r := ![minMult3 (gUp g) 0 - (β₁ + 1) - r₅' 2, 0, 0]) hr5'_1 (by simp)
        change r₅' 1 * g 3 = (minMult3 (gUp g) 0 - (β₁ + 1) - r₅' 2) * g 1 + 0 * g 3 + 0 * g 5
        rw [hm3] at hm13
        have hsub : minMult3 (gUp g) 0 * g 1 =
            (minMult3 (gUp g) 0 - (β₁ + 1) - r₅' 2) * g 1 + (β₁ + 1) * g 1 + r₅' 2 * g 1 := by
          have h1 := Nat.sub_add_cancel (show r₅' 2 ≤ minMult3 (gUp g) 0 - (β₁ + 1) by linarith only [hr5'_2_lt])
          have h2 := Nat.sub_add_cancel (show β₁ + 1 ≤ minMult3 (gUp g) 0 by linarith only [hm1_bd, hsb, hb1, hsum, hK1])
          have : minMult3 (gUp g) 0 = (minMult3 (gUp g) 0 - (β₁ + 1) - r₅' 2) + (β₁ + 1) + r₅' 2 := by linarith only [h1, h2]
          conv_lhs => rw [this, add_mul, add_mul]
        linarith only [hm13, hhr3, hr5'_e, hsub]
      linarith only [hm3_le', hr5'_1_lt]
  · -- Non-CI case: `r 1 = ![β₁ + 1, 0, ε₁ + 1]`, `r 0 = r₁`, `r 2 = ![r₅' 2, r₅' 1, 0]`!
    have hr1_u : r₁ = r 0 := hr_uniq 0 r₁ hr1_rel
    have hr3_u : ![β₁ + 1, 0, ε₁ + 1] = r 1 := hr_uniq 1 _ hr3
    have hr5_rel_g : IsHerzogRel3 (gUp g) 2 ![r₅' 2, r₅' 1, 0] := by
      have hm5_g'_eq : minMult3 (gUp g') 0 = minMult3 (gUp g) 2 := swap02_minMult_up0 g
      refine ⟨by simp, ?_⟩
      have h := hr5'_rel.2; rw [hm5_g'_eq] at h
      change minMult3 (gUp g) 2 * gSwap02 g 1 = r₅' 0 * gSwap02 g 1 + r₅' 1 * gSwap02 g 3 + r₅' 2 * gSwap02 g 5 at h
      rw [gSwap02_1, gSwap02_3, gSwap02_5, hr5'_rel.1, zero_mul, zero_add] at h
      change minMult3 (gUp g) 2 * g 5 = r₅' 2 * g 1 + r₅' 1 * g 3 + 0 * g 5
      linarith only [h]
    have hr5_u : ![r₅' 2, r₅' 1, 0] = r 2 := hr_uniq 2 _ hr5_rel_g
    have hsum0 := hv_sum 0; have hsum2 := hv_sum 2
    simp only [herzogVec3, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] at hsum0 hsum2
    have hr1_0_eq : r 1 0 = β₁ + 1 := by rw [← hr3_u]; simp
    have hr1_2_eq : r 1 2 = ε₁ + 1 := by rw [← hr3_u]; simp
    have hr0_2_eq : r 0 2 = r₁ 2 := by rw [hr1_u]
    have hr2_0_eq : r 2 0 = r₅' 2 := by rw [← hr5_u]; simp
    have hm1_sum : minMult3 (gUp g) 0 = (β₁ + 1) + r₅' 2 := by
      rw [hr1_0_eq, hr2_0_eq] at hsum0
      have : ((minMult3 (gUp g) 0 : ℕ) : ℤ) = (((β₁ + 1) + r₅' 2 : ℕ) : ℤ) := by push_cast at hsum0 ⊢; linarith only [hsum0]
      exact_mod_cast this
    have hm5_sum : minMult3 (gUp g) 2 = r₁ 2 + (ε₁ + 1) := by
      rw [hr0_2_eq, hr1_2_eq] at hsum2
      have : ((minMult3 (gUp g) 2 : ℕ) : ℤ) = ((r₁ 2 + (ε₁ + 1) : ℕ) : ℤ) := by push_cast at hsum2 ⊢; linarith only [hsum2]
      exact_mod_cast this
    have hPu2_eq := hPu_eq 2; have hPw2_eq := hPw_eq 2
    simp only [herzogVec3, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hPu2_eq hPw2_eq
    have hr12_le : r₁ 2 ≤ ε₁ + D.s := by
      have h1 : (r₁ 2 : ℤ) ≤ (xu : ℤ) * r₁ 2 := by nlinarith only [hxu1, hr1_2]
      have h2 : (0 : ℤ) ≤ Pu 2 := by positivity
      have : (r₁ 2 : ℤ) ≤ ((ε₁ + D.s : ℕ) : ℤ) := by linarith only [hPu2_eq, h1, h2]
      exact_mod_cast this
    have hr52_le : r₅' 2 ≤ β₁ + D.p := by
      have h1 : (r₅' 2 : ℤ) ≤ (xw : ℤ) * r₅' 2 := by nlinarith only [hxw1, hr5'_2]
      have h2 : (0 : ℤ) ≤ Pw 0 := by positivity
      have : (r₅' 2 : ℤ) ≤ ((β₁ + D.p : ℕ) : ℤ) := by linarith only [hPw2_eq, h1, h2]
      exact_mod_cast this
    -- `m₅ = r₁ 2 + ε₁ + 1 ≥ d₁ + K` -> `β₁ ≤ ε₁ + 1`, and symmetrically `ε₁ ≤ β₁ + 1`!
    have hβ_le : β₁ ≤ ε₁ + 1 := by linarith only [hm5_sum, hm5_bd, hsd, hr12_le, hs_le, hsum, hK1]
    have hε_le : ε₁ ≤ β₁ + 1 := by linarith only [hm1_sum, hm1_bd, hsb, hr52_le, hp_le, hsum, hK1]
    -- Even `K` -> `β₁ = ε₁`, contradicting `gcd(β₁ + 1, ε₁ + 1) = 1`!
    have hne_eq : β₁ ≠ ε₁ := by
      intro heq; rw [heq, Nat.gcd_self] at hgcd; linarith only [hgcd, hsum, hK4, heq]
    -- Odd `K ≥ 5`: either `β₁ = ε₁ + 1` (forces `m₅ = dK + 1`) or `ε₁ = β₁ + 1` (forces `m₁ = bK + 1`)!
    rcases (show β₁ = ε₁ + 1 ∨ ε₁ = β₁ + 1 by omega) with hβε1 | hεβ1
    · -- `m₅ = dK + 1`, substitute `(dK + 1) g 5 = r₅ 0 g 1 + r₅ 1 g 3` (`r₅ 1 ≥ 1`) into `h_{K+1}` -> `hK - g 2 ∈ H`!
      have hm5_eq : minMult3 (gUp g) 2 = dK + 1 := by
        linarith only [hm5_sum, hm5_bd, hsd, hr12_le, hs_le, hsum, hK1, hβε1]
      have hK1_2 : (cK - 1) * g 4 + (dK + 1) * g 5 = h₁ + K * δ := by
        have e2 : cK * g 4 + dK * g 5 = h₁ + (K - 1) * δ := hrepK_2.2.2
        have hc' : cK * g 4 = (cK - 1) * g 4 + g 4 := by
          have : cK = (cK - 1) + 1 := (Nat.sub_add_cancel hcK).symm
          conv_lhs => rw [this, add_mul, one_mul]
        have hKs : (K - 1) * δ + δ = K * δ := by
          conv_rhs => rw [← hK1, add_mul, one_mul]
        have hs2n : g 5 = g 4 + δ := hS.step 2; linarith only [e2, hc', hs2n, hKs]
      have h5e : (dK + 1) * g 5 = r₅' 2 * g 1 + r₅' 1 * g 3 := by
        have h := hr5_rel_g.2; rw [hm5_eq] at h; unfold dot3 gUp at h
        simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
      apply hK_no2
      refine ⟨r₅' 2 * g 1 + (r₅' 1 - 1) * g 3 + (cK - 1) * g 4,
        by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 (r₅' 2) 0 (r₅' 1 - 1) (cK - 1) 0, ?_⟩
      have hr' : r₅' 1 * g 3 = (r₅' 1 - 1) * g 3 + g 3 := by
        have : r₅' 1 = (r₅' 1 - 1) + 1 := (Nat.sub_add_cancel hr5'_1).symm
        conv_lhs => rw [this, add_mul, one_mul]
      have hs1n : g 3 = g 2 + δ := hS.step 1
      have hKs : (K - 1) * δ + δ = K * δ := by
        conv_rhs => rw [← hK1, add_mul, one_mul]
      have hnat : r₅' 2 * g 1 + (r₅' 1 - 1) * g 3 + (cK - 1) * g 4 + g 2 = h₁ + (K - 1) * δ := by
        linarith only [hK1_2, h5e, hr', hs1n, hKs]
      have hz : ((r₅' 2 * g 1 + (r₅' 1 - 1) * g 3 + (cK - 1) * g 4 + g 2 : ℕ) : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by
        exact_mod_cast hnat
      push_cast at hz ⊢; linarith only [hz]
    · -- `ε₁ = β₁ + 1`: `m₁ = bK + 1`, substitute `(bK + 1) g 1 = r₁ 1 g 3 + r₁ 2 g 5` (`r₁ 1 ≥ 1`) into `h_{K+1}` -> `hK - g 2 ∈ H`!
      have hm1_eq : minMult3 (gUp g) 0 = bK + 1 := by
        linarith only [hm1_sum, hm1_bd, hsb, hr52_le, hp_le, hsum, hK1, hεβ1]
      have hK1_0 : (aK - 1) * g 0 + (bK + 1) * g 1 = h₁ + K * δ := by
        have e0 : aK * g 0 + bK * g 1 = h₁ + (K - 1) * δ := hrepK_0.2.2
        have ha' : aK * g 0 = (aK - 1) * g 0 + g 0 := by
          have : aK = (aK - 1) + 1 := (Nat.sub_add_cancel haK).symm
          conv_lhs => rw [this, add_mul, one_mul]
        have hKs : (K - 1) * δ + δ = K * δ := by
          conv_rhs => rw [← hK1, add_mul, one_mul]
        have hs0n : g 1 = g 0 + δ := hS.step 0; linarith only [e0, ha', hs0n, hKs]
      have h1e : (bK + 1) * g 1 = r₁ 1 * g 3 + r₁ 2 * g 5 := by
        have h := hr1_rel.2; rw [hm1_eq] at h; unfold dot3 gUp at h
        simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hr1_rel.1] using h
      apply hK_no2
      refine ⟨(aK - 1) * g 0 + (r₁ 1 - 1) * g 3 + r₁ 2 * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (aK - 1) 0 0 (r₁ 1 - 1) 0 (r₁ 2), ?_⟩
      have hr' : r₁ 1 * g 3 = (r₁ 1 - 1) * g 3 + g 3 := by
        have : r₁ 1 = (r₁ 1 - 1) + 1 := (Nat.sub_add_cancel hr1_1).symm
        conv_lhs => rw [this, add_mul, one_mul]
      have hs1n : g 3 = g 2 + δ := hS.step 1
      have hKs : (K - 1) * δ + δ = K * δ := by
        conv_rhs => rw [← hK1, add_mul, one_mul]
      have hnat : (aK - 1) * g 0 + (r₁ 1 - 1) * g 3 + r₁ 2 * g 5 + g 2 = h₁ + (K - 1) * δ := by
        linarith only [hK1_0, h1e, hr', hs1n, hKs]
      have hz : (((aK - 1) * g 0 + (r₁ 1 - 1) * g 3 + r₁ 2 * g 5 + g 2 : ℕ) : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by
        exact_mod_cast hnat
      push_cast at hz ⊢; linarith only [hz]

set_option maxHeartbeats 800000 in
/-- DN mirror of `aa_interior_twosided_up`. -/
theorem aa_interior_twosided_dn {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K) (hK4 : 4 ≤ K)
    (hp : 1 ≤ D.p) (hs : 1 ≤ D.s) (hp' : 1 ≤ D.p') (hs' : 1 ≤ D.s')
    {a₁ b₁ c₁ d₁ aK bK cK dK β₁ ε₁ : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK)
    (hW1 : ((β₁ * g 1 + ε₁ * g 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ))
    (hsum : β₁ + ε₁ = K)
    (hgcd : Nat.gcd (β₁ + 1) (ε₁ + 1) = 1)
    (hm2' : minMult3 (gDn g) 1 = K + 2)
    (hr2' : IsHerzogRel3 (gDn g) 1 ![β₁ + 1, 0, ε₁ + 1])
    (hu_ex : ∃ Qstar ∈ Z_DN g (F + δ), β₁ + D.p' < Qstar 0)
    (hw_ex : ∃ Qstar ∈ Z_DN g (F + δ), ε₁ + D.s' < Qstar 2) : False := by
  have hK2 := D.hK
  have hcont := D.hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  obtain ⟨_, _, _, _, _, _, h1_no3, _⟩ := B0145_spec' hS hh1
  obtain ⟨ha1, hb1⟩ := (B0145_rep_pos' hS hh1).1 a₁ b₁ hrep1_0
  obtain ⟨hc1, hd1⟩ := (B0145_rep_pos' hS hh1).2 c₁ d₁ hrep1_2
  obtain ⟨haK, hbK⟩ := (B0145_rep_pos' hS hhK).1 aK bK hrepK_0
  obtain ⟨hcK, hdK⟩ := (B0145_rep_pos' hS hhK).2 cK dK hrepK_2
  obtain ⟨hsa, hsb, hsc, hsd⟩ := walk_shift_ends hS hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨_, hq'_lt, _, _, hp'_le, hs'_le⟩ := aa_basic_bounds hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨x₁, γ₁, η₁, hx1, hrepX1⟩ := (B0145_reps' hS hh1).2.2
  obtain ⟨xK, γK, ηK, hxK, hrepXK⟩ := (B0145_reps' hS hhK).2.2
  have h61 := lemma_6_1_6axis_proved hS D.hK hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK
  have hm0'_bd : a₁ + 1 ≤ minMult3 (gDn g) 0 := h61.2.1.2.2.1
  have hm4'_bd : c₁ + 1 ≤ minMult3 (gDn g) 2 := h61.2.1.2.2.2.1
  obtain ⟨Qu, hQuZ, hQu_gt⟩ := hu_ex
  obtain ⟨hQu1, hQu2, xu, r₀, hxu1, hr0_rel, hr0_1, hr0_2, hQu_eq⟩ :=
    aa_dn_exceeding_corner hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2 hW1 hsum hQuZ hQu_gt
  let g' := gSwap02 g
  have hS' : SixConstantStep H g' F δ := sixConstantStep_swap02 hS
  let D' := aa_swap02 hS D
  have hrep1_0' : IsUnwrappedRep6 g' 0 h₁ c₁ d₁ := swap02_rep0 hrep1_2
  have hrep1_2' : IsUnwrappedRep6 g' 2 h₁ a₁ b₁ := swap02_rep2 hrep1_0
  have hrepK_0' : IsUnwrappedRep6 g' 0 (h₁ + (K - 1) * δ) cK dK := swap02_rep0 hrepK_2
  have hrepK_2' : IsUnwrappedRep6 g' 2 (h₁ + (K - 1) * δ) aK bK := swap02_rep2 hrepK_0
  have hW1' : ((ε₁ * g' 1 + β₁ * g' 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g' 3 : ℤ) := by
    dsimp only [g']; rw [gSwap02_1, gSwap02_5, gSwap02_3]; push_cast at hW1 ⊢; linarith only [hW1]
  obtain ⟨Qw, hQwZ, hQw_gt⟩ := hw_ex
  have hQw' : ![Qw 2, Qw 1, Qw 0] ∈ Z_DN g' (F + δ) := swap02_ZDN hQwZ
  have hDp'' : D'.p' = D.s' := rfl
  have hDq'' : D'.q' = D.q' := rfl
  have hDs'' : D'.s' = D.p' := rfl
  obtain ⟨_, _, xw, r₄', hxw1, hr4'_rel, hr4'_1, hr4'_2, hQw_eq⟩ :=
    aa_dn_exceeding_corner hS' D' hrep1_0' hrep1_2' hrepK_0' hrepK_2' hW1' (by omega) hQw' (by simp [hDp'']; omega)
  rw [hDp'', hDq'', hDs''] at hQw_eq
  have hm4_g'_eq : minMult3 (gDn g') 0 = minMult3 (gDn g) 2 := swap02_minMult_dn0 g
  clear hrep1_0' hrep1_2' hrepK_0' hrepK_2' hW1' hQw' hDp'' hDq'' hDs''
  rcases herzog_three_gen_proved (gDn g) (gDn_pos hS) (gDn_min hS) with
    ⟨_, i, j, k, rk, hij, hik, hjk, hci_eq, hrk, _⟩ |
    ⟨_, r, hr_spec, hr_pos, hr_uniq, hv_sum, _⟩
  · -- CI case impossible (exact mirror of UP CI kill)
    have hhr2 : (K + 2) * g 2 = (β₁ + 1) * g 0 + (ε₁ + 1) * g 4 := by
      have h := hr2'.2; rw [hm2'] at h; unfold dot3 gDn at h
      simpa [Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · have hm24 : minMult3 (gDn g) 1 * g 2 = minMult3 (gDn g) 2 * g 4 := by
        have hij_c : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by fin_cases i <;> fin_cases j <;> simp at hij hik hjk ⊢
        rcases hij_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [gDn] using hci_eq
        · simpa [gDn] using hci_eq.symm
      have hm0_le : minMult3 (gDn g) 0 ≤ β₁ + 1 := by
        apply minMult3_le (r := ![0, 0, minMult3 (gDn g) 2 - (ε₁ + 1)]) (by omega) (by simp)
        change (β₁ + 1) * g 0 = 0 * g 0 + 0 * g 2 + (minMult3 (gDn g) 2 - (ε₁ + 1)) * g 4
        have hsub : minMult3 (gDn g) 2 * g 4 = (minMult3 (gDn g) 2 - (ε₁ + 1)) * g 4 + (ε₁ + 1) * g 4 := by
          have : minMult3 (gDn g) 2 = (minMult3 (gDn g) 2 - (ε₁ + 1)) + (ε₁ + 1) :=
            (Nat.sub_add_cancel (by have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by linarith only [hK4]); linarith only [hm4'_bd, hsc, hcK, hsum, hK1])).symm
          conv_lhs => rw [this, add_mul]
        rw [hm2'] at hm24; linarith only [hm24, hhr2, hsub]
      have hε0 : ε₁ = 0 := by omega
      have hm0_eq : minMult3 (gDn g) 0 = β₁ + 1 := by omega
      have hQu1_eq := hQu_eq 1; have hQu2_eq := hQu_eq 2
      simp only [herzogVec3, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hQu1_eq hQu2_eq
      have hr0_1_lt : r₀ 1 < minMult3 (gDn g) 1 := by
        have : (r₀ 1 : ℤ) ≤ (xu : ℤ) * r₀ 1 := by nlinarith only [hxu1, hr0_1]
        omega
      have hr0_2_lt : r₀ 2 < minMult3 (gDn g) 2 - (ε₁ + 1) := by
        have : (r₀ 2 : ℤ) ≤ (xu : ℤ) * r₀ 2 := by nlinarith only [hxu1, hr0_2]
        omega
      have hm2_le' : minMult3 (gDn g) 1 ≤ r₀ 1 := by
        apply minMult3_le (r := ![0, 0, minMult3 (gDn g) 2 - (ε₁ + 1) - r₀ 2]) hr0_1 (by simp)
        change r₀ 1 * g 2 = 0 * g 0 + 0 * g 2 + (minMult3 (gDn g) 2 - (ε₁ + 1) - r₀ 2) * g 4
        have hr0_e := hr0_rel.2
        change minMult3 (gDn g) 0 * g 0 = r₀ 0 * g 0 + r₀ 1 * g 2 + r₀ 2 * g 4 at hr0_e
        simp only [hr0_rel.1, zero_mul, zero_add] at hr0_e
        rw [hm0_eq] at hr0_e; rw [hm2'] at hm24
        have hsub : minMult3 (gDn g) 2 * g 4 =
            (minMult3 (gDn g) 2 - (ε₁ + 1) - r₀ 2) * g 4 + (ε₁ + 1) * g 4 + r₀ 2 * g 4 := by
          have : minMult3 (gDn g) 2 = (minMult3 (gDn g) 2 - (ε₁ + 1) - r₀ 2) + (ε₁ + 1) + r₀ 2 := by omega
          conv_lhs => rw [this, add_mul, add_mul]
        omega
      omega
    · have hm04 : minMult3 (gDn g) 0 * g 0 = minMult3 (gDn g) 2 * g 4 := by
        have hij_c : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by fin_cases i <;> fin_cases j <;> simp at hij hik hjk ⊢
        rcases hij_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [gDn] using hci_eq
        · simpa [gDn] using hci_eq.symm
      have hr0_e := hr0_rel.2
      change minMult3 (gDn g) 0 * g 0 = r₀ 0 * g 0 + r₀ 1 * g 2 + r₀ 2 * g 4 at hr0_e
      simp only [hr0_rel.1, zero_mul, zero_add] at hr0_e
      have hQu1_eq := hQu_eq 1; have hQu2_eq := hQu_eq 2
      simp only [herzogVec3, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hQu1_eq hQu2_eq
      have hr0_1_lt : r₀ 1 < minMult3 (gDn g) 1 := by
        have : (r₀ 1 : ℤ) ≤ (xu : ℤ) * r₀ 1 := by nlinarith only [hxu1, hr0_1]
        omega
      have hr0_2_lt : r₀ 2 < minMult3 (gDn g) 2 := by
        have hpos2 : 0 < r₀ 1 * g 2 := Nat.mul_pos hr0_1 (hS.gen_pos 2)
        have hlt : r₀ 2 * g 4 < minMult3 (gDn g) 2 * g 4 := by linarith only [hm04, hr0_e, hpos2]
        exact Nat.lt_of_mul_lt_mul_right hlt
      have hm2_le' : minMult3 (gDn g) 1 ≤ r₀ 1 := by
        apply minMult3_le (r := ![0, 0, minMult3 (gDn g) 2 - r₀ 2]) hr0_1 (by simp)
        change r₀ 1 * g 2 = 0 * g 0 + 0 * g 2 + (minMult3 (gDn g) 2 - r₀ 2) * g 4
        have hsub : minMult3 (gDn g) 2 * g 4 = (minMult3 (gDn g) 2 - r₀ 2) * g 4 + r₀ 2 * g 4 := by
          have : minMult3 (gDn g) 2 = (minMult3 (gDn g) 2 - r₀ 2) + r₀ 2 := (Nat.sub_add_cancel (by omega)).symm
          conv_lhs => rw [this, add_mul]
        omega
      omega
    · have hm02 : minMult3 (gDn g) 0 * g 0 = minMult3 (gDn g) 1 * g 2 := by
        have hij_c : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by fin_cases i <;> fin_cases j <;> simp at hij hik hjk ⊢
        rcases hij_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [gDn] using hci_eq
        · simpa [gDn] using hci_eq.symm
      have hm4_le : minMult3 (gDn g) 2 ≤ ε₁ + 1 := by
        apply minMult3_le (r := ![minMult3 (gDn g) 0 - (β₁ + 1), 0, 0]) (by omega) (by simp)
        change (ε₁ + 1) * g 4 = (minMult3 (gDn g) 0 - (β₁ + 1)) * g 0 + 0 * g 2 + 0 * g 4
        have hsub : minMult3 (gDn g) 0 * g 0 = (minMult3 (gDn g) 0 - (β₁ + 1)) * g 0 + (β₁ + 1) * g 0 := by
          have : minMult3 (gDn g) 0 = (minMult3 (gDn g) 0 - (β₁ + 1)) + (β₁ + 1) := by omega
          conv_lhs => rw [this, add_mul]
        rw [hm2'] at hm02; omega
      have hβ0 : β₁ = 0 := by omega
      have hm4_eq : minMult3 (gDn g) 2 = ε₁ + 1 := by omega
      have hQw1_eq := hQw_eq 1; have hQw2_eq := hQw_eq 2
      simp only [herzogVec3, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hQw1_eq hQw2_eq
      have hr4'_1_lt : r₄' 1 < minMult3 (gDn g) 1 := by
        have : (r₄' 1 : ℤ) ≤ (xw : ℤ) * r₄' 1 := by nlinarith only [hxw1, hr4'_1]
        omega
      have hr4'_2_lt : r₄' 2 < minMult3 (gDn g) 0 - (β₁ + 1) := by
        have : (r₄' 2 : ℤ) ≤ (xw : ℤ) * r₄' 2 := by nlinarith only [hxw1, hr4'_2]
        omega
      have hr4'_e : (ε₁ + 1) * g 4 = r₄' 1 * g 2 + r₄' 2 * g 0 := by
        have h := hr4'_rel.2; rw [hm4_g'_eq, hm4_eq] at h
        change (ε₁ + 1) * gSwap02 g 0 = r₄' 0 * gSwap02 g 0 + r₄' 1 * gSwap02 g 2 + r₄' 2 * gSwap02 g 4 at h
        rw [gSwap02_0, gSwap02_2, gSwap02_4, hr4'_rel.1, zero_mul, zero_add] at h
        exact h
      have hm2_le' : minMult3 (gDn g) 1 ≤ r₄' 1 := by
        apply minMult3_le (r := ![minMult3 (gDn g) 0 - (β₁ + 1) - r₄' 2, 0, 0]) hr4'_1 (by simp)
        change r₄' 1 * g 2 = (minMult3 (gDn g) 0 - (β₁ + 1) - r₄' 2) * g 0 + 0 * g 2 + 0 * g 4
        rw [hm2'] at hm02
        have hsub : minMult3 (gDn g) 0 * g 0 =
            (minMult3 (gDn g) 0 - (β₁ + 1) - r₄' 2) * g 0 + (β₁ + 1) * g 0 + r₄' 2 * g 0 := by
          have : minMult3 (gDn g) 0 = (minMult3 (gDn g) 0 - (β₁ + 1) - r₄' 2) + (β₁ + 1) + r₄' 2 := by omega
          conv_lhs => rw [this, add_mul, add_mul]
        linarith only [hm02, hhr2, hr4'_e, hsub]
      omega
  · -- Non-CI DN case
    have hr0_u : r₀ = r 0 := hr_uniq 0 r₀ hr0_rel
    have hr2_u : ![β₁ + 1, 0, ε₁ + 1] = r 1 := hr_uniq 1 _ hr2'
    have hr4_rel_g : IsHerzogRel3 (gDn g) 2 ![r₄' 2, r₄' 1, 0] := by
      refine ⟨by simp, ?_⟩
      have h := hr4'_rel.2; rw [hm4_g'_eq] at h
      change minMult3 (gDn g) 2 * gSwap02 g 0 = r₄' 0 * gSwap02 g 0 + r₄' 1 * gSwap02 g 2 + r₄' 2 * gSwap02 g 4 at h
      rw [gSwap02_0, gSwap02_2, gSwap02_4, hr4'_rel.1, zero_mul, zero_add] at h
      change minMult3 (gDn g) 2 * g 4 = r₄' 2 * g 0 + r₄' 1 * g 2 + 0 * g 4
      linarith only [h]
    have hr4_u : ![r₄' 2, r₄' 1, 0] = r 2 := hr_uniq 2 _ hr4_rel_g
    have hsum0 := hv_sum 0; have hsum2 := hv_sum 2
    simp only [herzogVec3, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] at hsum0 hsum2
    have hr1_0_eq : r 1 0 = β₁ + 1 := by rw [← hr2_u]; simp
    have hr1_2_eq : r 1 2 = ε₁ + 1 := by rw [← hr2_u]; simp
    have hr0_2_eq : r 0 2 = r₀ 2 := by rw [hr0_u]
    have hr2_0_eq : r 2 0 = r₄' 2 := by rw [← hr4_u]; simp
    have hQu2_eq := hQu_eq 2; have hQw2_eq := hQw_eq 2
    simp only [herzogVec3, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hQu2_eq hQw2_eq
    have hr02_le : r₀ 2 ≤ ε₁ + D.s' - Qu 2 := by
      have : (r₀ 2 : ℤ) ≤ (xu : ℤ) * r₀ 2 := by nlinarith only [hxu1, hr0_2]
      omega
    have hr42_le : r₄' 2 ≤ β₁ + D.p' - Qw 0 := by
      have : (r₄' 2 : ℤ) ≤ (xw : ℤ) * r₄' 2 := by nlinarith only [hxw1, hr4'_2]
      omega
    have hne_eq : β₁ ≠ ε₁ := by intro heq; rw [heq, Nat.gcd_self] at hgcd; omega
    rcases (show β₁ = ε₁ + 1 ∨ ε₁ = β₁ + 1 by omega) with hβε1 | hεβ1
    · have hm4_eq : minMult3 (gDn g) 2 = c₁ + 1 := by omega
      have h4e : (c₁ + 1) * g 4 = r₄' 2 * g 0 + r₄' 1 * g 2 := by
        have h := hr4_rel_g.2; rw [hm4_eq] at h; unfold dot3 gDn at h
        simpa [Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
      apply h1_no3
      refine ⟨r₄' 2 * g 0 + (r₄' 1 - 1) * g 2 + (d₁ - 1) * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (r₄' 2) 0 (r₄' 1 - 1) 0 0 (d₁ - 1), ?_⟩
      have e12 : c₁ * g 4 + d₁ * g 5 = h₁ := hrep1_2.2.2
      have hr' : r₄' 1 * g 2 = (r₄' 1 - 1) * g 2 + g 2 := by
        have : r₄' 1 = (r₄' 1 - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hd' : d₁ * g 5 = (d₁ - 1) * g 5 + g 5 := by
        have : d₁ = (d₁ - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hc' : (c₁ + 1) * g 4 = c₁ * g 4 + g 4 := by ring
      have hs1n : g 3 = g 2 + δ := hS.step 1
      have hs2n : g 5 = g 4 + δ := hS.step 2
      omega
    · have hm0_eq : minMult3 (gDn g) 0 = a₁ + 1 := by omega
      have h0e : (a₁ + 1) * g 0 = r₀ 1 * g 2 + r₀ 2 * g 4 := by
        have h := hr0_rel.2; rw [hm0_eq] at h; unfold dot3 gDn at h
        simpa [Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hr0_rel.1] using h
      apply h1_no3
      refine ⟨(b₁ - 1) * g 1 + (r₀ 1 - 1) * g 2 + r₀ 2 * g 4,
        by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 (b₁ - 1) (r₀ 1 - 1) 0 (r₀ 2) 0, ?_⟩
      have e10 : a₁ * g 0 + b₁ * g 1 = h₁ := hrep1_0.2.2
      have hr' : r₀ 1 * g 2 = (r₀ 1 - 1) * g 2 + g 2 := by
        have : r₀ 1 = (r₀ 1 - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hb' : b₁ * g 1 = (b₁ - 1) * g 1 + g 1 := by
        have : b₁ = (b₁ - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have ha' : (a₁ + 1) * g 0 = a₁ * g 0 + g 0 := by ring
      have hs0n : g 1 = g 0 + δ := hS.step 0
      have hs1n : g 3 = g 2 + δ := hS.step 1
      omega

set_option maxHeartbeats 800000 in
/-- Helper for Proposition 7.2 Case 2: simultaneous same-axis (`u`-axis) exceeding corners
when `p, s, p', s' ≥ 1` and `4 ≤ K`. -/
theorem aa_interior_sameaxis_u {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K) (hK4 : 4 ≤ K)
    (hp : 1 ≤ D.p) (hs : 1 ≤ D.s) (hp' : 1 ≤ D.p') (hs' : 1 ≤ D.s')
    {a₁ b₁ c₁ d₁ aK bK cK dK β₁ ε₁ : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK)
    (hW1 : ((β₁ * g 1 + ε₁ * g 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ))
    (hWK : ((β₁ * g 0 + ε₁ * g 4 : ℕ) : ℤ) = F - ((h₁ + (K - 1) * δ : ℕ) : ℤ) + (g 2 : ℤ))
    (hsum : β₁ + ε₁ = K) (hβle2 : β₁ ≤ 2) (hεge3 : 3 ≤ ε₁)
    (hm3 : minMult3 (gUp g) 1 = K + 2) (hr3 : IsHerzogRel3 (gUp g) 1 ![β₁ + 1, 0, ε₁ + 1])
    (hm2' : minMult3 (gDn g) 1 = K + 2) (hr2' : IsHerzogRel3 (gDn g) 1 ![β₁ + 1, 0, ε₁ + 1])
    (hu_up : ∃ Pu ∈ Z_UP g (F - δ), β₁ + D.p < Pu 0)
    (hu_dn : ∃ Qu ∈ Z_DN g (F + δ), β₁ + D.p' < Qu 0) : False := by
  have hK2 := D.hK
  have hcont := D.hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  obtain ⟨_, _, _, _, _, _, h1_no3, _⟩ := B0145_spec' hS hh1
  obtain ⟨_, _, _, _, _, hK_no2, _, _⟩ := B0145_spec' hS hhK
  obtain ⟨ha1, hb1⟩ := (B0145_rep_pos' hS hh1).1 a₁ b₁ hrep1_0
  obtain ⟨hc1, hd1⟩ := (B0145_rep_pos' hS hh1).2 c₁ d₁ hrep1_2
  obtain ⟨haK, hbK⟩ := (B0145_rep_pos' hS hhK).1 aK bK hrepK_0
  obtain ⟨hcK, hdK⟩ := (B0145_rep_pos' hS hhK).2 cK dK hrepK_2
  obtain ⟨hsa, hsb, hsc, hsd⟩ := walk_shift_ends hS hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨hq_lt, hq'_lt, hp_le, hs_le, hp'_le, hs'_le⟩ :=
    aa_basic_bounds hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨x₁, γ₁, η₁, hx1, hrepX1⟩ := (B0145_reps' hS hh1).2.2
  obtain ⟨xK, γK, ηK, hxK, hrepXK⟩ := (B0145_reps' hS hhK).2.2
  have h61 := lemma_6_1_6axis_proved hS D.hK hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK
  have hm1_bd : bK + 1 ≤ minMult3 (gUp g) 0 := h61.2.1.1
  have hm5_bd : dK + 1 ≤ minMult3 (gUp g) 2 := h61.2.1.2.1
  have hm0'_bd : a₁ + 1 ≤ minMult3 (gDn g) 0 := h61.2.1.2.2.1
  have hm4'_bd : c₁ + 1 ≤ minMult3 (gDn g) 2 := h61.2.1.2.2.2.1
  clear h61 hrepX1 hrepXK hx1 hxK x₁ γ₁ η₁ xK γK ηK
  obtain ⟨β₀, ε₀, _, _, _, huniq10, _, hP2, hP2', _, _, _, _, _, _, _, _, _, _, _, _, hexceed_u⟩ :=
    lemma_7_1_aa_setup_proved hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  have hβε : β₁ = β₀ ∧ ε₁ = ε₀ := by
    have h1 := huniq10 ![0, β₁, 0, 0, 0, ε₁] (by unfold weightedDegree; rw [Fin.sum_univ_six]; simpa using hW1)
    exact ⟨by have t := h1.2.1; simp at t; exact t, by have t := h1.2.2.2.2.2; simp at t; exact t⟩
  rcases hβε with ⟨rfl, rfl⟩
  obtain ⟨Pu, hPuZ, hPu_gt⟩ := hu_up
  obtain ⟨_, _, xu, r₁, hxu1, hr1_rel, hr1_1, hr1_2, hPu_eq⟩ := hexceed_u Pu hPuZ hPu_gt
  obtain ⟨Qu, hQuZ, hQu_gt⟩ := hu_dn
  obtain ⟨_, _, x'u, r'₀, hx'u1, hr'0_rel, hr'0_1, hr'0_2, hQu_eq⟩ :=
    aa_dn_exceeding_corner hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2 hW1 hsum hQuZ hQu_gt
  clear huniq10 hexceed_u
  -- Extract bounds from `hPu_eq` and `hQu_eq`
  have hPu0_ge : minMult3 (gUp g) 0 ≤ Pu 0 := by
    have h0 := hPu_eq 0; simp only [herzogVec3, ↓reduceIte, Matrix.cons_val_zero] at h0
    have : (minMult3 (gUp g) 0 : ℤ) ≤ (xu : ℤ) * minMult3 (gUp g) 0 := by nlinarith only [hxu1, hm1_bd]
    linarith
  have hQu0_ge : minMult3 (gDn g) 0 ≤ Qu 0 := by
    have h0 := hQu_eq 0; simp only [herzogVec3, ↓reduceIte, Matrix.cons_val_zero] at h0
    have : (minMult3 (gDn g) 0 : ℤ) ≤ (x'u : ℤ) * minMult3 (gDn g) 0 := by nlinarith only [hx'u1, hm0'_bd]
    linarith
  have hr1_1_le : r₁ 1 ≤ D.q := by
    have h1 := hPu_eq 1; simp only [herzogVec3, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] at h1
    have : (r₁ 1 : ℤ) ≤ (xu : ℤ) * r₁ 1 := by nlinarith only [hxu1, hr1_1]
    omega
  have hr1_2_le : r₁ 2 ≤ ε₁ + D.s := by
    have h2 := hPu_eq 2; simp only [herzogVec3, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
    have : (r₁ 2 : ℤ) ≤ (xu : ℤ) * r₁ 2 := by nlinarith only [hxu1, hr1_2]
    omega
  have hr'0_1_le : r'₀ 1 ≤ D.q' := by
    have h1 := hQu_eq 1; simp only [herzogVec3, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] at h1
    have : (r'₀ 1 : ℤ) ≤ (x'u : ℤ) * r'₀ 1 := by nlinarith only [hx'u1, hr'0_1]
    omega
  have hr'0_2_le : r'₀ 2 ≤ ε₁ + D.s' := by
    have h2 := hQu_eq 2; simp only [herzogVec3, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
    have : (r'₀ 2 : ℤ) ≤ (x'u : ℤ) * r'₀ 2 := by nlinarith only [hx'u1, hr'0_2]
    omega
  have hr1_eq : minMult3 (gUp g) 0 * g 1 = r₁ 1 * g 3 + r₁ 2 * g 5 := by
    have h := hr1_rel.2
    change minMult3 (gUp g) 0 * g 1 = r₁ 0 * g 1 + r₁ 1 * g 3 + r₁ 2 * g 5 at h
    rw [hr1_rel.1, zero_mul, zero_add] at h; exact h
  have hr'0_eq : minMult3 (gDn g) 0 * g 0 = r'₀ 1 * g 2 + r'₀ 2 * g 4 := by
    have h := hr'0_rel.2
    change minMult3 (gDn g) 0 * g 0 = r'₀ 0 * g 0 + r'₀ 1 * g 2 + r'₀ 2 * g 4 at h
    rw [hr'0_rel.1, zero_mul, zero_add] at h; exact h
  have hhr3 : (K + 2) * g 3 = (β₁ + 1) * g 1 + (ε₁ + 1) * g 5 := by
    have h := hr3.2; rw [hm3] at h; unfold dot3 gUp at h
    simpa [Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
  have hhr2 : (K + 2) * g 2 = (β₁ + 1) * g 0 + (ε₁ + 1) * g 4 := by
    have h := hr2'.2; rw [hm2'] at h; unfold dot3 gDn at h
    simpa [Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
  have hs0 : g 1 = g 0 + δ := hS.step 0
  have hs1 : g 3 = g 2 + δ := hS.step 1
  have hs2 : g 5 = g 4 + δ := hS.step 2
  have hg0_ne_g2 : g 0 ≠ g 2 := fun h => absurd (hS.injective h) (by decide)
  -- Case split on `g 2 < g 0` (`D_g < 0`) vs `g 0 < g 2` (`D_g > 0`)!
  rcases Nat.lt_or_gt_of_ne hg0_ne_g2 with hg02 | hg20
  · -- `g 0 < g 2` (`D_g > 0`): forces `g 0 < g 2 < g 4` and `g 1 < g 3 < g 5`!
    have hg24 : g 2 < g 4 := by
      have h1 : (β₁ + 1) * g 0 + (ε₁ + 1) * g 4 = (β₁ + 1) * g 2 + (ε₁ + 1) * g 2 := by
        have : K + 2 = (β₁ + 1) + (ε₁ + 1) := by omega
        rw [this, add_mul] at hhr2; linarith only [hhr2]
      have h2 : (β₁ + 1) * g 0 < (β₁ + 1) * g 2 := Nat.mul_lt_mul_of_pos_left hg02 (by omega)
      have h3 : (ε₁ + 1) * g 2 < (ε₁ + 1) * g 4 := by omega
      exact Nat.lt_of_mul_lt_mul_left h3
    have hr1_sum_lt : r₁ 1 + r₁ 2 < minMult3 (gUp g) 0 := by
      have h1 : r₁ 1 * g 1 < r₁ 1 * g 3 := Nat.mul_lt_mul_of_pos_left (by omega) hr1_1
      have h2 : r₁ 2 * g 1 < r₁ 2 * g 5 := Nat.mul_lt_mul_of_pos_left (by omega) hr1_2
      have h3 : (r₁ 1 + r₁ 2) * g 1 < minMult3 (gUp g) 0 * g 1 := by rw [add_mul]; omega
      exact Nat.lt_of_mul_lt_mul_right h3
    have hr'0_sum_lt : r'₀ 1 + r'₀ 2 < minMult3 (gDn g) 0 := by
      have h1 : r'₀ 1 * g 0 < r'₀ 1 * g 2 := Nat.mul_lt_mul_of_pos_left hg02 hr'0_1
      have h2 : r'₀ 2 * g 0 < r'₀ 2 * g 4 := Nat.mul_lt_mul_of_pos_left (by omega) hr'0_2
      have h3 : (r'₀ 1 + r'₀ 2) * g 0 < minMult3 (gDn g) 0 * g 0 := by rw [add_mul]; omega
      exact Nat.lt_of_mul_lt_mul_right h3
    -- `![0, r₁ 1, r₁ 2] ∈ I_DN` and `![0, r'₀ 1, r'₀ 2] ∈ I_UP`!
    have hI_dn : ![0, r₁ 1, r₁ 2] ∈ I_DN H g δ := by
      refine ⟨(r₁ 1 + r₁ 2 + 1) * g 0 + (minMult3 (gUp g) 0 - (r₁ 1 + r₁ 2 + 1)) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
      simp only [W_DN, dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, zero_mul, zero_add]
      have _c : ((minMult3 (gUp g) 0 - (r₁ 1 + r₁ 2 + 1) : ℕ) : ℤ) = (minMult3 (gUp g) 0 : ℤ) - r₁ 1 - r₁ 2 - 1 := by omega
      have h1z : (minMult3 (gUp g) 0 : ℤ) * g 1 = r₁ 1 * g 3 + r₁ 2 * g 5 := by exact_mod_cast hr1_eq
      push_cast; rw [_c]; simp only [show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
        show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1, show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at h1z ⊢
      ring_nf at h1z ⊢; linarith only [h1z]
    have hI_up : ![0, r'₀ 1, r'₀ 2] ∈ I_UP H g δ := by
      refine ⟨(minMult3 (gDn g) 0 - (r'₀ 1 + r'₀ 2 + 1)) * g 0 + (r'₀ 1 + r'₀ 2 + 1) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
      simp only [W_UP, dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, zero_mul, zero_add]
      have _c : ((minMult3 (gDn g) 0 - (r'₀ 1 + r'₀ 2 + 1) : ℕ) : ℤ) = (minMult3 (gDn g) 0 : ℤ) - r'₀ 1 - r'₀ 2 - 1 := by omega
      have h0z : (minMult3 (gDn g) 0 : ℤ) * g 0 = r'₀ 1 * g 2 + r'₀ 2 * g 4 := by exact_mod_cast hr'0_eq
      push_cast; rw [_c]; simp only [show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
        show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1, show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at h0z ⊢
      ring_nf at h0z ⊢; linarith only [h0z]
    -- Avoiding `P'₂ ≥ ![0, r₁ 1, r₁ 2]` and `P₂ ≥ ![0, r'₀ 1, r'₀ 2]` splits into 2 cases:
    -- either `r₁ 2 < r'₀ 2` (`cK ≥ D.s' ≥ D.s + 1 ≥ 2`) or `r'₀ 2 < r₁ 2` (`d₁ ≥ D.s ≥ D.s' + 1 ≥ 2`)!
    have hnot_P2' : ¬ (r₁ 1 ≤ D.q' ∧ r₁ 2 ≤ ε₁ + D.s') := by
      rintro ⟨h1, h2⟩
      exact ((proposition_2_4_z3dual_proved hS).1.2 _).mp hI_dn
        ⟨_, hP2', fun i => by fin_cases i <;> simp <;> omega⟩
    have hnot_P2 : ¬ (r'₀ 1 ≤ D.q ∧ r'₀ 2 ≤ ε₁ + D.s) := by
      rintro ⟨h1, h2⟩
      exact ((proposition_2_4_z3dual_proved hS).1.1 _).mp hI_up
        ⟨_, hP2, fun i => by fin_cases i <;> simp <;> omega⟩
    have hcases_s : (r₁ 2 < r'₀ 2 ∧ 2 ≤ cK) ∨ (r'₀ 2 < r₁ 2 ∧ 2 ≤ d₁) := by omega
    -- Also check non-CI for `gUp g` and `gDn g` (or just get `r₅` with `m₅ = r₁ 2 + ε₁ + 1` and `r₅ 1 ≥ 1`!)
    -- Actually `m₅ g 5 = r₅ 0 g 1 + r₅ 1 g 3` with `r₅ 0 + r₅ 1 > m₅` (`g 5 = max`)!
    -- Even better: from `herzog_three_gen_proved` on `gUp g` (cannot be CI because `ε₁ ≥ 3` and `β₁ ≤ 2` + `r₁ 1, r₁ 2 ≥ 1`!):
    -- Let's check BOTH `r₅` (`m₅ = r₁ 2 + ε₁ + 1, r₅ 1 ≥ 1`) and `r'₄` (`m'₄ = r'₀ 2 + ε₁ + 1, r'₄ 1 ≥ 1`) directly!
    rcases hcases_s with ⟨_, hcK2⟩ | ⟨_, hd12⟩
    · -- Branch A (`2 ≤ cK`): get `r₅` with `r₅ 0 * g 1 + r₅ 1 * g 3 = m₅ * g 5`, `r₅ 1 ≥ 1`, `m₅ = r₁ 2 + ε₁ + 1`!
      have hr5_ex : ∃ r₅ : Fin 3 → ℕ, IsHerzogRel3 (gUp g) 2 r₅ ∧ 1 ≤ r₅ 1 ∧
          minMult3 (gUp g) 2 = r₁ 2 + ε₁ + 1 := by
        rcases herzog_three_gen_proved (gUp g) (gUp_pos hS) (gUp_min hS) with
          ⟨_, i, j, k, rk, hij, hik, hjk, hci_eq, _, _⟩ | ⟨_, r, hr_spec, hr_pos, hr_uniq, hv_sum, _⟩
        · exfalso
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
          · -- `m₃ g 3 = m₅ g 5` -> `(m₅ - (ε₁ + 1)) g 5 = (β₁ + 1) g 1`, forces `m₁ ≤ β₁ + 1 ≤ 3 < 5 ≤ bK + 1 ≤ m₁`!
            have hm35 : (K + 2) * g 3 = minMult3 (gUp g) 2 * g 5 := by
              rw [← hm3]
              have hij_c : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by fin_cases i <;> fin_cases j <;> simp at hij hik hjk ⊢
              rcases hij_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simpa [gUp] using hci_eq
              · simpa [gUp] using hci_eq.symm
            have hm1_le : minMult3 (gUp g) 0 ≤ β₁ + 1 := by
              apply minMult3_le (r := ![0, 0, minMult3 (gUp g) 2 - (ε₁ + 1)]) (by omega) (by simp)
              change (β₁ + 1) * g 1 = 0 * g 1 + 0 * g 3 + (minMult3 (gUp g) 2 - (ε₁ + 1)) * g 5
              have hsub : minMult3 (gUp g) 2 * g 5 = (minMult3 (gUp g) 2 - (ε₁ + 1)) * g 5 + (ε₁ + 1) * g 5 := by
                have : minMult3 (gUp g) 2 = (minMult3 (gUp g) 2 - (ε₁ + 1)) + (ε₁ + 1) :=
                  (Nat.sub_add_cancel (by have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by linarith only [hK4]); linarith only [hm5_bd, hsd, hd1, hsum, hK1])).symm
                conv_lhs => rw [this, add_mul]
              linarith only [hm35, hhr3, hsub]
            omega
          · -- `m₁ g 1 = m₅ g 5` -> `r₁ 1 g 3 = (m₅ - r₁ 2) g 5` contradicts `r₁ 1 < m₃`!
            have hm15 : minMult3 (gUp g) 0 * g 1 = minMult3 (gUp g) 2 * g 5 := by
              have hij_c : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by fin_cases i <;> fin_cases j <;> simp at hij hik hjk ⊢
              rcases hij_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simpa [gUp] using hci_eq
              · simpa [gUp] using hci_eq.symm
            have hm3_le' : minMult3 (gUp g) 1 ≤ r₁ 1 := by
              apply minMult3_le (r := ![0, 0, minMult3 (gUp g) 2 - r₁ 2]) hr1_1 (by simp)
              change r₁ 1 * g 3 = 0 * g 1 + 0 * g 3 + (minMult3 (gUp g) 2 - r₁ 2) * g 5
              have hsub : minMult3 (gUp g) 2 * g 5 = (minMult3 (gUp g) 2 - r₁ 2) * g 5 + r₁ 2 * g 5 := by
                have : minMult3 (gUp g) 2 = (minMult3 (gUp g) 2 - r₁ 2) + r₁ 2 :=
                  (Nat.sub_add_cancel (by
                    have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by linarith only [hK4])
                    linarith only [hm5_bd, hsd, hr1_2_le, hs_le, hsum, hK1])).symm
                conv_lhs => rw [this, add_mul]
              omega
            omega
          · -- `m₁ g 1 = m₃ g 3` -> `m₅ ≤ ε₁ + 1`, forces `d₁ + K ≤ ε₁ + 1` -> `d₁ + β₁ ≤ 1`, impossible since `d₁ ≥ 1` & `β₁ ≥ 0`?
            -- Wait: if `β₁ = 0, d₁ = 1`, then `m₅ = dK + 1 = ε₁ + 1` and `m₁ g 1 = m₃ g 3` -> `(m₁ - 1) g 1 = (ε₁ + 1) g 5 = (dK + 1) g 5`?
            -- Even simpler: `m₁ g 1 = m₃ g 3` and `m₁ g 1 = r₁ 1 g 3 + r₁ 2 g 5` gives `(m₃ - r₁ 1) g 3 = r₁ 2 g 5` -> `m₅ ≤ r₁ 2 ≤ ε₁ + D.s`
            -- AND `m₅ ≤ ε₁ + 1` forces `m₅ = ε₁ + 1 = dK + 1`, `d₁ = 1, β₁ = 0`, while `m₁ - 1 ≥ bK ≥ K` -> wait `D.s = 1 = d₁` and `hnot_Ag1` kills `(m₁ - 1) g 1 = (dK + 1) g 5` if `m₁ - 1 ≥ bK + 1`, else `m₁ = bK + 1`!
            -- Better: `(m₃ - r₁ 1) g 3 = r₁ 2 g 5` -> since `r₁ 2 ≤ ε₁ + D.s` and `m₅ = ε₁ + 1`, wait if `m₅ = dK + 1`, substitute `(dK + 1) g 5 = m₅ g 5 = (m₁ - 1) g 1`... no, `m₁ g 1 = (K + 2) g 3 = g 1 + (K + 1) g 5`, so `(m₁ - 1) g 1 = (K + 1) g 5 = (dK + 1) g 5`, while `m₁ g 1 = r₁ 1 g 3 + r₁ 2 g 5` -> since `r₁ 2 ≤ K + 1 = m₅`, if `r₁ 2 = K + 1`, `r₁ 1 = 0` contradicts `hr1_1`; so `r₁ 2 ≤ K < m₅`, contradicting `m₅ ≤ r₁ 2`!!
            -- OH!! `(m₃ - r₁ 1) g 3 = r₁ 2 g 5` with `r₁ 1 ≥ 1` gives `r₁ 2 g 5 < m₃ g 3 = m₁ g 1 = g 1 + m₅ g 5`, wait `g 5 > g 1` so `r₁ 2 < m₅`?
            -- CHECK! `r₁ 2 * g 5 = m₁ * g 1 - r₁ 1 * g 3 = (β₁ + 1) g 1 + (ε₁ + 1) g 5 - r₁ 1 g 3`!
            -- Wait: if `β₁ = 0`, `m₅ = ε₁ + 1`, so `r₁ 2 * g 5 = g 1 + m₅ * g 5 - r₁ 1 * g 3 < m₅ * g 5` (since `g 1 < g 3 ≤ r₁ 1 * g 3`!!)!
            -- THEREFORE `r₁ 2 < m₅`, contradicting `m₅ ≤ r₁ 2` (from `r₁ 2 * g 5 = (m₃ - r₁ 1) * g 3`!!)!!
            have hm13 : minMult3 (gUp g) 0 * g 1 = (K + 2) * g 3 := by
              rw [← hm3]
              have hij_c : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by fin_cases i <;> fin_cases j <;> simp at hij hik hjk ⊢
              rcases hij_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simpa [gUp] using hci_eq
              · simpa [gUp] using hci_eq.symm
            have hm5_le : minMult3 (gUp g) 2 ≤ ε₁ + 1 := by
              apply minMult3_le (r := ![minMult3 (gUp g) 0 - (β₁ + 1), 0, 0]) (by omega) (by simp)
              change (ε₁ + 1) * g 5 = (minMult3 (gUp g) 0 - (β₁ + 1)) * g 1 + 0 * g 3 + 0 * g 5
              have hsub : minMult3 (gUp g) 0 * g 1 = (minMult3 (gUp g) 0 - (β₁ + 1)) * g 1 + (β₁ + 1) * g 1 := by
                have : minMult3 (gUp g) 0 = (minMult3 (gUp g) 0 - (β₁ + 1)) + (β₁ + 1) := by omega
                conv_lhs => rw [this, add_mul]
              omega
            have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by linarith only [hK4])
            have hβ0 : β₁ = 0 := by linarith only [hm5_le, hm5_bd, hsd, hd1, hsum, hK1]
            have hm5_eq : minMult3 (gUp g) 2 = ε₁ + 1 := by linarith only [hm5_le, hm5_bd, hsd, hd1, hsum, hK1]
            have hm5_le_r12 : minMult3 (gUp g) 2 ≤ r₁ 2 := by
              apply minMult3_le (r := ![0, K + 2 - r₁ 1, 0]) hr1_2 (by simp)
              change r₁ 2 * g 5 = 0 * g 1 + (K + 2 - r₁ 1) * g 3 + 0 * g 5
              have hsub : (K + 2) * g 3 = (K + 2 - r₁ 1) * g 3 + r₁ 1 * g 3 := by
                have : K + 2 = (K + 2 - r₁ 1) + r₁ 1 := by omega
                conv_lhs => rw [this, add_mul]
              omega
            have h1lt3 : g 1 < r₁ 1 * g 3 := by
              have : g 3 ≤ r₁ 1 * g 3 := Nat.le_mul_of_pos_left _ hr1_1
              omega
            have hlt_m5 : r₁ 2 * g 5 < (ε₁ + 1) * g 5 := by rw [hβ0, zero_add, one_mul] at hhr3; omega
            have : r₁ 2 < ε₁ + 1 := Nat.lt_of_mul_lt_mul_right hlt_m5
            omega
        · have hu0 : r₁ = r 0 := hr_uniq 0 r₁ hr1_rel
          have hu1 : ![β₁ + 1, 0, ε₁ + 1] = r 1 := hr_uniq 1 _ hr3
          have hsum2 := hv_sum 2
          simp only [herzogVec3, ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] at hsum2
          have h1 : r 0 2 = r₁ 2 := by rw [hu0]
          have h2 : r 1 2 = ε₁ + 1 := by rw [← hu1]; simp
          exact ⟨r 2, hr_spec 2, hr_pos 2 1 (by decide), by omega⟩
      obtain ⟨r₅, hr5_rel, hr5_1, hm5_eq⟩ := hr5_ex
      have hr5_e : minMult3 (gUp g) 2 * g 5 = r₅ 0 * g 1 + r₅ 1 * g 3 := by
        have h := hr5_rel.2
        change minMult3 (gUp g) 2 * g 5 = r₅ 0 * g 1 + r₅ 1 * g 3 + r₅ 2 * g 5 at h
        rw [hr5_rel.1, zero_mul, add_zero] at h; exact h
      have hr5_sum_gt : minMult3 (gUp g) 2 < r₅ 0 + r₅ 1 := by
        have h1 : r₅ 0 * g 1 ≤ r₅ 0 * g 5 := Nat.mul_le_mul_left _ (by omega)
        have h2 : r₅ 1 * g 3 < r₅ 1 * g 5 := Nat.mul_lt_mul_of_pos_left (by omega) hr5_1
        have h3 : minMult3 (gUp g) 2 * g 5 < (r₅ 0 + r₅ 1) * g 5 := by rw [add_mul]; omega
        exact Nat.lt_of_mul_lt_mul_right h3
      -- `k₀ := m₅ - dK ≥ cK + 1` (else `hK - g 2 ∈ H`)!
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
        push_cast at eK2 hr5z ⊢; simp only [_c0, _c1, _c2, _c3, _cj, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
          show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1, show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at eK2 hr5z ⊢
        ring_nf at eK2 hr5z ⊢; linarith only [eK2, hr5z]
      -- Set `k := r₁ 2 - d₁ + 1 ∈ [cK + β₁, ε₁ + 1]` (`2 ≤ k ≤ c₁`, `k < m₅ ≤ r₅ 0 + r₅ 1 - 1`) -> `F ∈ H`!
      set k := r₁ 2 - d₁ + 1
      have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by linarith only [hK4])
      have hr12_ge : cK + d₁ + β₁ ≤ r₁ 2 + 1 := by
        have hm5_ge : cK + 1 + dK ≤ minMult3 (gUp g) 2 := by
          have : dK ≤ minMult3 (gUp g) 2 := by linarith only [hm5_bd]
          have := Nat.sub_add_cancel this
          linarith only [hk0_ge, this]
        linarith only [hm5_ge, hm5_eq, hsd, hsum, hK1]
      have hd1_le_r12 : d₁ ≤ r₁ 2 := by linarith only [hr12_ge, hcK2]
      have hsub_r12 : r₁ 2 - d₁ + d₁ = r₁ 2 := Nat.sub_add_cancel hd1_le_r12
      have hk_ge : 2 ≤ k := by
        dsimp only [k]; linarith only [hr12_ge, hcK2, hsub_r12]
      have hk_le_c1 : k ≤ c₁ := by
        dsimp only [k]; linarith only [hr1_2_le, hs_le, hsc, hcK2, hsum, hK1, hsub_r12]
      have hk_le_r : k ≤ r₅ 0 + (r₅ 1 - 1) := by
        dsimp only [k]
        have h2 := Nat.sub_add_cancel hr5_1
        linarith only [hr5_sum_gt, hm5_eq, hd1, hsub_r12, h2]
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
      have _c2 : ((c₁ - k : ℕ) : ℤ) = (c₁ : ℤ) - ((r₁ 2 : ℤ) - d₁ + 1) := by omega
      have _ck3 : (k3 : ℤ) = ((r₁ 2 : ℤ) - d₁ + 1) - k1 := by omega
      have _cm5 : (minMult3 (gUp g) 2 : ℤ) = (r₁ 2 : ℤ) + ε₁ + 1 := by exact_mod_cast hm5_eq
      push_cast at hW1 ⊢; rw [_cm5] at hr5z
      simp only [_c0, _c1, _c2, _ck3, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
        show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1, show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at e12 hW1 hr5z ⊢
      ring_nf at e12 hW1 hr5z ⊢; linarith only [e12, hW1, hr5z]
    · -- Branch B (`2 ≤ d₁`): exact DN mirror with `r'₄` (`m'₄ = r'₀ 2 + ε₁ + 1, r'₄ 1 ≥ 1`)!
      have hr4'_ex : ∃ r'₄ : Fin 3 → ℕ, IsHerzogRel3 (gDn g) 2 r'₄ ∧ 1 ≤ r'₄ 1 ∧
          minMult3 (gDn g) 2 = r'₀ 2 + ε₁ + 1 := by
        rcases herzog_three_gen_proved (gDn g) (gDn_pos hS) (gDn_min hS) with
          ⟨_, i, j, k, rk, hij, hik, hjk, hci_eq, _, _⟩ | ⟨_, r, hr_spec, hr_pos, hr_uniq, hv_sum, _⟩
        · exfalso
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
          · have hm24 : (K + 2) * g 2 = minMult3 (gDn g) 2 * g 4 := by
              rw [← hm2']
              have hij_c : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by fin_cases i <;> fin_cases j <;> simp at hij hik hjk ⊢
              rcases hij_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simpa [gDn] using hci_eq
              · simpa [gDn] using hci_eq.symm
            have hm0_le : minMult3 (gDn g) 0 ≤ β₁ + 1 := by
              apply minMult3_le (r := ![0, 0, minMult3 (gDn g) 2 - (ε₁ + 1)]) (by omega) (by simp)
              change (β₁ + 1) * g 0 = 0 * g 0 + 0 * g 2 + (minMult3 (gDn g) 2 - (ε₁ + 1)) * g 4
              have hsub : minMult3 (gDn g) 2 * g 4 = (minMult3 (gDn g) 2 - (ε₁ + 1)) * g 4 + (ε₁ + 1) * g 4 := by
                have : minMult3 (gDn g) 2 = (minMult3 (gDn g) 2 - (ε₁ + 1)) + (ε₁ + 1) :=
                  (Nat.sub_add_cancel (by
                    have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by linarith only [hK4])
                    linarith only [hm4'_bd, hsc, hcK, hsum, hK1])).symm
                conv_lhs => rw [this, add_mul]
              omega
            omega
          · have hm04 : minMult3 (gDn g) 0 * g 0 = minMult3 (gDn g) 2 * g 4 := by
              have hij_c : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by fin_cases i <;> fin_cases j <;> simp at hij hik hjk ⊢
              rcases hij_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simpa [gDn] using hci_eq
              · simpa [gDn] using hci_eq.symm
            have hm2_le' : minMult3 (gDn g) 1 ≤ r'₀ 1 := by
              apply minMult3_le (r := ![0, 0, minMult3 (gDn g) 2 - r'₀ 2]) hr'0_1 (by simp)
              change r'₀ 1 * g 2 = 0 * g 0 + 0 * g 2 + (minMult3 (gDn g) 2 - r'₀ 2) * g 4
              have hsub : minMult3 (gDn g) 2 * g 4 = (minMult3 (gDn g) 2 - r'₀ 2) * g 4 + r'₀ 2 * g 4 := by
                have : minMult3 (gDn g) 2 = (minMult3 (gDn g) 2 - r'₀ 2) + r'₀ 2 :=
                  (Nat.sub_add_cancel (by
                    have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by linarith only [hK4])
                    linarith only [hm4'_bd, hsc, hr'0_2_le, hs'_le, hsum, hK1])).symm
                conv_lhs => rw [this, add_mul]
              omega
            omega
          · have hm02 : minMult3 (gDn g) 0 * g 0 = (K + 2) * g 2 := by
              rw [← hm2']
              have hij_c : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by fin_cases i <;> fin_cases j <;> simp at hij hik hjk ⊢
              rcases hij_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simpa [gDn] using hci_eq
              · simpa [gDn] using hci_eq.symm
            have hm4_le : minMult3 (gDn g) 2 ≤ ε₁ + 1 := by
              apply minMult3_le (r := ![minMult3 (gDn g) 0 - (β₁ + 1), 0, 0]) (by omega) (by simp)
              change (ε₁ + 1) * g 4 = (minMult3 (gDn g) 0 - (β₁ + 1)) * g 0 + 0 * g 2 + 0 * g 4
              have hsub : minMult3 (gDn g) 0 * g 0 = (minMult3 (gDn g) 0 - (β₁ + 1)) * g 0 + (β₁ + 1) * g 0 := by
                have : minMult3 (gDn g) 0 = (minMult3 (gDn g) 0 - (β₁ + 1)) + (β₁ + 1) := by omega
                conv_lhs => rw [this, add_mul]
              omega
            have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by linarith only [hK4])
            have hβ0 : β₁ = 0 := by linarith only [hm4_le, hm4'_bd, hsc, hcK, hsum, hK1]
            have hm4_eq : minMult3 (gDn g) 2 = ε₁ + 1 := by linarith only [hm4_le, hm4'_bd, hsc, hcK, hsum, hK1]
            have hm4_le_r02 : minMult3 (gDn g) 2 ≤ r'₀ 2 := by
              apply minMult3_le (r := ![0, K + 2 - r'₀ 1, 0]) hr'0_2 (by simp)
              change r'₀ 2 * g 4 = 0 * g 0 + (K + 2 - r'₀ 1) * g 2 + 0 * g 4
              have hsub : (K + 2) * g 2 = (K + 2 - r'₀ 1) * g 2 + r'₀ 1 * g 2 := by
                have : K + 2 = (K + 2 - r'₀ 1) + r'₀ 1 := by omega
                conv_lhs => rw [this, add_mul]
              omega
            have h0lt2 : g 0 < r'₀ 1 * g 2 := by
              have : g 2 ≤ r'₀ 1 * g 2 := Nat.le_mul_of_pos_left _ hr'0_1
              omega
            have hlt_m4 : r'₀ 2 * g 4 < (ε₁ + 1) * g 4 := by rw [hβ0, zero_add, one_mul] at hhr2; omega
            have : r'₀ 2 < ε₁ + 1 := Nat.lt_of_mul_lt_mul_right hlt_m4
            omega
        · have hu0 : r'₀ = r 0 := hr_uniq 0 r'₀ hr'0_rel
          have hu1 : ![β₁ + 1, 0, ε₁ + 1] = r 1 := hr_uniq 1 _ hr2'
          have hsum2 := hv_sum 2
          simp only [herzogVec3, ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] at hsum2
          have h1 : r 0 2 = r'₀ 2 := by rw [hu0]
          have h2 : r 1 2 = ε₁ + 1 := by rw [← hu1]; simp
          exact ⟨r 2, hr_spec 2, hr_pos 2 1 (by decide), by omega⟩
      obtain ⟨r'₄, hr4_rel, hr4_1, hm4_eq⟩ := hr4'_ex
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
        push_cast at e12 hr4z ⊢; simp only [_c0, _c1, _c2, _c3, _cj, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
          show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1, show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at e12 hr4z ⊢
        ring_nf at e12 hr4z ⊢; linarith only [e12, hr4z]
      set k' := r'₀ 2 - cK + 1
      have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by linarith only [hK4])
      have hcK_le_r02 : cK ≤ r'₀ 2 := by
        have hc1_le : c₁ ≤ minMult3 (gDn g) 2 := by linarith only [hm4'_bd]
        have hsub := Nat.sub_add_cancel hc1_le
        linarith only [hk0'_ge, hsub, hm4_eq, hsc, hsum, hK1, hd12]
      have hk'_le_dK : k' ≤ dK := by
        dsimp only [k']
        have hsub := Nat.sub_add_cancel hcK_le_r02
        linarith only [hr'0_2_le, hs'_le, hsd, hd12, hsum, hK1, hsub]
      have hk'_le_r : k' ≤ r'₄ 0 + (r'₄ 1 - 1) := by
        dsimp only [k']
        have hsub := Nat.sub_add_cancel hcK_le_r02
        have h2 := Nat.sub_add_cancel hr4_1
        linarith only [hr4_sum_gt, hm4_eq, hcK, hsub, h2]
      set k0 := min k' (r'₄ 0)
      set k2 := k' - k0
      apply hS.symmetric.greatest_gap.1
      refine ⟨(β₁ + (r'₄ 0 - k0)) * g 0 + k0 * g 1 + (r'₄ 1 - 1 - k2) * g 2 + k2 * g 3 + (dK - k') * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using
          linComb_mem hS (β₁ + (r'₄ 0 - k0)) k0 (r'₄ 1 - 1 - k2) k2 0 (dK - k'), ?_⟩
      have eK2 : (cK : ℤ) * g 4 + dK * g 5 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_2.2.2
      have hr4z : (minMult3 (gDn g) 2 : ℤ) * g 4 = r'₄ 0 * g 0 + r'₄ 1 * g 2 := by exact_mod_cast hr4_e
      have hk'_z : (k' : ℤ) = (r'₀ 2 : ℤ) - cK + 1 := by
        dsimp only [k']; rw [Nat.cast_add, Nat.cast_sub hcK_le_r02]; rfl
      have _c0 : ((r'₄ 0 - k0 : ℕ) : ℤ) = (r'₄ 0 : ℤ) - k0 := Nat.cast_sub (min_le_right _ _)
      have _c1 : ((r'₄ 1 - 1 - k2 : ℕ) : ℤ) = (r'₄ 1 : ℤ) - 1 - k2 := by
        have hk2_le : k2 ≤ r'₄ 1 - 1 := by
          dsimp only [k2, k0]
          have hsub := Nat.sub_add_cancel (min_le_left k' (r'₄ 0))
          rcases le_total k' (r'₄ 0) with h | h
          · rw [min_eq_left h] at hsub ⊢; linarith only [hsub]
          · rw [min_eq_right h] at hsub ⊢; linarith only [hk'_le_r, hsub]
        rw [Nat.cast_sub hk2_le, Nat.cast_sub hr4_1]; rfl
      have _c2 : ((dK - k' : ℕ) : ℤ) = (dK : ℤ) - ((r'₀ 2 : ℤ) - cK + 1) := by
        rw [Nat.cast_sub hk'_le_dK, hk'_z]
      have _ck2 : (k2 : ℤ) = ((r'₀ 2 : ℤ) - cK + 1) - k0 := by
        dsimp only [k2]; rw [Nat.cast_sub (min_le_left _ _), hk'_z]
      have _cm4 : (minMult3 (gDn g) 2 : ℤ) = (r'₀ 2 : ℤ) + ε₁ + 1 := by exact_mod_cast hm4_eq
      push_cast at eK2 hWK ⊢; rw [_cm4] at hr4z
      simp only [_c0, _c1, _c2, _ck2, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
        show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1, show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at eK2 hWK hr4z ⊢
      ring_nf at eK2 hWK hr4z ⊢; linarith only [eK2, hWK, hr4z]
  · -- `g 2 < g 0` (`D_g < 0`): forces `g 4 < g 2 < g 0`, `m₁ g 0 - δ ∈ H`, `m'₀ g 1 + δ ∈ H`!
    have hg42 : g 4 < g 2 := by
      have h1 : (β₁ + 1) * g 0 + (ε₁ + 1) * g 4 = (β₁ + 1) * g 2 + (ε₁ + 1) * g 2 := by
        have : K + 2 = (β₁ + 1) + (ε₁ + 1) := by omega
        rw [this, add_mul] at hhr2; linarith only [hhr2]
      have h2 : (β₁ + 1) * g 2 < (β₁ + 1) * g 0 := Nat.mul_lt_mul_of_pos_left hg20 (by omega)
      have h3 : (ε₁ + 1) * g 4 < (ε₁ + 1) * g 2 := by omega
      exact Nat.lt_of_mul_lt_mul_left h3
    have hr1_sum_gt : minMult3 (gUp g) 0 < r₁ 1 + r₁ 2 := by
      have h1 : r₁ 1 * g 3 < r₁ 1 * g 1 := Nat.mul_lt_mul_of_pos_left (by omega) hr1_1
      have h2 : r₁ 2 * g 5 < r₁ 2 * g 1 := Nat.mul_lt_mul_of_pos_left (by omega) hr1_2
      have h3 : minMult3 (gUp g) 0 * g 1 < (r₁ 1 + r₁ 2) * g 1 := by rw [add_mul]; omega
      exact Nat.lt_of_mul_lt_mul_right h3
    have hr'0_sum_gt : minMult3 (gDn g) 0 < r'₀ 1 + r'₀ 2 := by
      have h1 : r'₀ 1 * g 2 < r'₀ 1 * g 0 := Nat.mul_lt_mul_of_pos_left hg20 hr'0_1
      have h2 : r'₀ 2 * g 4 < r'₀ 2 * g 0 := Nat.mul_lt_mul_of_pos_left (by omega) hr'0_2
      have h3 : minMult3 (gDn g) 0 * g 0 < (r'₀ 1 + r'₀ 2) * g 0 := by rw [add_mul]; omega
      exact Nat.lt_of_mul_lt_mul_right h3
    -- `![m₁, 0, 0] ∈ I_DN` -> `Qu 0 < m₁`; `![m'₀, 0, 0] ∈ I_UP` -> `Pu 0 < m'₀` -> contradiction!
    have hI_m1 : ![minMult3 (gUp g) 0, 0, 0] ∈ I_DN H g δ := by
      set t3 := min (minMult3 (gUp g) 0 + 1) (r₁ 1)
      set t5 := (minMult3 (gUp g) 0 + 1) - t3
      refine ⟨t3 * g 2 + (r₁ 1 - t3) * g 3 + t5 * g 4 + (r₁ 2 - t5) * g 5,
        by simpa only [zero_mul, zero_add] using linComb_mem hS 0 0 t3 (r₁ 1 - t3) t5 (r₁ 2 - t5), ?_⟩
      simp only [W_DN, dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
      have _c1 : ((r₁ 1 - t3 : ℕ) : ℤ) = (r₁ 1 : ℤ) - t3 := by omega
      have _c2 : ((r₁ 2 - t5 : ℕ) : ℤ) = (r₁ 2 : ℤ) - t5 := by omega
      have _ct : (t5 : ℤ) = (minMult3 (gUp g) 0 : ℤ) + 1 - t3 := by omega
      have h1z : (minMult3 (gUp g) 0 : ℤ) * g 1 = r₁ 1 * g 3 + r₁ 2 * g 5 := by exact_mod_cast hr1_eq
      push_cast; simp only [_c1, _c2, _ct, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
        show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1, show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at h1z ⊢
      ring_nf at h1z ⊢; linarith only [h1z]
    have hI_m0' : ![minMult3 (gDn g) 0, 0, 0] ∈ I_UP H g δ := by
      set t2 := min (minMult3 (gDn g) 0 + 1) (r'₀ 1)
      set t4 := (minMult3 (gDn g) 0 + 1) - t2
      refine ⟨(r'₀ 1 - t2) * g 2 + t2 * g 3 + (r'₀ 2 - t4) * g 4 + t4 * g 5,
        by simpa only [zero_mul, zero_add] using linComb_mem hS 0 0 (r'₀ 1 - t2) t2 (r'₀ 2 - t4) t4, ?_⟩
      simp only [W_UP, dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
      have _c1 : ((r'₀ 1 - t2 : ℕ) : ℤ) = (r'₀ 1 : ℤ) - t2 := by omega
      have _c2 : ((r'₀ 2 - t4 : ℕ) : ℤ) = (r'₀ 2 : ℤ) - t4 := by omega
      have _ct : (t4 : ℤ) = (minMult3 (gDn g) 0 : ℤ) + 1 - t2 := by omega
      have h0z : (minMult3 (gDn g) 0 : ℤ) * g 0 = r'₀ 1 * g 2 + r'₀ 2 * g 4 := by exact_mod_cast hr'0_eq
      push_cast; simp only [_c1, _c2, _ct, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
        show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1, show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at h0z ⊢
      ring_nf at h0z ⊢; linarith only [h0z]
    have hQu_lt : Qu 0 < minMult3 (gUp g) 0 := by
      by_contra hge
      exact ((proposition_2_4_z3dual_proved hS).1.2 _).mp hI_m1
        ⟨Qu, hQuZ, fun i => by fin_cases i <;> simp <;> omega⟩
    have hPu_lt : Pu 0 < minMult3 (gDn g) 0 := by
      by_contra hge
      exact ((proposition_2_4_z3dual_proved hS).1.1 _).mp hI_m0'
        ⟨Pu, hPuZ, fun i => by fin_cases i <;> simp <;> omega⟩
    omega

theorem proposition_7_2_aa_interior_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K)
    (hp : 1 ≤ D.p) (hs : 1 ≤ D.s) (hp' : 1 ≤ D.p') (hs' : 1 ≤ D.s') :
    K ≤ 3 := by
  by_contra hK4
  have hK : 4 ≤ K := by omega
  have hK2 := D.hK
  have hcont := D.hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  obtain ⟨a₁, b₁, hrep1_0, ha1, hb1⟩ := (B0145_reps' hS hh1).1
  obtain ⟨c₁, d₁, hrep1_2, hc1, hd1⟩ := (B0145_reps' hS hh1).2.1
  obtain ⟨aK, bK, hrepK_0, haK, hbK⟩ := (B0145_reps' hS hhK).1
  obtain ⟨cK, dK, hrepK_2, hcK, hdK⟩ := (B0145_reps' hS hhK).2.1
  obtain ⟨x₁, γ₁, η₁, hx1, hrepX1⟩ := (B0145_reps' hS hh1).2.2
  obtain ⟨xK, γK, ηK, hxK, hrepXK⟩ := (B0145_reps' hS hhK).2.2
  obtain ⟨hsa, hsb, hsc, hsd⟩ := walk_shift_ends hS hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨_, _, hp_le, hs_le, hp'_le, hs'_le⟩ := aa_basic_bounds hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  have h61 := lemma_6_1_6axis_proved hS D.hK hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK
  obtain ⟨β₁, ε₁, hsum, hW1, hWK, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpin_int, _⟩ :=
    lemma_7_1_aa_setup_proved hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨hgcd, hm3, hr3, hm2', hr2'⟩ := hpin_int hp hs hp' hs'
  -- Bound `ε₁ ≤ 2` if no UP `u`-exceeding or no DN `u'`-exceeding; bound `β₁ ≤ 2` if no UP `w`-exceeding or no DN `w'`-exceeding!
  have hno_u_eps : (∀ P ∈ Z_UP g (F - δ), P 0 ≤ β₁ + D.p) ∨ (∀ Q ∈ Z_DN g (F + δ), Q 0 ≤ β₁ + D.p') → ε₁ ≤ 2 := by
    rintro (hup | hdn)
    · obtain ⟨P, hPZ, hPle⟩ := h61.2.2.1.1.1
      have := hup P hPZ; have := hPle 0; simp at this; omega
    · obtain ⟨Q, hQZ, hQle⟩ := h61.2.2.1.1.2.2.1
      have := hdn Q hQZ; have := hQle 0; simp at this; omega
  have hno_w_beta : (∀ P ∈ Z_UP g (F - δ), P 2 ≤ ε₁ + D.s) ∨ (∀ Q ∈ Z_DN g (F + δ), Q 2 ≤ ε₁ + D.s') → β₁ ≤ 2 := by
    rintro (hup | hdn)
    · obtain ⟨P, hPZ, hPle⟩ := h61.2.2.1.1.2.1
      have := hup P hPZ; have := hPle 2; simp at this; omega
    · obtain ⟨Q, hQZ, hQle⟩ := h61.2.2.1.1.2.2.2
      have := hdn Q hQZ; have := hQle 2; simp at this; omega
  -- Cannot have both `β₁ ≤ 2` and `ε₁ ≤ 2` (since `K = β₁ + ε₁ ≥ 4` and `gcd(β₁ + 1, ε₁ + 1) = 1` forbids `β₁ = ε₁ = 2`)!
  have hnot_both2 : ¬ (β₁ ≤ 2 ∧ ε₁ ≤ 2) := by
    rintro ⟨h1, h2⟩
    have hβ2 : β₁ = 2 := by omega
    have hε2 : ε₁ = 2 := by omega
    rw [hβ2, hε2] at hgcd; norm_num at hgcd
  by_cases hu_up : ∃ P ∈ Z_UP g (F - δ), β₁ + D.p < P 0
  · by_cases hw_up : ∃ P ∈ Z_UP g (F - δ), ε₁ + D.s < P 2
    · exact aa_interior_twosided_up hS D hK hp hs hp' hs' hrep1_0 hrep1_2 hrepK_0 hrepK_2
        hW1 hsum hgcd hm3 hr3 hu_up hw_up
    · push Not at hw_up
      have hβ2 : β₁ ≤ 2 := hno_w_beta (Or.inl hw_up)
      have hε3 : 3 ≤ ε₁ := by omega
      have hu_dn : ∃ Q ∈ Z_DN g (F + δ), β₁ + D.p' < Q 0 := by
        by_contra hnone; push Not at hnone; exact hnot_both2 ⟨hβ2, hno_u_eps (Or.inr hnone)⟩
      exact aa_interior_sameaxis_u hS D hK hp hs hp' hs' hrep1_0 hrep1_2 hrepK_0 hrepK_2
        hW1 hWK hsum hβ2 hε3 hm3 hr3 hm2' hr2' hu_up hu_dn
  · push Not at hu_up
    have hε2 : ε₁ ≤ 2 := hno_u_eps (Or.inl hu_up)
    have hβ3 : 3 ≤ β₁ := by omega
    have hw_up : ∃ P ∈ Z_UP g (F - δ), ε₁ + D.s < P 2 := by
      by_contra hnone; push Not at hnone; exact hnot_both2 ⟨hno_w_beta (Or.inl hnone), hε2⟩
    have hw_dn : ∃ Q ∈ Z_DN g (F + δ), ε₁ + D.s' < Q 2 := by
      by_contra hnone; push Not at hnone; exact hnot_both2 ⟨hno_w_beta (Or.inr hnone), hε2⟩
    -- Swap `{0, 1} ↔ {4, 5}` to turn `w`-exceeding on both sides into `u`-exceeding on both sides!
    let g' := gSwap02 g
    have hS' : SixConstantStep H g' F δ := sixConstantStep_swap02 hS
    let D' := aa_swap02 hS D
    have hrep1_0' : IsUnwrappedRep6 g' 0 h₁ c₁ d₁ := swap02_rep0 hrep1_2
    have hrep1_2' : IsUnwrappedRep6 g' 2 h₁ a₁ b₁ := swap02_rep2 hrep1_0
    have hrepK_0' : IsUnwrappedRep6 g' 0 (h₁ + (K - 1) * δ) cK dK := swap02_rep0 hrepK_2
    have hrepK_2' : IsUnwrappedRep6 g' 2 (h₁ + (K - 1) * δ) aK bK := swap02_rep2 hrepK_0
    have hW1' : ((ε₁ * g' 1 + β₁ * g' 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g' 3 : ℤ) := by
      dsimp only [g']; rw [gSwap02_1, gSwap02_5, gSwap02_3]; push_cast at hW1 ⊢; linarith only [hW1]
    have hWK' : ((ε₁ * g' 0 + β₁ * g' 4 : ℕ) : ℤ) = F - ((h₁ + (K - 1) * δ : ℕ) : ℤ) + (g' 2 : ℤ) := by
      dsimp only [g']; rw [gSwap02_0, gSwap02_4, gSwap02_2]; push_cast at hWK ⊢; linarith only [hWK]
    obtain ⟨β'₀, ε'₀, _, _, _, huniq1', _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpin', _⟩ :=
      lemma_7_1_aa_setup_proved hS' D' hrep1_0' hrep1_2' hrepK_0' hrepK_2'
    have hβε' : ε₁ = β'₀ ∧ β₁ = ε'₀ := by
      have h := huniq1' ![0, ε₁, 0, 0, 0, β₁] (by unfold weightedDegree; rw [Fin.sum_univ_six]; simpa using hW1')
      exact ⟨by have t := h.2.1; simp at t; exact t, by have t := h.2.2.2.2.2; simp at t; exact t⟩
    have hDp' : D'.p = D.s := rfl
    have hDs' : D'.s = D.p := rfl
    have hDp'' : D'.p' = D.s' := rfl
    have hDs'' : D'.s' = D.p' := rfl
    obtain ⟨_, hm3', hr3', hm2'', hr2''⟩ := hpin' (hDp' ▸ hs) (hDs' ▸ hp) (hDp'' ▸ hs') (hDs'' ▸ hp')
    rw [← hβε'.1, ← hβε'.2] at hr3' hr2''
    obtain ⟨Pw, hPwZ, hPw_gt⟩ := hw_up
    obtain ⟨Qw, hQwZ, hQw_gt⟩ := hw_dn
    have hPw' : ![Pw 2, Pw 1, Pw 0] ∈ Z_UP g' (F - δ) := swap02_ZUP hPwZ
    have hQw' : ![Qw 2, Qw 1, Qw 0] ∈ Z_DN g' (F + δ) := swap02_ZDN hQwZ
    exact aa_interior_sameaxis_u hS' D' hK (hDp' ▸ hs) (hDs' ▸ hp) (hDp'' ▸ hs') (hDs'' ▸ hp')
      hrep1_0' hrep1_2' hrepK_0' hrepK_2' hW1' hWK' (by omega) hε2 hβ3 hm3' hr3' hm2'' hr2''
      ⟨_, hPw', by simp [hDp']; omega⟩ ⟨_, hQw', by simp [hDp'']; omega⟩


end BresinskyB.Proofs.Sec7
