/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import BresinskyB.Proofs.Sec7_AA_UXKill
import all Bresinsky.GeneratorGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Section 7 (Part 4b): Boundary-Dual `γ₁ ≥ 1` and `g₂ = max` Elimination (Lemmas 7.3–7.4)
-/

@[expose] public section

namespace BresinskyB.Proofs.Sec7

open Bresinsky BresinskyB BresinskyB.Proofs BresinskyB.Proofs.Sec6

/-- Helper for `aa_gamma1_pos` (`r = K - 2, B₀ + D₀ = 1`): closes both `(0, 1)` and `(1, 0)` uniformly. -/
theorem aa_gamma1_bd1_close {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K) (hK4 : 4 ≤ K)
    {a₁ c₁ aK cK β₁ ε₁ u₀ w₀ : ℕ}
    (hsa : aK + (K - 1) = a₁) (hsc : cK + (K - 1) = c₁)
    (hp'_le : D.p' ≤ aK) (hs'_le : D.s' ≤ cK) (hsum : β₁ + ε₁ = K)
    (huw : u₀ + w₀ + 1 = a₁ + c₁)
    (hQ0Z : ![u₀, 0, w₀] ∈ Z_DN g (F + δ))
    (hI_u : ![u₀ + 1, 0, 0] ∈ I_DN H g δ)
    (hI_w : ![0, 0, w₀ + 1] ∈ I_DN H g δ)
    (hP2' : ![β₁ + D.p', D.q', ε₁ + D.s'] ∈ Z_DN g (F + δ))
    (hq'_no0 : ¬ IntMem H ((D.q' * g 2 : ℕ) - (g 0 : ℤ)))
    (hq'_no4 : ¬ IntMem H ((D.q' * g 2 : ℕ) - (g 4 : ℤ))) : False := by
  have hu2'_le : β₁ + D.p' ≤ u₀ := by
    by_contra hgt
    have hdom : ![u₀ + 1, 0, 0] ∈ D_DN g F δ := ⟨_, hP2', fun t => by fin_cases t <;> simp <;> omega⟩
    exact ((proposition_2_4_z3dual_proved hS).1.2 ![u₀ + 1, 0, 0]).mp hI_u hdom
  have hw2'_le : ε₁ + D.s' ≤ w₀ := by
    by_contra hgt
    have hdom : ![0, 0, w₀ + 1] ∈ D_DN g F δ := ⟨_, hP2', fun t => by fin_cases t <;> simp <;> omega⟩
    exact ((proposition_2_4_z3dual_proved hS).1.2 ![0, 0, w₀ + 1]).mp hI_w hdom
  have hdiff : D.q' * g 2 = (u₀ - (β₁ + D.p')) * g 0 + (w₀ - (ε₁ + D.s')) * g 4 := by
    have h0 : (u₀ : ℤ) * g 0 + (w₀ : ℤ) * g 4 = F + δ := by
      have h := hQ0Z; unfold Z_DN dot3 gDn at h
      simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
    have h2 : ((β₁ + D.p' : ℕ) : ℤ) * g 0 + D.q' * g 2 + ((ε₁ + D.s' : ℕ) : ℤ) * g 4 = F + δ := by
      have h := hP2'; unfold Z_DN dot3 gDn at h
      simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
    have hsub1 : (u₀ - (β₁ + D.p')) * g 0 + (β₁ + D.p') * g 0 = u₀ * g 0 := by
      rw [← add_mul, Nat.sub_add_cancel hu2'_le]
    have hsub2 : (w₀ - (ε₁ + D.s')) * g 4 + (ε₁ + D.s') * g 4 = w₀ * g 4 := by
      rw [← add_mul, Nat.sub_add_cancel hw2'_le]
    omega
  by_cases hq0 : D.q' = 0
  · rw [hq0, zero_mul] at hdiff
    have hu_eq : β₁ + D.p' = u₀ := by
      have := hS.gen_pos 0; by_contra hne; have : 1 * g 0 ≤ (u₀ - (β₁ + D.p')) * g 0 := Nat.mul_le_mul_right _ (by omega); omega
    have hw_eq : ε₁ + D.s' = w₀ := by
      have := hS.gen_pos 4; by_contra hne; have : 1 * g 4 ≤ (w₀ - (ε₁ + D.s')) * g 4 := Nat.mul_le_mul_right _ (by omega); omega
    omega
  · by_cases h1 : 1 ≤ u₀ - (β₁ + D.p')
    · apply hq'_no0
      refine ⟨(u₀ - (β₁ + D.p') - 1) * g 0 + (w₀ - (ε₁ + D.s')) * g 4,
        by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (u₀ - (β₁ + D.p') - 1) 0 0 0 (w₀ - (ε₁ + D.s')) 0, ?_⟩
      have : (u₀ - (β₁ + D.p')) * g 0 = (u₀ - (β₁ + D.p') - 1) * g 0 + g 0 := by
        have : u₀ - (β₁ + D.p') = (u₀ - (β₁ + D.p') - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      omega
    · have h4 : 1 ≤ w₀ - (ε₁ + D.s') := by
        have h0a : u₀ - (β₁ + D.p') = 0 := by omega
        rw [h0a, zero_mul, zero_add] at hdiff
        have hq1 : 1 ≤ D.q' := by omega
        by_contra h0b; have : w₀ - (ε₁ + D.s') = 0 := by omega
        rw [this, zero_mul] at hdiff; nlinarith only [hdiff, hq1, hS.gen_pos 2]
      apply hq'_no4
      refine ⟨(u₀ - (β₁ + D.p')) * g 0 + (w₀ - (ε₁ + D.s') - 1) * g 4,
        by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (u₀ - (β₁ + D.p')) 0 0 0 (w₀ - (ε₁ + D.s') - 1) 0, ?_⟩
      have : (w₀ - (ε₁ + D.s')) * g 4 = (w₀ - (ε₁ + D.s') - 1) * g 4 + g 4 := by
        have : w₀ - (ε₁ + D.s') = (w₀ - (ε₁ + D.s') - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      omega

/-- Helper for `aa_gamma1_pos`: closes the `r = K - 2` branch cleanly with a small context. -/
theorem aa_gamma1_r2 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K) (hK4 : 4 ≤ K)
    {a₁ b₁ c₁ d₁ aK cK β₁ ε₁ : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (ha1 : 1 ≤ a₁) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hd1 : 1 ≤ d₁)
    (hsa : aK + (K - 1) = a₁) (hsc : cK + (K - 1) = c₁)
    (hp_le : D.p ≤ b₁) (hs_le : D.s ≤ d₁) (hp'_le : D.p' ≤ aK) (hs'_le : D.s' ≤ cK)
    (hsum : β₁ + ε₁ = K)
    (h1_no3 : ¬ IntMem H ((h₁ : ℤ) - g 3))
    (hDDN_a : ![a₁ - 1, 0, 0] ∈ D_DN g F δ)
    (hP2' : ![β₁ + D.p', D.q', ε₁ + D.s'] ∈ Z_DN g (F + δ))
    (hq'_no0 : ¬ IntMem H ((D.q' * g 2 : ℕ) - (g 0 : ℤ)))
    (hq'_no4 : ¬ IntMem H ((D.q' * g 2 : ℕ) - (g 4 : ℤ)))
    (hpqs : (D.p : ℤ) * g 1 + D.q * g 3 + D.s * g 5 = (h₁ : ℤ) - δ - g 3)
    (hmaster2 : F = ((a₁ - 1 : ℕ) : ℤ) * g 0 + ((b₁ - D.p : ℕ) : ℤ) * g 1 +
      ((c₁ - 1 : ℕ) : ℤ) * g 4 + ((d₁ - D.s : ℕ) : ℤ) * g 5 - 2 * δ)
    (hI_a1 : b₁ - D.p = 0 → ![a₁, 0, 0] ∈ I_DN H g δ)
    (hI_c1 : d₁ - D.s = 0 → ![0, 0, c₁] ∈ I_DN H g δ) : False := by
  set B₀ := b₁ - D.p
  set D₀ := d₁ - D.s
  have hs0 : g 1 = g 0 + δ := hS.step 0
  have hs1 : g 3 = g 2 + δ := hS.step 1
  have hs2 : g 5 = g 4 + δ := hS.step 2
  by_cases hBD2 : 2 ≤ B₀ + D₀
  · apply hS.symmetric.greatest_gap.1
    set jB := min 2 B₀
    set jD := 2 - jB
    have hjD_le : jD ≤ D₀ := by omega
    refine ⟨(a₁ - 1 + jB) * g 0 + (B₀ - jB) * g 1 + 0 * g 2 + 0 * g 3 + (c₁ - 1 + jD) * g 4 + (D₀ - jD) * g 5,
      linComb_mem hS _ _ _ _ _ _, ?_⟩
    have _cB : ((B₀ - jB : ℕ) : ℤ) = (B₀ : ℤ) - jB := Nat.cast_sub (min_le_right _ _)
    have _cD : ((D₀ - jD : ℕ) : ℤ) = (D₀ : ℤ) - jD := Nat.cast_sub hjD_le
    have _cj : (jD : ℤ) = 2 - jB := Nat.cast_sub (min_le_left _ _)
    have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
    have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
    push_cast; rw [_cB, _cD, _cj, zero_mul, zero_mul]
    simp only [hs0z, hs2z] at hmaster2 ⊢; ring_nf at hmaster2 ⊢; linarith only [hmaster2]
  · by_cases hBD0 : B₀ + D₀ = 0
    · have hB0 : B₀ = 0 := by omega
      have hD0 : D₀ = 0 := by omega
      obtain ⟨Q, hQZ, hQdom⟩ := hDDN_a
      have hQ0_ge : a₁ - 1 ≤ Q 0 := by simpa using hQdom 0
      have hQ0_le : Q 0 ≤ a₁ - 1 := by
        by_contra hgt
        have hdom : ![a₁, 0, 0] ∈ D_DN g F δ := ⟨Q, hQZ, fun t => by fin_cases t <;> simp <;> omega⟩
        exact ((proposition_2_4_z3dual_proved hS).1.2 ![a₁, 0, 0]).mp (hI_a1 hB0) hdom
      have hQ2_le : Q 2 ≤ c₁ - 1 := by
        by_contra hgt
        have hdom : ![0, 0, c₁] ∈ D_DN g F δ := ⟨Q, hQZ, fun t => by fin_cases t <;> simp <;> omega⟩
        exact ((proposition_2_4_z3dual_proved hS).1.2 ![0, 0, c₁]).mp (hI_c1 hD0) hdom
      have hQ0_eq : Q 0 = a₁ - 1 := by omega
      have hQ_dot : ((Q 0 : ℕ) : ℤ) * g 0 + Q 1 * g 2 + Q 2 * g 4 = F + δ := by
        have h := hQZ; unfold Z_DN dot3 gDn at h; simpa using h
      have hrel : (Q 1 : ℤ) * g 2 + δ = ((c₁ - 1 - Q 2 : ℕ) : ℤ) * g 4 := by
        rw [hB0, hD0] at hmaster2
        have _c4 : ((c₁ - 1 - Q 2 : ℕ) : ℤ) = ((c₁ - 1 : ℕ) : ℤ) - Q 2 := Nat.cast_sub hQ2_le
        rw [hQ0_eq] at hQ_dot; push_cast at hmaster2 hQ_dot ⊢; rw [_c4]; linarith only [hmaster2, hQ_dot]
      have hQ1_pos : 1 ≤ Q 1 := by
        by_contra h0; have hQ10 : Q 1 = 0 := by omega
        rw [hQ10, Nat.cast_zero, zero_mul, zero_add] at hrel
        apply hS.delta_not_mem
        have : δ = (c₁ - 1 - Q 2) * g 4 := by exact_mod_cast hrel
        rw [this]; exact H.nsmul_mem (hS.gen_mem 4) _
      apply h1_no3
      refine ⟨(Q 1 - 1) * g 2 + (Q 2 + 1) * g 4 + d₁ * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 0 (Q 1 - 1) 0 (Q 2 + 1) d₁, ?_⟩
      have e12 : (c₁ : ℤ) * g 4 + d₁ * g 5 = h₁ := by exact_mod_cast hrep1_2.2.2
      have _c1 : ((Q 1 - 1 : ℕ) : ℤ) = (Q 1 : ℤ) - 1 := Nat.cast_sub hQ1_pos
      have _c4 : ((c₁ - 1 - Q 2 : ℕ) : ℤ) = (c₁ : ℤ) - 1 - Q 2 := by
        rw [Nat.cast_sub hQ2_le, Nat.cast_sub hc1]; rfl
      have hs1z : (g 3 : ℤ) = g 2 + δ := by exact_mod_cast hs1
      push_cast at hrel ⊢; rw [_c4] at hrel; rw [_c1]
      linarith only [e12, hrel, hs1z]
    · have hcase : (B₀ = 0 ∧ D₀ = 1) ∨ (B₀ = 1 ∧ D₀ = 0) := by omega
      rcases hcase with ⟨hB0, hD1⟩ | ⟨hB1, hD0⟩
      · have hQ0Z : ![a₁ - 1, 0, c₁] ∈ Z_DN g (F + δ) := by
          change (((a₁ - 1) * g 0 + 0 * g 2 + c₁ * g 4 : ℕ) : ℤ) = F + δ
          have _cc : ((c₁ - 1 : ℕ) : ℤ) = (c₁ : ℤ) - 1 := Nat.cast_sub hc1
          rw [hB0, hD1] at hmaster2
          have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
          push_cast at hmaster2 ⊢; rw [_cc] at hmaster2; linarith only [hmaster2, hs2z]
        have hI_c11 : ![0, 0, c₁ + 1] ∈ I_DN H g δ := by
          change IntMem H (((0 * g 0 + 0 * g 2 + (c₁ + 1) * g 4 : ℕ) : ℤ) - δ)
          refine ⟨1 * g 0 + (b₁ - 1) * g 1 + (D.q + 1) * g 3,
            by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 1 (b₁ - 1) 0 (D.q + 1) 0 0, ?_⟩
          have e12 : (c₁ : ℤ) * g 4 + d₁ * g 5 = h₁ := by exact_mod_cast hrep1_2.2.2
          have hpeq : D.p = b₁ := by omega
          have hseq : D.s = d₁ - 1 := by omega
          have _cb : ((b₁ - 1 : ℕ) : ℤ) = (b₁ : ℤ) - 1 := Nat.cast_sub hb1
          have _cd : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := Nat.cast_sub hd1
          rw [hpeq, hseq] at hpqs
          have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
          have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
          push_cast at hpqs e12 ⊢; rw [_cd] at hpqs; rw [_cb]; linarith only [e12, hpqs, hs0z, hs2z]
        have hI_u : ![a₁ - 1 + 1, 0, 0] ∈ I_DN H g δ := by
          rw [Nat.sub_add_cancel ha1]; exact hI_a1 hB0
        exact aa_gamma1_bd1_close hS D hK4 hsa hsc hp'_le hs'_le hsum (by omega)
          hQ0Z hI_u hI_c11 hP2' hq'_no0 hq'_no4
      · have hQ0Z : ![a₁, 0, c₁ - 1] ∈ Z_DN g (F + δ) := by
          change ((a₁ * g 0 + 0 * g 2 + (c₁ - 1) * g 4 : ℕ) : ℤ) = F + δ
          have _ca : ((a₁ - 1 : ℕ) : ℤ) = (a₁ : ℤ) - 1 := Nat.cast_sub ha1
          rw [hB1, hD0] at hmaster2
          have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
          push_cast at hmaster2 ⊢; rw [_ca] at hmaster2; linarith only [hmaster2, hs0z]
        have hI_a11 : ![a₁ + 1, 0, 0] ∈ I_DN H g δ := by
          change IntMem H ((((a₁ + 1) * g 0 + 0 * g 2 + 0 * g 4 : ℕ) : ℤ) - δ)
          refine ⟨(D.q + 1) * g 3 + 1 * g 4 + (d₁ - 1) * g 5,
            by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 0 0 (D.q + 1) 1 (d₁ - 1), ?_⟩
          have e10 : (a₁ : ℤ) * g 0 + b₁ * g 1 = h₁ := by exact_mod_cast hrep1_0.2.2
          have hpeq : D.p = b₁ - 1 := by omega
          have hseq : D.s = d₁ := by omega
          have _cb : ((b₁ - 1 : ℕ) : ℤ) = (b₁ : ℤ) - 1 := Nat.cast_sub hb1
          have _cd : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := Nat.cast_sub hd1
          rw [hpeq, hseq] at hpqs
          have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
          have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
          push_cast at hpqs e10 ⊢; rw [_cb] at hpqs; rw [_cd]; linarith only [e10, hpqs, hs0z, hs2z]
        have hI_w : ![0, 0, c₁ - 1 + 1] ∈ I_DN H g δ := by
          rw [Nat.sub_add_cancel hc1]; exact hI_c1 hD0
        exact aa_gamma1_bd1_close hS D hK4 hsa hsc hp'_le hs'_le hsum (by omega)
          hQ0Z hI_a11 hI_w hP2' hq'_no0 hq'_no4

set_option maxHeartbeats 1600000 in
/-- Part (2) second half: `1 ≤ γ₁` for every `AA` walk of length `K ≥ 4` (parity mirror of `aa_etaK_pos`). -/
theorem aa_gamma1_pos {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K) (hK4 : 4 ≤ K)
    {β₁ ε₁ x₁ γ₁ η₁ xK γK ηK : ℕ}
    (hW1 : ((β₁ * g 1 + ε₁ * g 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ))
    (hsum : β₁ + ε₁ = K)
    (hx1 : (x₁ : ℤ) = W05 g F h₁) (hrepX1 : IsUnwrappedRep6 g 1 x₁ γ₁ η₁)
    (hxK : (xK : ℤ) = W05 g F (h₁ + (K - 1) * δ)) (hrepXK : IsUnwrappedRep6 g 1 xK γK ηK) :
    1 ≤ γ₁ := by
  by_contra h0
  have hγ10 : γ₁ = 0 := by omega
  have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by omega)
  have hcont := D.hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  obtain ⟨hγ_sh, hη_sh⟩ := aa_x_linear_shift hS hcont hx1 hrepX1 hxK hrepXK
  have hγK_eq : γK = K - 1 := by omega
  obtain ⟨⟨a₁, b₁, hrep1_0, ha1, hb1⟩, ⟨c₁, d₁, hrep1_2, hc1, hd1⟩, _⟩ := B0145_reps' hS hh1
  obtain ⟨⟨aK, bK, hrepK_0, haK, hbK⟩, ⟨cK, dK, hrepK_2, hcK, hdK⟩, _⟩ := B0145_reps' hS hhK
  obtain ⟨_, _, _, _, _, _, h1_no3, h1_nc⟩ := B0145_spec' hS hh1
  obtain ⟨hsa, hsb, hsc, hsd⟩ := walk_shift_ends hS hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨_, hq'_lt, hp_le, hs_le, hp'_le, hs'_le⟩ := aa_basic_bounds hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  have hDDN_a : ![a₁ - 1, 0, 0] ∈ D_DN g F δ :=
    (lemma_6_1_6axis_proved hS D.hK hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK).2.2.1.1.2.2.1
  have ⟨hP2, hP2', hq'_no0, hq'_no4⟩ :
      ![β₁ + D.p, D.q, ε₁ + D.s] ∈ Z_UP g (F - δ) ∧
      ![β₁ + D.p', D.q', ε₁ + D.s'] ∈ Z_DN g (F + δ) ∧
      ¬ IntMem H ((D.q' * g 2 : ℕ) - (g 0 : ℤ)) ∧
      ¬ IntMem H ((D.q' * g 2 : ℕ) - (g 4 : ℤ)) := by
    obtain ⟨β₀, ε₀, _, _, _, huniq10, _, hP2, hP2', _, _, _, _, hq'_no0, hq'_no4, _⟩ :=
      lemma_7_1_aa_setup_proved hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
    have hβε : β₁ = β₀ ∧ ε₁ = ε₀ := by
      have h1 := huniq10 ![0, β₁, 0, 0, 0, ε₁] (by unfold weightedDegree; rw [Fin.sum_univ_six]; simpa using hW1)
      exact ⟨by have t := h1.2.1; simp at t; exact t, by have t := h1.2.2.2.2.2; simp at t; exact t⟩
    rcases hβε with ⟨rfl, rfl⟩
    exact ⟨hP2, hP2', hq'_no0, hq'_no4⟩
  have hs0 : g 1 = g 0 + δ := hS.step 0
  have hs1 : g 3 = g 2 + δ := hS.step 1
  have hs2 : g 5 = g 4 + δ := hS.step 2
  have hpqs : (D.p : ℤ) * g 1 + D.q * g 3 + D.s * g 5 = (h₁ : ℤ) - δ - g 3 := by
    have h := D.hpqs; unfold Z_UP dot3 gUp at h
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
  -- `(η₁ + 1) g 3 + δ = (β₁ + 1) g 1 + (ε₁ + 1) g 5 ∈ H`, so `D.q ≤ η₁ - 1`!
  have hη1_rel : ((η₁ + 1 : ℕ) : ℤ) * g 3 + δ = ((β₁ + 1 : ℕ) : ℤ) * g 1 + ((ε₁ + 1 : ℕ) : ℤ) * g 5 := by
    have hxe : γ₁ * g 2 + η₁ * g 3 = x₁ := hrepX1.2.2
    rw [hγ10, zero_mul, zero_add] at hxe
    have hxz : (η₁ : ℤ) * g 3 = x₁ := by exact_mod_cast hxe
    unfold W05 at hx1; push_cast at hW1 ⊢
    have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
    linarith only [hxz, hx1, hW1, hs0z]
  have hI_η1 : ![0, η₁ + 1, 0] ∈ I_UP H g δ := by
    unfold I_UP W_UP dot3 gUp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      zero_mul, zero_add, add_zero]
    refine ⟨(β₁ + 1) * g 1 + (ε₁ + 1) * g 5,
      by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 (β₁ + 1) 0 0 0 (ε₁ + 1), ?_⟩
    push_cast at hη1_rel ⊢; linarith only [hη1_rel]
  have hq_le_η1 : D.q ≤ η₁ := by
    by_contra hgt
    have hdom : ![0, η₁ + 1, 0] ∈ D_UP g F δ := ⟨_, hP2, fun t => by fin_cases t <;> simp <;> omega⟩
    exact ((proposition_2_4_z3dual_proved hS).1.1 ![0, η₁ + 1, 0]).mp hI_η1 hdom
  have hq_lt_η1 : D.q + 1 ≤ η₁ := by
    by_contra hgt
    have hq_eq : D.q = η₁ := by omega
    apply h1_nc 1 (by decide) 5 (by decide)
    refine ⟨(D.p + β₁) * g 1 + (D.s + ε₁) * g 5,
      by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 (D.p + β₁) 0 0 0 (D.s + ε₁), ?_⟩
    rw [hq_eq] at hpqs; push_cast at hη1_rel ⊢; linarith only [hpqs, hη1_rel]
  set B₀ := b₁ - D.p
  set D₀ := d₁ - D.s
  have hmaster : F = ((a₁ - 1 : ℕ) : ℤ) * g 0 + (B₀ : ℤ) * g 1 + ((K - 2 : ℕ) : ℤ) * g 2 +
      ((ηK : ℤ) - D.q) * g 3 + ((c₁ - 1 : ℕ) : ℤ) * g 4 + (D₀ : ℤ) * g 5 + ((K - 4 : ℕ) : ℤ) * δ := by
    have e10 : (a₁ : ℤ) * g 0 + b₁ * g 1 = h₁ := by exact_mod_cast hrep1_0.2.2
    have e12 : (c₁ : ℤ) * g 4 + d₁ * g 5 = h₁ := by exact_mod_cast hrep1_2.2.2
    have exK : (γK : ℤ) * g 2 + ηK * g 3 = xK := by exact_mod_cast hrepXK.2.2
    rw [hγK_eq] at exK
    have _cB : (B₀ : ℤ) = (b₁ : ℤ) - D.p := Nat.cast_sub hp_le
    have _cD : (D₀ : ℤ) = (d₁ : ℤ) - D.s := Nat.cast_sub hs_le
    have _ca : ((a₁ - 1 : ℕ) : ℤ) = (a₁ : ℤ) - 1 := by omega
    have _cc : ((c₁ - 1 : ℕ) : ℤ) = (c₁ : ℤ) - 1 := by omega
    have _cK1 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
    have _cK2 : ((K - 2 : ℕ) : ℤ) = (K : ℤ) - 2 := by omega
    have _cK4 : ((K - 4 : ℕ) : ℤ) = (K : ℤ) - 4 := by omega
    unfold W05 at hxK; push_cast at hxK ⊢
    simp only [_cB, _cD, _ca, _cc, _cK1, _cK2, _cK4,
      show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
      show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1,
      show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at e10 e12 exK hpqs hxK ⊢
    ring_nf at e10 e12 exK hpqs hxK ⊢; linarith only [e10, e12, exK, hpqs, hxK]
  by_cases hq_lt_ηK : D.q < ηK
  · -- `r < 0`: absorb `+(K - 4) δ` into `a₁ - 1` copies of `g 0 → g 1`!
    apply hS.symmetric.greatest_gap.1
    refine ⟨(a₁ - 1 - (K - 4)) * g 0 + (B₀ + (K - 4)) * g 1 + (K - 2) * g 2 +
        (ηK - D.q) * g 3 + (c₁ - 1) * g 4 + D₀ * g 5,
      linComb_mem hS _ _ _ _ _ _, ?_⟩
    have _ca : ((a₁ - 1 - (K - 4) : ℕ) : ℤ) = ((a₁ - 1 : ℕ) : ℤ) - ((K - 4 : ℕ) : ℤ) := by omega
    have _cη : ((ηK - D.q : ℕ) : ℤ) = (ηK : ℤ) - D.q := by omega
    have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
    push_cast; rw [_ca, _cη]; simp only [hs0z] at hmaster ⊢; ring_nf at hmaster ⊢; linarith only [hmaster]
  · set r := D.q - ηK
    have hr_le : r ≤ K - 2 := by omega
    have hmaster_r : F = ((a₁ - 1 : ℕ) : ℤ) * g 0 + (B₀ : ℤ) * g 1 + ((K - 2 - r : ℕ) : ℤ) * g 2 +
        ((c₁ - 1 : ℕ) : ℤ) * g 4 + (D₀ : ℤ) * g 5 - ((r : ℤ) + 4 - K) * δ := by
      have _cr : (r : ℤ) = (D.q : ℤ) - ηK := by omega
      have _cK2r : ((K - 2 - r : ℕ) : ℤ) = ((K - 2 : ℕ) : ℤ) - r := by omega
      have _cK4 : ((K - 4 : ℕ) : ℤ) = (K : ℤ) - 4 := by omega
      have hs1z : (g 3 : ℤ) = g 2 + δ := by exact_mod_cast hs1
      rw [_cK2r, _cr]; rw [_cK4] at hmaster; simp only [hs1z] at hmaster ⊢; ring_nf at hmaster ⊢; linarith only [hmaster]
    by_cases hr4 : r ≤ K - 4
    · apply hS.symmetric.greatest_gap.1
      refine ⟨(a₁ - 1 - (K - 4 - r)) * g 0 + (B₀ + (K - 4 - r)) * g 1 + (K - 2 - r) * g 2 +
          0 * g 3 + (c₁ - 1) * g 4 + D₀ * g 5,
        linComb_mem hS _ _ _ _ _ _, ?_⟩
      have _c1 : ((K - 4 - r : ℕ) : ℤ) = (K : ℤ) - 4 - r := by omega
      have _c2 : ((a₁ - 1 - (K - 4 - r) : ℕ) : ℤ) = ((a₁ - 1 : ℕ) : ℤ) - ((K - 4 - r : ℕ) : ℤ) := by omega
      have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
      push_cast; rw [_c2, _c1, zero_mul]; simp only [hs0z] at hmaster_r ⊢; ring_nf at hmaster_r ⊢; linarith only [hmaster_r]
    have hI_a1 : B₀ = 0 → ![a₁, 0, 0] ∈ I_DN H g δ := by
      intro hB0
      have hpeq : D.p = b₁ := by omega
      unfold I_DN W_DN dot3 gDn
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        zero_mul, add_zero]
      refine ⟨(D.q + 1) * g 3 + D.s * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 0 0 (D.q + 1) 0 D.s, ?_⟩
      have e10 : (a₁ : ℤ) * g 0 + b₁ * g 1 = h₁ := by exact_mod_cast hrep1_0.2.2
      rw [hpeq] at hpqs; push_cast; linarith only [e10, hpqs]
    have hI_c1 : D₀ = 0 → ![0, 0, c₁] ∈ I_DN H g δ := by
      intro hD0
      have hseq : D.s = d₁ := by omega
      unfold I_DN W_DN dot3 gDn
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        zero_mul, zero_add]
      refine ⟨D.p * g 1 + (D.q + 1) * g 3,
        by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 D.p 0 (D.q + 1) 0 0, ?_⟩
      have e12 : (c₁ : ℤ) * g 4 + d₁ * g 5 = h₁ := by exact_mod_cast hrep1_2.2.2
      rw [hseq] at hpqs; push_cast; linarith only [e12, hpqs]
    rcases (show r = K - 3 ∨ r = K - 2 by omega) with hr3 | hr2
    · by_cases hBD : 1 ≤ B₀ + D₀
      · apply hS.symmetric.greatest_gap.1
        by_cases hB1 : 1 ≤ B₀
        · refine ⟨a₁ * g 0 + (B₀ - 1) * g 1 + (K - 2 - r) * g 2 + 0 * g 3 + (c₁ - 1) * g 4 + D₀ * g 5,
            linComb_mem hS _ _ _ _ _ _, ?_⟩
          have _cB : ((B₀ - 1 : ℕ) : ℤ) = (B₀ : ℤ) - 1 := by omega
          have _ca : ((a₁ - 1 : ℕ) : ℤ) = (a₁ : ℤ) - 1 := by omega
          have _cr : (r : ℤ) = (K : ℤ) - 3 := by omega
          have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
          push_cast; rw [_cB, zero_mul]; rw [_ca, _cr] at hmaster_r
          simp only [hs0z] at hmaster_r ⊢; ring_nf at hmaster_r ⊢; linarith only [hmaster_r]
        · have hD1 : 1 ≤ D₀ := by omega
          refine ⟨(a₁ - 1) * g 0 + B₀ * g 1 + (K - 2 - r) * g 2 + 0 * g 3 + c₁ * g 4 + (D₀ - 1) * g 5,
            linComb_mem hS _ _ _ _ _ _, ?_⟩
          have _cD : ((D₀ - 1 : ℕ) : ℤ) = (D₀ : ℤ) - 1 := by omega
          have _cc : ((c₁ - 1 : ℕ) : ℤ) = (c₁ : ℤ) - 1 := by omega
          have _cr : (r : ℤ) = (K : ℤ) - 3 := by omega
          have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
          push_cast; rw [_cD, zero_mul]; rw [_cc, _cr] at hmaster_r
          simp only [hs2z] at hmaster_r ⊢; ring_nf at hmaster_r ⊢; linarith only [hmaster_r]
      · have hB0 : B₀ = 0 := by omega
        have hD0 : D₀ = 0 := by omega
        have hQ0Z : ![a₁ - 1, 1, c₁ - 1] ∈ Z_DN g (F + δ) := by
          change (((a₁ - 1) * g 0 + 1 * g 2 + (c₁ - 1) * g 4 : ℕ) : ℤ) = F + δ
          have _cr : (r : ℤ) = (K : ℤ) - 3 := by omega
          have _cK2r : K - 2 - r = 1 := by omega
          rw [hB0, hD0, _cK2r, _cr] at hmaster_r
          push_cast at hmaster_r ⊢; ring_nf at hmaster_r ⊢; linarith only [hmaster_r]
        have hu2'_le : β₁ + D.p' ≤ a₁ - 1 := by
          by_contra hgt
          have hdom : ![a₁, 0, 0] ∈ D_DN g F δ := ⟨_, hP2', fun t => by fin_cases t <;> simp <;> omega⟩
          exact ((proposition_2_4_z3dual_proved hS).1.2 ![a₁, 0, 0]).mp (hI_a1 hB0) hdom
        have hw2'_le : ε₁ + D.s' ≤ c₁ - 1 := by
          by_contra hgt
          have hdom : ![0, 0, c₁] ∈ D_DN g F δ := ⟨_, hP2', fun t => by fin_cases t <;> simp <;> omega⟩
          exact ((proposition_2_4_z3dual_proved hS).1.2 ![0, 0, c₁]).mp (hI_c1 hD0) hdom
        have hdiff : ((a₁ - 1 - (β₁ + D.p')) * g 0 + (c₁ - 1 - (ε₁ + D.s')) * g 4 : ℕ) + g 2 = D.q' * g 2 := by
          have h0 : ((a₁ - 1 : ℕ) : ℤ) * g 0 + g 2 + ((c₁ - 1 : ℕ) : ℤ) * g 4 = F + δ := by
            have h := hQ0Z; unfold Z_DN dot3 gDn at h
            simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
          have h2 : ((β₁ + D.p' : ℕ) : ℤ) * g 0 + D.q' * g 2 + ((ε₁ + D.s' : ℕ) : ℤ) * g 4 = F + δ := by
            have h := hP2'; unfold Z_DN dot3 gDn at h
            simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
          have hsub1 : (a₁ - 1 - (β₁ + D.p')) * g 0 + (β₁ + D.p') * g 0 = (a₁ - 1) * g 0 := by
            rw [← add_mul, Nat.sub_add_cancel hu2'_le]
          have hsub2 : (c₁ - 1 - (ε₁ + D.s')) * g 4 + (ε₁ + D.s') * g 4 = (c₁ - 1) * g 4 := by
            rw [← add_mul, Nat.sub_add_cancel hw2'_le]
          omega
        have hq'_pos : 1 ≤ D.q' := by
          by_contra h0; have hq0 : D.q' = 0 := by omega
          rw [hq0, zero_mul] at hdiff; have := hS.gen_pos 2; omega
        have hq'_eq1 : D.q' = 1 := by
          by_contra hne
          have hq'2 : 2 ≤ D.q' := by omega
          have hm2'_le : minMult3 (gDn g) 1 ≤ D.q' - 1 := by
            apply minMult3_le (r := ![a₁ - 1 - (β₁ + D.p'), 0, c₁ - 1 - (ε₁ + D.s')]) (by omega) (by simp)
            change (D.q' - 1) * g 2 = (a₁ - 1 - (β₁ + D.p')) * g 0 + 0 * g 2 + (c₁ - 1 - (ε₁ + D.s')) * g 4
            have : D.q' * g 2 = (D.q' - 1) * g 2 + g 2 := by
              have : D.q' = (D.q' - 1) + 1 := by omega
              conv_lhs => rw [this, add_mul, one_mul]
            omega
          omega
        rw [hq'_eq1, one_mul] at hdiff
        have h04 : (a₁ - 1 - (β₁ + D.p')) * g 0 + (c₁ - 1 - (ε₁ + D.s')) * g 4 = 0 :=
          Nat.add_right_cancel (by simpa only [zero_add] using hdiff)
        have h0z : (a₁ - 1 - (β₁ + D.p')) * g 0 = 0 := (Nat.add_eq_zero.mp h04).1
        have h4z : (c₁ - 1 - (ε₁ + D.s')) * g 4 = 0 := (Nat.add_eq_zero.mp h04).2
        have hu_sub : a₁ - 1 - (β₁ + D.p') = 0 := (mul_eq_zero.mp h0z).resolve_right (Nat.pos_iff_ne_zero.mp (hS.gen_pos 0))
        have hw_sub : c₁ - 1 - (ε₁ + D.s') = 0 := (mul_eq_zero.mp h4z).resolve_right (Nat.pos_iff_ne_zero.mp (hS.gen_pos 4))
        have hu_eq : β₁ + D.p' = a₁ - 1 := by
          have := Nat.sub_add_cancel hu2'_le; linarith only [this, hu_sub]
        have hw_eq : ε₁ + D.s' = c₁ - 1 := by
          have := Nat.sub_add_cancel hw2'_le; linarith only [this, hw_sub]
        have hp_pos : 1 ≤ D.p := by
          have := Nat.sub_add_cancel hp_le; dsimp only [B₀] at hB0; linarith only [this, hB0, hb1]
        have hs_pos : 1 ≤ D.s := by
          have := Nat.sub_add_cancel hs_le; dsimp only [D₀] at hD0; linarith only [this, hD0, hd1]
        have hp'_pos : 1 ≤ D.p' := by
          have ha := Nat.sub_add_cancel ha1; have hc := Nat.sub_add_cancel hc1
          linarith only [hu_eq, hw_eq, hsa, hsc, hp'_le, hs'_le, hsum, hK4, hK1, ha, hc, haK]
        have hs'_pos : 1 ≤ D.s' := by
          have ha := Nat.sub_add_cancel ha1; have hc := Nat.sub_add_cancel hc1
          linarith only [hu_eq, hw_eq, hsa, hsc, hp'_le, hs'_le, hsum, hK4, hK1, ha, hc, hcK]
        have hK3 := proposition_7_2_aa_interior_proved hS D hp_pos hs_pos hp'_pos hs'_pos
        linarith only [hK3, hK4]
    · have hmaster2 : F = ((a₁ - 1 : ℕ) : ℤ) * g 0 + ((b₁ - D.p : ℕ) : ℤ) * g 1 +
          ((c₁ - 1 : ℕ) : ℤ) * g 4 + ((d₁ - D.s : ℕ) : ℤ) * g 5 - 2 * δ := by
        have _cr : (r : ℤ) = (K : ℤ) - 2 := by rw [hr2]; exact Nat.cast_sub (by linarith only [hK4])
        have _cK2r : K - 2 - r = 0 := by rw [hr2, Nat.sub_self]
        rw [_cK2r, _cr] at hmaster_r
        push_cast at hmaster_r ⊢; ring_nf at hmaster_r ⊢; linarith only [hmaster_r]
      exact aa_gamma1_r2 hS D hK4 hrep1_0 hrep1_2 ha1 hb1 hc1 hd1 hsa hsc hp_le hs_le hp'_le hs'_le
        hsum h1_no3 hDDN_a hP2' hq'_no0 hq'_no4 hpqs hmaster2 hI_a1 hI_c1

/-- Lemma 7.3: Universal `X`-Kill and Boundary-Dual Positivity (dropping `IsJumpFree`). -/
theorem lemma_7_3_aa_uxkill_eta0_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K) (hK4 : 4 ≤ K)
    {β₁ ε₁ x₁ γ₁ η₁ xK γK ηK : ℕ}
    (hW1 : ((β₁ * g 1 + ε₁ * g 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ))
    (hsum : β₁ + ε₁ = K)
    (hx1 : (x₁ : ℤ) = W05 g F h₁) (hrepX1 : IsUnwrappedRep6 g 1 x₁ γ₁ η₁)
    (hxK : (xK : ℤ) = W05 g F (h₁ + (K - 1) * δ)) (hrepXK : IsUnwrappedRep6 g 1 xK γK ηK) :
    ((1 ≤ ηK → γK + 2 ≤ K + 1 →
        ∀ P ∈ Z_UP g (F - δ), P 0 ≤ β₁ + D.p ∧ P 2 ≤ ε₁ + D.s) ∧
     (1 ≤ γ₁ → η₁ + 2 ≤ K + 1 →
        ∀ Q ∈ Z_DN g (F + δ), Q 0 ≤ β₁ + D.p' ∧ Q 2 ≤ ε₁ + D.s')) ∧
    (1 ≤ ηK ∧ 1 ≤ γ₁) := by
  let g' := gSwap02 g
  have hS' : SixConstantStep H g' F δ := sixConstantStep_swap02 hS
  let D' := aa_swap02 hS D
  have hW1' : ((ε₁ * g' 1 + β₁ * g' 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g' 3 : ℤ) := by
    dsimp only [g']; rw [gSwap02_1, gSwap02_5, gSwap02_3]; push_cast at hW1 ⊢; linarith only [hW1]
  have hx1' : (x₁ : ℤ) = W05 g' F h₁ := by rw [swap02_W05 hS]; exact hx1
  have hxK' : (xK : ℤ) = W05 g' F (h₁ + (K - 1) * δ) := by rw [swap02_W05 hS]; exact hxK
  have hrepX1' : IsUnwrappedRep6 g' 1 x₁ γ₁ η₁ := swap02_rep1 hrepX1
  have hrepXK' : IsUnwrappedRep6 g' 1 xK γK ηK := swap02_rep1 hrepXK
  refine ⟨⟨fun hηK hγK P hPZ => ⟨aa_uxkill_up hS D hK4 hW1 hsum hxK hrepXK hηK hγK P hPZ, ?_⟩,
    fun hγ1 hη1 Q hQZ => ⟨aa_uxkill_dn hS D hK4 hW1 hsum hx1 hrepX1 hγ1 hη1 Q hQZ, ?_⟩⟩,
    ⟨aa_etaK_pos hS D hK4 hW1 hsum hx1 hrepX1 hxK hrepXK,
     aa_gamma1_pos hS D hK4 hW1 hsum hx1 hrepX1 hxK hrepXK⟩⟩
  · have h := aa_uxkill_up hS' D' hK4 hW1' (by omega) hxK' hrepXK' hηK hγK ![P 2, P 1, P 0] (swap02_ZUP hPZ)
    simpa [D', aa_swap02] using h
  · have h := aa_uxkill_dn hS' D' hK4 hW1' (by omega) hx1' hrepX1' hγ1 hη1 ![Q 2, Q 1, Q 0] (swap02_ZDN hQZ)
    simpa [D', aa_swap02] using h

/-! ### Lemma 7.4: Eliminating `K ≥ 4` When `g₂ = max(g₀, g₂, g₄)` -/

/-- Lemma 7.4: If `g 0 ≤ g 2` and `g 4 ≤ g 2`, every `AA` walk satisfies `K ≤ 3`. -/
theorem lemma_7_4_aa_xjump_g2_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K)
    (hg2 : g 0 ≤ g 2 ∧ g 4 ≤ g 2) :
    K ≤ 3 := by
  by_contra hK4; push Not at hK4
  have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by omega)
  have hcont := D.hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  obtain ⟨⟨a₁, b₁, hrep1_0, _, _⟩, ⟨c₁, d₁, hrep1_2, _, _⟩, ⟨x₁, γ₁, η₁, hx1, hrepX1⟩⟩ := B0145_reps' hS hh1
  obtain ⟨⟨aK, bK, hrepK_0, _, _⟩, ⟨cK, dK, hrepK_2, _, _⟩, ⟨xK, γK, ηK, hxK, hrepXK⟩⟩ := B0145_reps' hS hhK
  obtain ⟨β₁, ε₁, hsum, hW1, hWK, _⟩ := lemma_7_1_aa_setup_proved hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨hγ_sh, _⟩ := aa_x_linear_shift hS hcont hx1 hrepX1 hxK hrepXK
  obtain ⟨hηK, hγ1⟩ := (lemma_7_3_aa_uxkill_eta0_proved hS D hK4 hW1 hsum hx1 hrepX1 hxK hrepXK).2
  have hg02 : g 0 < g 2 := lt_of_le_of_ne hg2.1 (fun h => by have := hS.injective h; simp at this)
  have hg42 : g 4 < g 2 := lt_of_le_of_ne hg2.2 (fun h => by have := hS.injective h; simp at this)
  have hs1 : g 3 = g 2 + δ := hS.step 1
  have hs2 : g 5 = g 4 + δ := hS.step 2
  have heq : (γK + 2) * g 2 + (ηK - 1) * g 3 = (β₁ + 1) * g 0 + (ε₁ + 1) * g 4 := by
    have hxe : γK * g 2 + ηK * g 3 = xK := hrepXK.2.2
    have hηs : ηK * g 3 = (ηK - 1) * g 3 + g 3 := by
      have : ηK = (ηK - 1) + 1 := (Nat.sub_add_cancel hηK).symm
      conv_lhs => rw [this, add_mul, one_mul]
    have hz : (((γK + 2) * g 2 + (ηK - 1) * g 3 : ℕ) : ℤ) = (((β₁ + 1) * g 0 + (ε₁ + 1) * g 4 : ℕ) : ℤ) := by
      have hxez : (γK : ℤ) * g 2 + ηK * g 3 = xK := by exact_mod_cast hxe
      have hηz : (ηK : ℤ) * g 3 = ((ηK - 1 : ℕ) : ℤ) * g 3 + g 3 := by exact_mod_cast hηs
      have hs1z : (g 3 : ℤ) = g 2 + δ := by exact_mod_cast hs1
      have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
      unfold W05 at hxK; push_cast at hWK hxK ⊢; linarith only [hxez, hηz, hxK, hWK, hs1z, hs2z]
    exact_mod_cast hz
  have hlhs : (K + 2) * g 2 ≤ (γK + 2) * g 2 + (ηK - 1) * g 3 := by
    have h1 : (ηK - 1) * g 2 ≤ (ηK - 1) * g 3 := Nat.mul_le_mul_left _ (by omega)
    have h2 : K + 2 ≤ (γK + 2) + (ηK - 1) := by omega
    have h3 : (K + 2) * g 2 ≤ ((γK + 2) + (ηK - 1)) * g 2 := Nat.mul_le_mul_right _ h2
    rw [add_mul] at h3; linarith only [h1, h3]
  have hrhs : (β₁ + 1) * g 0 + (ε₁ + 1) * g 4 < (K + 2) * g 2 := by
    have h1 : (β₁ + 1) * g 0 < (β₁ + 1) * g 2 := Nat.mul_lt_mul_of_pos_left hg02 (by omega)
    have h2 : (ε₁ + 1) * g 4 < (ε₁ + 1) * g 2 := Nat.mul_lt_mul_of_pos_left hg42 (by omega)
    have h3 : (K + 2) * g 2 = (β₁ + 1) * g 2 + (ε₁ + 1) * g 2 := by rw [← add_mul]; congr 1; omega
    omega
  omega


end BresinskyB.Proofs.Sec7
