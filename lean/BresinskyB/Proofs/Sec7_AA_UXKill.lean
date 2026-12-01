/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import BresinskyB.Proofs.Sec7_AA_Interior
import all Bresinsky.GeneratorGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Section 7 (Part 4): Universal `X`-Kill and `g₂ = max` Elimination (Lemmas 7.3–7.4)
-/

@[expose] public section

namespace BresinskyB.Proofs.Sec7

open Bresinsky BresinskyB BresinskyB.Proofs BresinskyB.Proofs.Sec6

/-! ### Jump-Free `X`-Shift (Corollary 2.3(1)) -/

set_option maxHeartbeats 800000 in
/-- If `X ∈ S₂₃` excludes all generators outside `{2, 3}` and `X = f₁ + m` with `m ∈ S₂₃ \ {0}`
(where `f₁ = c₂₃ g₂ - g₂ - g₃`), then `F = f₁` and `X = F + m`. -/
theorem x_not_above_f1 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {X m : ℕ}
    (hX_out : ∀ j : Fin 6, j ∉ matchedPair 1 → ¬ IntMem H ((X : ℤ) - (g j : ℤ)))
    (hm_pair : m ∈ pairSubmonoid6 g 1)
    (hXf1 : (X : ℤ) = ((cLo6 g 1 * g 2 : ℕ) : ℤ) - (g 2 : ℤ) - (g 3 : ℤ) + (m : ℤ)) :
    (X : ℤ) = F + (m : ℤ) := by
  set Γ := pairGcd6 g 1
  have hΓ_pos : 0 < Γ := pairGcd_pos (k := 3) hS 1
  have hΓ_dvd_2 : Γ ∣ g 2 := Nat.gcd_dvd_left _ _
  have hΓ_dvd_3 : Γ ∣ g 3 := Nat.gcd_dvd_right _ _
  have hΓ_dvd_δ : Γ ∣ δ := by
    have h := pairGcd_eq_gcd_delta (k := 3) hS 1
    change Γ = Nat.gcd (g 2) δ at h
    rw [h]; exact Nat.gcd_dvd_right _ _
  have hpair_sub_H : pairSubmonoid6 g 1 ≤ H := pairSubmonoid_le_H (k := 3) hS 1
  have hpair_dvd : ∀ y ∈ pairSubmonoid6 g 1, Γ ∣ y := by
    intro y hy
    obtain ⟨a, b, rfl⟩ := (mem_pairSubmonoid_iff (k := 3) g 1).mp hy
    change Γ ∣ a * g 2 + b * g 3
    exact dvd_add (dvd_mul_of_dvd_right hΓ_dvd_2 a) (dvd_mul_of_dvd_right hΓ_dvd_3 b)
  let Ftilde : ℤ := ((cLo6 g 1 * g 2 : ℕ) : ℤ) - (g 2 : ℤ) - (g 3 : ℤ)
  have hFtilde_dvd : (Γ : ℤ) ∣ Ftilde := by
    have h1 : (Γ : ℤ) ∣ ((cLo6 g 1 * g 2 : ℕ) : ℤ) := by
      exact_mod_cast dvd_mul_of_dvd_right hΓ_dvd_2 (cLo6 g 1)
    exact dvd_sub (dvd_sub h1 (by exact_mod_cast hΓ_dvd_2)) (by exact_mod_cast hΓ_dvd_3)
  -- Step 1: `H ∩ Γℤ = S₂₃`
  have hcap : ∀ z : ℕ, Γ ∣ z → (z ∈ H ↔ z ∈ pairSubmonoid6 g 1) := by
    intro z hzΓ
    refine ⟨fun hzH => ?_, fun hzP => hpair_sub_H hzP⟩
    by_contra hnot
    have hnot_z : ¬ IntMem (pairSubmonoid6 g 1) (z : ℤ) :=
      fun h => hnot (intMem_natCast_iff.mp h)
    have hsym := (sylvester_pair_symm (k := 3) hS 1 (by exact_mod_cast hzΓ)).mp hnot_z
    obtain ⟨v, hv_pair, hveq⟩ := hsym
    change (v : ℤ) = Ftilde - (z : ℤ) at hveq
    obtain ⟨xp, xr, hxp, hxr, rfl⟩ := decomp_pair_outside (k := 3) hS 1 hzH
    have hxr_pos : 0 < xr := by
      by_contra h0; have hz0 : xr = 0 := by omega
      rw [hz0, add_zero] at hnot; exact hnot hxp
    obtain ⟨j, hj_out, hgj_le, hsub_xr⟩ := exists_gen_of_mem_outside_closure (k := 3) hS 1 hxr hxr_pos
    apply hX_out j hj_out
    refine ⟨xp + (xr - g j) + v + m,
      H.add_mem (H.add_mem (H.add_mem (hpair_sub_H hxp) hsub_xr) (hpair_sub_H hv_pair)) (hpair_sub_H hm_pair), ?_⟩
    have hX_eq : (X : ℤ) = Ftilde + (m : ℤ) := hXf1
    have : ((xr - g j : ℕ) : ℤ) = (xr : ℤ) - (g j : ℤ) := Nat.cast_sub hgj_le
    push_cast at hveq ⊢; rw [this]; linarith only [hX_eq, hveq]
  have hFtilde_not_pair : ¬ IntMem (pairSubmonoid6 g 1) Ftilde :=
    (sylvester_pair_symm (k := 3) hS 1 hFtilde_dvd).mpr (by
      change IntMem (pairSubmonoid6 g 1) (Ftilde - Ftilde)
      rw [sub_self]; exact ⟨0, AddSubmonoid.zero_mem _, rfl⟩)
  have hFtilde_not_H : ¬ IntMem H Ftilde := by
    rintro ⟨y, hyH, hyeq⟩
    have hyΓ : Γ ∣ y := by exact_mod_cast (hyeq ▸ hFtilde_dvd)
    exact hFtilde_not_pair ⟨y, (hcap y hyΓ).mp hyH, hyeq⟩
  -- Step 2: `Γ ∣ F`
  have hΓ_dvd_F : (Γ : ℤ) ∣ F := by
    by_contra hndvd
    have hcoset : ∀ z : ℤ, (Γ : ℤ) ∣ (F - z) →
        (IntMem H z ↔ IntMem (pairSubmonoid6 g 1) (z - (F - Ftilde))) := by
      intro z hdz
      have hiff1 : IntMem H z ↔ ¬ IntMem H (F - z) := hS.symmetric z
      have hiff2 : IntMem H (F - z) ↔ IntMem (pairSubmonoid6 g 1) (F - z) := by
        constructor
        · rintro ⟨w, hwH, hweq⟩
          have hwΓ : Γ ∣ w := by exact_mod_cast (hweq ▸ hdz)
          exact ⟨w, (hcap w hwΓ).mp hwH, hweq⟩
        · rintro ⟨w, hwP, hweq⟩
          exact ⟨w, hpair_sub_H hwP, hweq⟩
      rw [hiff1, hiff2, sylvester_pair_symm (k := 3) hS 1 hdz]
      have heq : ((cLo6 g 1 * g ⟨2 * (1 : Fin 3).val, by omega⟩ : ℕ) : ℤ) -
          (g ⟨2 * (1 : Fin 3).val, by omega⟩ : ℤ) - (g ⟨2 * (1 : Fin 3).val + 1, by omega⟩ : ℤ) - (F - z) =
          z - (F - Ftilde) := by
        change ((cLo6 g 1 * g 2 : ℕ) : ℤ) - (g 2 : ℤ) - (g 3 : ℤ) - (F - z) = z - (F - Ftilde)
        dsimp only [Ftilde]; ring
      rw [heq]
    have hymin_dvd : (Γ : ℤ) ∣ (F - (F - Ftilde)) := by simpa using hFtilde_dvd
    have hymin_H : IntMem H (F - Ftilde) := by
      apply (hcoset (F - Ftilde) hymin_dvd).mpr
      rw [sub_self]; exact ⟨0, AddSubmonoid.zero_mem _, rfl⟩
    obtain ⟨ymin, hymin_mem, hymin_eq⟩ := hymin_H
    have hymin_not_pair : ymin ∉ pairSubmonoid6 g 1 := by
      intro hp_mem
      have h1 : (Γ : ℤ) ∣ (ymin : ℤ) := by exact_mod_cast hpair_dvd ymin hp_mem
      have h2 : (Γ : ℤ) ∣ F := by
        have : F = (ymin : ℤ) + Ftilde := by linarith only [hymin_eq]
        rw [this]; exact dvd_add h1 hFtilde_dvd
      exact hndvd h2
    obtain ⟨xp, xr, hxp, hxr, hy_decomp⟩ := decomp_pair_outside (k := 3) hS 1 hymin_mem
    have hxr_pos : 0 < xr := by
      by_contra h0; have hz : xr = 0 := by omega
      rw [hz, add_zero] at hy_decomp; exact hymin_not_pair (hy_decomp ▸ hxp)
    obtain ⟨j, _, hgj_le, hsub_xr⟩ := exists_gen_of_mem_outside_closure (k := 3) hS 1 hxr hxr_pos
    have hsub_H : ymin - g j ∈ H := by
      have : ymin - g j = xp + (xr - g j) := by omega
      rw [this]; exact H.add_mem (hpair_sub_H hxp) hsub_xr
    let q : Fin 3 := ⟨j.val / 2, by omega⟩
    let jq0 : Fin 6 := ⟨2 * q.val, by omega⟩
    let jq1 : Fin 6 := ⟨2 * q.val + 1, by omega⟩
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
        have : F - ((ymin : ℤ) - (δ : ℤ)) = Ftilde + (δ : ℤ) := by linarith only [hymin_eq]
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
        have : F - ((ymin : ℤ) + (δ : ℤ)) = Ftilde - (δ : ℤ) := by linarith only [hymin_eq]
        rw [this]; exact dvd_sub hFtilde_dvd (by exact_mod_cast hΓ_dvd_δ)
      have hpair_p := (hcoset ((ymin : ℤ) + (δ : ℤ)) hdvd_p).mp hy_plus_δ
      have hδ_pair : IntMem (pairSubmonoid6 g 1) (δ : ℤ) := by
        have heq : ((ymin : ℤ) + (δ : ℤ)) - (F - Ftilde) = (δ : ℤ) := by linarith only [hymin_eq]
        rwa [heq] at hpair_p
      exact hS.delta_not_mem (hpair_sub_H (intMem_natCast_iff.mp hδ_pair))
  -- Step 3: `F = Ftilde`
  have hF_eq : F = Ftilde := by
    have hle1 : Ftilde ≤ F := hS.symmetric.greatest_gap.2 hFtilde_not_H
    have hF_not_pair : ¬ IntMem (pairSubmonoid6 g 1) F := fun hF =>
      hS.symmetric.greatest_gap.1 (by obtain ⟨w, hw, hwe⟩ := hF; exact ⟨w, hpair_sub_H hw, hwe⟩)
    have hdiff_mem := (sylvester_pair_symm (k := 3) hS 1 hΓ_dvd_F).mp hF_not_pair
    have hle2 : 0 ≤ Ftilde - F := by
      have : 0 ≤ ((cLo6 g 1 * g 2 : ℕ) : ℤ) - (g 2 : ℤ) - (g 3 : ℤ) - F := intMem_nonneg hdiff_mem
      simpa only [Ftilde] using this
    omega
  linarith only [hXf1, hF_eq]

/-- Strict no-wrap bounds `γ + 2 ≤ c₂₃` and `η + 2 ≤ c₃₂` for `X(h) = W05(h)` on `B0145`. -/
theorem x_strict_bounds {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h x γ η : ℕ}
    (hS : SixConstantStep H g F δ) (hh : h ∈ B0145 g)
    (hx : (x : ℤ) = W05 g F h) (hrepX : IsUnwrappedRep6 g 1 x γ η) :
    γ + 2 ≤ cLo6 g 1 ∧ η + 2 ≤ cHi6 g 1 := by
  obtain ⟨_, h0, h1, h4, h5, _, _, _⟩ := B0145_spec' hS hh
  obtain ⟨_, ⟨c, d, hrep2, _, hd⟩, _⟩ := B0145_reps' hS hh
  have hs0 : g 1 = g 0 + δ := hS.step 0
  have hs2 : g 5 = g 4 + δ := hS.step 2
  have hX_out : ∀ j : Fin 6, j ∉ matchedPair 1 → ¬ IntMem H ((x : ℤ) - (g j : ℤ)) := by
    intro j hj
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 4 ∨ j = 5 := by
      have hne2 : j ≠ 2 := fun h => hj (by subst h; decide)
      have hne3 : j ≠ 3 := fun h => hj (by subst h; decide)
      fin_cases j <;> simp at hne2 hne3 ⊢
    rcases hj_cases with rfl | rfl | rfl | rfl
    · intro hm; apply (hS.symmetric _).mp hm
      have : F - ((x : ℤ) - g 0) = (h : ℤ) - g 5 := by unfold W05 at hx; linarith only [hx]
      rw [this]; exact h5
    · intro hm; apply (hS.symmetric _).mp hm
      have : F - ((x : ℤ) - g 1) = (h : ℤ) - g 4 := by
        unfold W05 at hx; have : (g 1 : ℤ) + g 4 = g 0 + g 5 := by omega
        linarith only [hx, this]
      rw [this]; exact h4
    · intro hm; apply (hS.symmetric _).mp hm
      have : F - ((x : ℤ) - g 4) = (h : ℤ) - g 1 := by
        unfold W05 at hx; have : (g 1 : ℤ) + g 4 = g 0 + g 5 := by omega
        linarith only [hx, this]
      rw [this]; exact h1
    · intro hm; apply (hS.symmetric _).mp hm
      have : F - ((x : ℤ) - g 5) = (h : ℤ) - g 0 := by unfold W05 at hx; linarith only [hx]
      rw [this]; exact h0
  have hno_Fm : ∀ a b : ℕ, (x : ℤ) = F + ((a * g 2 + b * g 3 : ℕ) : ℤ) → False := by
    intro a b hxeq
    apply hS.gen_not_mem_others 0
    have e2 : c * g 4 + d * g 5 = h := hrep2.2.2
    have hg0_eq : g 0 = c * g 4 + (d - 1) * g 5 + a * g 2 + b * g 3 := by
      have hd1 : d * g 5 = (d - 1) * g 5 + g 5 := by
        have : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
        conv_lhs => rw [this, add_mul, one_mul]
      unfold W05 at hx; omega
    rw [hg0_eq]
    have hmem (idx : Fin 6) (hne : idx ≠ 0) : g idx ∈ AddSubmonoid.closure (g '' {j : Fin 6 | j ≠ 0}) :=
      AddSubmonoid.subset_closure ⟨idx, hne, rfl⟩
    exact AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _
      (AddSubmonoid.nsmul_mem _ (hmem 4 (by decide)) c)
      (AddSubmonoid.nsmul_mem _ (hmem 5 (by decide)) (d - 1)))
      (AddSubmonoid.nsmul_mem _ (hmem 2 (by decide)) a))
      (AddSubmonoid.nsmul_mem _ (hmem 3 (by decide)) b)
  have hxe : γ * g 2 + η * g 3 = x := hrepX.2.2
  have hγ_lt : γ < cLo6 g 1 := hrepX.1
  have hη_lt : η < cHi6 g 1 := hrepX.2.1
  constructor
  · by_contra hge
    have hγeq : γ + 1 = cLo6 g 1 := by omega
    have hXf1 : (x : ℤ) = ((cLo6 g 1 * g 2 : ℕ) : ℤ) - g 2 - g 3 + ((0 * g 2 + (η + 1) * g 3 : ℕ) : ℤ) := by
      have : x + g 2 + g 3 = cLo6 g 1 * g 2 + (η + 1) * g 3 := by
        rw [← hxe, ← hγeq]; ring
      omega
    have hm_pair : 0 * g 2 + (η + 1) * g 3 ∈ pairSubmonoid6 g 1 :=
      (mem_pairSubmonoid_iff (k := 3) g 1).mpr ⟨0, η + 1, rfl⟩
    have hFm := x_not_above_f1 hS hX_out hm_pair hXf1
    exact hno_Fm 0 (η + 1) hFm
  · by_contra hge
    have hηeq : η + 1 = cHi6 g 1 := by omega
    have hcmul : cLo6 g 1 * g 2 = cHi6 g 1 * g 3 := cLo_mul_eq_cHi_mul (k := 3) g 1
    have hXf1 : (x : ℤ) = ((cLo6 g 1 * g 2 : ℕ) : ℤ) - g 2 - g 3 + (((γ + 1) * g 2 + 0 * g 3 : ℕ) : ℤ) := by
      have : x + g 2 + g 3 = cLo6 g 1 * g 2 + (γ + 1) * g 2 := by
        rw [hcmul, ← hxe, ← hηeq]; ring
      omega
    have hm_pair : (γ + 1) * g 2 + 0 * g 3 ∈ pairSubmonoid6 g 1 :=
      (mem_pairSubmonoid_iff (k := 3) g 1).mpr ⟨γ + 1, 0, rfl⟩
    have hFm := x_not_above_f1 hS hX_out hm_pair hXf1
    exact hno_Fm (γ + 1) 0 hFm

/-- Along every contiguous walk in `B0145`, `W05` shifts linearly without wrap jumps:
`γK = γ₁ + (K - 1)` and `ηK + (K - 1) = η₁`. -/
theorem aa_x_linear_shift {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (hcont : IsContiguousWalk (B0145 g) δ h₁ K)
    {x₁ γ₁ η₁ xK γK ηK : ℕ}
    (hx1 : (x₁ : ℤ) = W05 g F h₁) (hrepX1 : IsUnwrappedRep6 g 1 x₁ γ₁ η₁)
    (hxK : (xK : ℤ) = W05 g F (h₁ + (K - 1) * δ)) (hrepXK : IsUnwrappedRep6 g 1 xK γK ηK) :
    γK = γ₁ + (K - 1) ∧ ηK + (K - 1) = η₁ := by
  have hs1 : g 3 = g 2 + δ := hS.step 1
  have hstep : ∀ r : ℕ, r < K →
      r ≤ η₁ ∧ ∀ xr γr ηr : ℕ, (xr : ℤ) = W05 g F (h₁ + r * δ) → IsUnwrappedRep6 g 1 xr γr ηr →
        γr = γ₁ + r ∧ ηr + r = η₁ := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨Nat.zero_le _, fun xr γr ηr hxr hrepxr => ?_⟩
      have hxeq : xr = x₁ := by
        simp only [zero_mul, add_zero] at hxr; omega
      rw [hxeq] at hrepxr
      obtain ⟨hγ, hη⟩ := unwrapped_unique hS 1 hrepxr hrepX1
      omega
    | succ m ih =>
      intro hmK
      obtain ⟨hm_le, ihm⟩ := ih (by omega)
      have hhm : h₁ + m * δ ∈ B0145 g := hcont.2 m (by omega)
      have hhm1 : h₁ + (m + 1) * δ ∈ B0145 g := hcont.2 (m + 1) hmK
      obtain ⟨xm, γm, ηm, hxm, hrepxm⟩ := (B0145_reps' hS hhm).2.2
      obtain ⟨xm1, γm1, ηm1, hxm1, hrepxm1⟩ := (B0145_reps' hS hhm1).2.2
      obtain ⟨hγm, hηm⟩ := ihm xm γm ηm hxm hrepxm
      obtain ⟨hγm_bd, _⟩ := x_strict_bounds hS hhm hxm hrepxm
      obtain ⟨_, hηm1_bd⟩ := x_strict_bounds hS hhm1 hxm1 hrepxm1
      have hdiff : (xm1 : ℤ) + (δ : ℤ) = (xm : ℤ) := by
        unfold W05 at hxm hxm1; push_cast at hxm hxm1 ⊢; linarith only [hxm, hxm1]
      have hηm_pos : 1 ≤ ηm := by
        by_contra h0
        have hη0 : ηm = 0 := by omega
        have em : γm * g 2 + ηm * g 3 = xm := hrepxm.2.2
        have em1 : γm1 * g 2 + ηm1 * g 3 = xm1 := hrepxm1.2.2
        rw [hη0, zero_mul, add_zero] at em
        have hmul : (ηm1 + 1) * g 3 = (γm + 1 - γm1) * g 2 := by
          have h1 : γm1 * g 2 + (ηm1 + 1) * g 3 = (γm + 1) * g 2 := by
            have hz : ((γm1 * g 2 + (ηm1 + 1) * g 3 : ℕ) : ℤ) = (((γm + 1) * g 2 : ℕ) : ℤ) := by
              have : (xm1 : ℤ) + δ = xm := hdiff
              have h3 : (g 3 : ℤ) = g 2 + δ := by exact_mod_cast hs1
              have hem : (γm : ℤ) * g 2 = xm := by exact_mod_cast em
              have hem1 : (γm1 : ℤ) * g 2 + ηm1 * g 3 = xm1 := by exact_mod_cast em1
              push_cast; linarith only [this, h3, hem, hem1]
            exact_mod_cast hz
          have hγlt : γm1 ≤ γm + 1 := by
            by_contra hgt
            have : (γm + 1) * g 2 < γm1 * g 2 := Nat.mul_lt_mul_of_pos_right (by omega) (hS.gen_pos 2)
            omega
          have hsub : (γm + 1) * g 2 = (γm + 1 - γm1) * g 2 + γm1 * g 2 := by
            have : γm + 1 = (γm + 1 - γm1) + γm1 := (Nat.sub_add_cancel hγlt).symm
            conv_lhs => rw [this, add_mul]
          omega
        obtain ⟨t, _, ht2⟩ := cLo_cHi_dvd_of_mul_eq' hS 1 (p := ((γm + 1 - γm1 : ℕ) : ℤ))
          (q := ((ηm1 + 1 : ℕ) : ℤ)) (by exact_mod_cast hmul.symm)
        push_cast at ht2
        have hc_pos : (0 : ℤ) < cHi6 g 1 := by exact_mod_cast cHi_pos (k := 3) hS 1
        have ht_pos : (1 : ℤ) ≤ t := by nlinarith only [ht2, hc_pos]
        have hle : (cHi6 g 1 : ℤ) ≤ (ηm1 : ℤ) + 1 := by nlinarith only [ht2, ht_pos, hc_pos]
        omega
      have hrepm1' : IsUnwrappedRep6 g 1 xm1 (γm + 1) (ηm - 1) := by
        refine ⟨show γm + 1 < cLo6 g 1 by omega, show ηm - 1 < cHi6 g 1 by have := hrepxm.2.1; change ηm < cHi6 g 1 at this; omega, ?_⟩
        change (γm + 1) * g 2 + (ηm - 1) * g 3 = xm1
        have em : γm * g 2 + ηm * g 3 = xm := hrepxm.2.2
        have hγs : (γm + 1) * g 2 = γm * g 2 + g 2 := by rw [add_mul, one_mul]
        have hηs : ηm * g 3 = (ηm - 1) * g 3 + g 3 := by
          have : ηm = (ηm - 1) + 1 := (Nat.sub_add_cancel hηm_pos).symm
          conv_lhs => rw [this, add_mul, one_mul]
        omega
      refine ⟨by omega, fun xr γr ηr hxr hrepxr => ?_⟩
      have hxeq : xr = xm1 := by omega
      rw [hxeq] at hrepxr
      obtain ⟨hγ, hη⟩ := unwrapped_unique (k := 3) hS 1 hrepxr hrepm1'
      omega
  exact (hstep (K - 1) (by have := hcont.1; omega)).2 xK γK ηK hxK hrepXK

theorem swap02_W05 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (h : ℕ) :
    W05 (gSwap02 g) F h = W05 g F h := by
  unfold W05
  rw [gSwap02_0, gSwap02_5]
  have hs0 : g 1 = g 0 + δ := hS.step 0
  have hs2 : g 5 = g 4 + δ := hS.step 2
  omega

theorem swap02_rep1 {g : Fin 6 → ℕ} {x γ η : ℕ} (hr : IsUnwrappedRep6 g 1 x γ η) :
    IsUnwrappedRep6 (gSwap02 g) 1 x γ η := by
  have hg2 : gSwap02 g 2 = g 2 := gSwap02_2 g
  have hg3 : gSwap02 g 3 = g 3 := gSwap02_3 g
  have hgcd : pairGcd6 (gSwap02 g) 1 = pairGcd6 g 1 := by
    unfold pairGcd6 pairGcd; change Nat.gcd (gSwap02 g 2) (gSwap02 g 3) = Nat.gcd (g 2) (g 3)
    rw [hg2, hg3]
  have hlo : cLo6 (gSwap02 g) 1 = cLo6 g 1 := by
    unfold cLo6 cLo; change gSwap02 g 3 / pairGcd6 (gSwap02 g) 1 = g 3 / pairGcd6 g 1
    rw [hg3, hgcd]
  have hhi : cHi6 (gSwap02 g) 1 = cHi6 g 1 := by
    unfold cHi6 cHi; change gSwap02 g 2 / pairGcd6 (gSwap02 g) 1 = g 2 / pairGcd6 g 1
    rw [hg2, hgcd]
  refine ⟨by change γ < cLo6 (gSwap02 g) 1; rw [hlo]; exact hr.1,
    by change η < cHi6 (gSwap02 g) 1; rw [hhi]; exact hr.2.1, ?_⟩
  change γ * gSwap02 g 2 + η * gSwap02 g 3 = x
  rw [hg2, hg3]; exact hr.2.2

/-! ### Lemma 7.3: Universal `X`-Kill and Boundary-Dual Positivity -/

/-- Part (1) UP `u`-exceeding kill: `1 ≤ ηK`, `γK + 2 ≤ K + 1` kills every `u`-exceeding UP corner. -/
theorem aa_uxkill_up {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K) (hK4 : 4 ≤ K)
    {β₁ ε₁ xK γK ηK : ℕ}
    (hW1 : ((β₁ * g 1 + ε₁ * g 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ))
    (hsum : β₁ + ε₁ = K)
    (hxK : (xK : ℤ) = W05 g F (h₁ + (K - 1) * δ)) (hrepXK : IsUnwrappedRep6 g 1 xK γK ηK)
    (hηK : 1 ≤ ηK) (hγK : γK + 2 ≤ K + 1) :
    ∀ P ∈ Z_UP g (F - δ), P 0 ≤ β₁ + D.p := by
  intro P hPZ
  by_contra hlt; push Not at hlt
  have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by omega)
  have hcont := D.hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  obtain ⟨⟨a₁, b₁, hrep1_0, ha1, hb1⟩, ⟨c₁, d₁, hrep1_2, hc1, hd1⟩, ⟨x₁, γ₁, η₁, hx1, hrepX1⟩⟩ :=
    B0145_reps' hS hh1
  obtain ⟨⟨aK, bK, hrepK_0, haK, hbK⟩, ⟨cK, dK, hrepK_2, hcK, hdK⟩, _⟩ := B0145_reps' hS hhK
  obtain ⟨hsa, hsb, hsc, hsd⟩ := walk_shift_ends hS hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨_, _, hp_le, hs_le, _, _⟩ := aa_basic_bounds hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  have hm1_bd : bK + 1 ≤ minMult3 (gUp g) 0 :=
    (lemma_6_1_6axis_proved hS D.hK hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK).2.1.1
  have ⟨hWK, hq_no5, hnot_bd, xu, r₁, hxu1, hr1_rel, hr1_1, hr1_2, hP_eq⟩ :
      ((β₁ * g 0 + ε₁ * g 4 : ℕ) : ℤ) = F - ((h₁ + (K - 1) * δ : ℕ) : ℤ) + (g 2 : ℤ) ∧
      ¬ IntMem H ((D.q * g 3 : ℕ) - (g 5 : ℤ)) ∧
      ¬ (cK = 1 ∧ β₁ = 0 ∧ D.s = d₁) ∧
      ∃ (xu : ℕ) (r₁ : Fin 3 → ℕ), 1 ≤ xu ∧ IsHerzogRel3 (gUp g) 0 r₁ ∧ 1 ≤ r₁ 1 ∧ 1 ≤ r₁ 2 ∧
        ∀ t : Fin 3, (P t : ℤ) = (![β₁ + D.p, D.q, ε₁ + D.s] t : ℤ) - xu * herzogVec3 (gUp g) 0 r₁ t := by
    obtain ⟨β₀, ε₀, _, _, hWK0, huniq10, _, _, _, _, _, _, hq_no5, _, _, _, _, hnot_bd, _, _, _, hexceed⟩ :=
      lemma_7_1_aa_setup_proved hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
    have hβε : β₁ = β₀ ∧ ε₁ = ε₀ := by
      have h1 := huniq10 ![0, β₁, 0, 0, 0, ε₁] (by unfold weightedDegree; rw [Fin.sum_univ_six]; simpa using hW1)
      exact ⟨by have t := h1.2.1; simp at t; exact t, by have t := h1.2.2.2.2.2; simp at t; exact t⟩
    rcases hβε with ⟨rfl, rfl⟩
    obtain ⟨_, _, xu, r₁, h⟩ := hexceed P hPZ hlt
    exact ⟨hWK0, hq_no5, hnot_bd, xu, r₁, h⟩
  have hr1_1_le : r₁ 1 ≤ D.q := by
    have h := hP_eq 1
    simp only [herzogVec3, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h
    have h1 : (r₁ 1 : ℤ) ≤ (xu : ℤ) * r₁ 1 := by nlinarith only [hxu1, hr1_1]
    have h2 : (0 : ℤ) ≤ P 1 := by positivity
    have : (r₁ 1 : ℤ) ≤ D.q := by linarith only [h, h1, h2]
    exact_mod_cast this
  have hr1_2_le : r₁ 2 ≤ ε₁ + D.s := by
    have h := hP_eq 2
    simp only [herzogVec3, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    have h1 : (r₁ 2 : ℤ) ≤ (xu : ℤ) * r₁ 2 := by nlinarith only [hxu1, hr1_2]
    have h2 : (0 : ℤ) ≤ P 2 := by positivity
    have : (r₁ 2 : ℤ) ≤ ((ε₁ + D.s : ℕ) : ℤ) := by linarith only [h, h1, h2]
    exact_mod_cast this
  have hs0 : g 1 = g 0 + δ := hS.step 0
  have hs1 : g 3 = g 2 + δ := hS.step 1
  have hs2 : g 5 = g 4 + δ := hS.step 2
  set A := γK + 2
  set B := ηK - 1
  set t₁ := K + 2 - A
  have ht1_lo : 1 ≤ t₁ := by omega
  have ht1_hi : t₁ ≤ K := by omega
  have hAB_eq : (A + B) * g 3 + t₁ * δ = (β₁ + 1) * g 1 + (ε₁ + 1) * g 5 := by
    have hxe : γK * g 2 + ηK * g 3 = xK := hrepXK.2.2
    have hηs : ηK * g 3 = B * g 3 + g 3 := by
      have : ηK = B + 1 := (Nat.sub_add_cancel hηK).symm
      conv_lhs => rw [this, add_mul, one_mul]
    have hAB_z : ((A + B : ℕ) : ℤ) * g 3 + t₁ * δ = ((β₁ + 1 : ℕ) : ℤ) * g 1 + ((ε₁ + 1 : ℕ) : ℤ) * g 5 := by
      have hxKz : (γK : ℤ) * g 2 + ηK * g 3 = xK := by exact_mod_cast hxe
      have hηz : (ηK : ℤ) * g 3 = B * g 3 + g 3 := by exact_mod_cast hηs
      have hA_z : (A : ℤ) = (γK : ℤ) + 2 := by push_cast [A]; ring
      have ht1_z : (t₁ : ℤ) = (β₁ : ℤ) + ε₁ + 2 - A := by
        have : t₁ + A = K + 2 := Nat.sub_add_cancel (by omega)
        have h1 : (t₁ : ℤ) + A = K + 2 := by exact_mod_cast this
        have h2 : (β₁ : ℤ) + ε₁ = K := by exact_mod_cast hsum
        linarith only [h1, h2]
      unfold W05 at hxK; push_cast at hWK hxK ⊢
      have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
      have hs1z : (g 3 : ℤ) = g 2 + δ := by exact_mod_cast hs1
      have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
      rw [hA_z, ht1_z] at *; simp only [hs0z, hs1z, hs2z] at hxKz hηz hWK hxK ⊢
      ring_nf at hxKz hηz hWK hxK ⊢; linarith only [hxKz, hηz, hWK, hxK]
    exact_mod_cast hAB_z
  -- `(A + B) g 3 - g 5 ∈ H` forces `D.q + 1 ≤ A + B`!
  have hAB_gt_q : D.q + 1 ≤ A + B := by
    by_contra hle; push Not at hle
    set t1a := min t₁ (β₁ + 1)
    set t1b := t₁ - t1a
    have ht1b_le : t1b ≤ ε₁ := by omega
    apply hq_no5
    refine ⟨t1a * g 0 + (β₁ + 1 - t1a) * g 1 + (D.q - (A + B)) * g 3 + t1b * g 4 + (ε₁ - t1b) * g 5,
      by simpa only [zero_mul, add_zero, zero_add] using
        linComb_mem hS t1a (β₁ + 1 - t1a) 0 (D.q - (A + B)) t1b (ε₁ - t1b), ?_⟩
    have hABz : ((A + B : ℕ) : ℤ) * g 3 + t₁ * δ = ((β₁ + 1 : ℕ) : ℤ) * g 1 + ((ε₁ + 1 : ℕ) : ℤ) * g 5 := by
      exact_mod_cast hAB_eq
    have _c1 : ((β₁ + 1 - t1a : ℕ) : ℤ) = (β₁ : ℤ) + 1 - t1a := by omega
    have _c2 : ((D.q - (A + B) : ℕ) : ℤ) = (D.q : ℤ) - (A + B) := by omega
    have _c3 : ((ε₁ - t1b : ℕ) : ℤ) = (ε₁ : ℤ) - t1b := by omega
    have _ct : (t1b : ℤ) = (t₁ : ℤ) - t1a := by omega
    push_cast at hABz ⊢; simp only [_c1, _c2, _c3, _ct,
      show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
      show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at hABz ⊢
    ring_nf at hABz ⊢; linarith only [hABz]
  have hr1_e : minMult3 (gUp g) 0 * g 1 = r₁ 1 * g 3 + r₁ 2 * g 5 := by
    have h := hr1_rel.2
    change minMult3 (gUp g) 0 * g 1 = r₁ 0 * g 1 + r₁ 1 * g 3 + r₁ 2 * g 5 at h
    rw [hr1_rel.1, zero_mul, zero_add] at h; exact h
  have e12 : (c₁ : ℤ) * g 4 + d₁ * g 5 = h₁ := by exact_mod_cast hrep1_2.2.2
  have hr1z : (minMult3 (gUp g) 0 : ℤ) * g 1 = r₁ 1 * g 3 + r₁ 2 * g 5 := by exact_mod_cast hr1_e
  have hABz : ((A + B : ℕ) : ℤ) * g 3 + t₁ * δ = ((β₁ + 1 : ℕ) : ℤ) * g 1 + ((ε₁ + 1 : ℕ) : ℤ) * g 5 := by
    exact_mod_cast hAB_eq
  apply hS.symmetric.greatest_gap.1
  by_cases hk : d₁ + t₁ ≤ r₁ 2 + 1
  · set k := r₁ 2 + 1 - (d₁ + t₁)
    have hk_le_m1 : k ≤ minMult3 (gUp g) 0 - 1 := by omega
    have hc1_ge : r₁ 2 + 1 ≤ c₁ + d₁ := by
      by_contra hgt
      have : cK = 1 ∧ β₁ = 0 ∧ D.s = d₁ := by omega
      exact hnot_bd this
    refine ⟨k * g 0 + (minMult3 (gUp g) 0 - 1 - k) * g 1 + (A + B - r₁ 1 - 1) * g 3 + (c₁ + d₁ - r₁ 2 - 1) * g 4,
      by simpa only [zero_mul, add_zero, zero_add] using
        linComb_mem hS k (minMult3 (gUp g) 0 - 1 - k) 0 (A + B - r₁ 1 - 1) (c₁ + d₁ - r₁ 2 - 1) 0, ?_⟩
    have _ck : (k : ℤ) = (r₁ 2 : ℤ) + 1 - d₁ - t₁ := by omega
    have _cm : ((minMult3 (gUp g) 0 - 1 - k : ℕ) : ℤ) = (minMult3 (gUp g) 0 : ℤ) - 1 - k := by omega
    have _c3 : ((A + B - r₁ 1 - 1 : ℕ) : ℤ) = (A : ℤ) + B - r₁ 1 - 1 := by omega
    have _c4 : ((c₁ + d₁ - r₁ 2 - 1 : ℕ) : ℤ) = (c₁ : ℤ) + d₁ - r₁ 2 - 1 := by omega
    push_cast at hW1 hABz ⊢
    simp only [_cm, _ck, _c3, _c4, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
      show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at e12 hr1z hW1 hABz ⊢
    ring_nf at e12 hr1z hW1 hABz ⊢; linarith only [e12, hr1z, hW1, hABz]
  · set k' := d₁ + t₁ - (r₁ 2 + 1)
    have ht1_le_c1 : t₁ ≤ c₁ := by omega
    refine ⟨(minMult3 (gUp g) 0 - 1) * g 1 + (A + B - r₁ 1 - 1) * g 3 + (c₁ - t₁) * g 4 + k' * g 5,
      by simpa only [zero_mul, add_zero, zero_add] using
        linComb_mem hS 0 (minMult3 (gUp g) 0 - 1) 0 (A + B - r₁ 1 - 1) (c₁ - t₁) k', ?_⟩
    have _cm : ((minMult3 (gUp g) 0 - 1 : ℕ) : ℤ) = (minMult3 (gUp g) 0 : ℤ) - 1 := by omega
    have _c3 : ((A + B - r₁ 1 - 1 : ℕ) : ℤ) = (A : ℤ) + B - r₁ 1 - 1 := by omega
    have _c4 : ((c₁ - t₁ : ℕ) : ℤ) = (c₁ : ℤ) - t₁ := by omega
    have _ck : (k' : ℤ) = (d₁ : ℤ) + t₁ - r₁ 2 - 1 := by omega
    push_cast at hW1 hABz ⊢
    simp only [_cm, _c3, _c4, _ck, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
      show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at e12 hr1z hW1 hABz ⊢
    ring_nf at e12 hr1z hW1 hABz ⊢; linarith only [e12, hr1z, hW1, hABz]

/-- Part (1) DN `u'`-exceeding kill (exact parity mirror of `aa_uxkill_up`). -/
theorem aa_uxkill_dn {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K) (hK4 : 4 ≤ K)
    {β₁ ε₁ x₁ γ₁ η₁ : ℕ}
    (hW1 : ((β₁ * g 1 + ε₁ * g 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ))
    (hsum : β₁ + ε₁ = K)
    (hx1 : (x₁ : ℤ) = W05 g F h₁) (hrepX1 : IsUnwrappedRep6 g 1 x₁ γ₁ η₁)
    (hγ1 : 1 ≤ γ₁) (hη1 : η₁ + 2 ≤ K + 1) :
    ∀ Q ∈ Z_DN g (F + δ), Q 0 ≤ β₁ + D.p' := by
  intro Q hQZ
  by_contra hlt; push Not at hlt
  have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by omega)
  have hcont := D.hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  obtain ⟨⟨a₁, b₁, hrep1_0, ha1, hb1⟩, ⟨c₁, d₁, hrep1_2, hc1, hd1⟩, _⟩ := B0145_reps' hS hh1
  obtain ⟨⟨aK, bK, hrepK_0, haK, hbK⟩, ⟨cK, dK, hrepK_2, hcK, hdK⟩, ⟨xK, γK, ηK, hxK, hrepXK⟩⟩ :=
    B0145_reps' hS hhK
  obtain ⟨hsa, hsb, hsc, hsd⟩ := walk_shift_ends hS hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨_, _, _, _, hp'_le, hs'_le⟩ := aa_basic_bounds hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  have hm0'_bd : a₁ + 1 ≤ minMult3 (gDn g) 0 :=
    (lemma_6_1_6axis_proved hS D.hK hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK).2.1.2.2.1
  have ⟨hWK, hq'_no4⟩ :
      ((β₁ * g 0 + ε₁ * g 4 : ℕ) : ℤ) = F - ((h₁ + (K - 1) * δ : ℕ) : ℤ) + (g 2 : ℤ) ∧
      ¬ IntMem H ((D.q' * g 2 : ℕ) - (g 4 : ℤ)) := by
    obtain ⟨β₀, ε₀, _, _, hWK0, huniq10, _, _, _, _, _, _, _, _, hq'_no4, _⟩ :=
      lemma_7_1_aa_setup_proved hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
    have hβε : β₁ = β₀ ∧ ε₁ = ε₀ := by
      have h1 := huniq10 ![0, β₁, 0, 0, 0, ε₁] (by unfold weightedDegree; rw [Fin.sum_univ_six]; simpa using hW1)
      exact ⟨by have t := h1.2.1; simp at t; exact t, by have t := h1.2.2.2.2.2; simp at t; exact t⟩
    rcases hβε with ⟨rfl, rfl⟩
    exact ⟨hWK0, hq'_no4⟩
  obtain ⟨_, _, xu, r'₀, hxu1, hr'0_rel, hr'0_1, hr'0_2, hQ_eq⟩ :=
    aa_dn_exceeding_corner hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2 hW1 hsum hQZ hlt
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
  have hr'0_1_le : r'₀ 1 ≤ D.q' := by
    have h := hQ_eq 1
    simp only [herzogVec3, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h
    have h1 : (r'₀ 1 : ℤ) ≤ (xu : ℤ) * r'₀ 1 := by nlinarith only [hxu1, hr'0_1]
    have h2 : (0 : ℤ) ≤ Q 1 := by positivity
    have : (r'₀ 1 : ℤ) ≤ D.q' := by linarith only [h, h1, h2]
    exact_mod_cast this
  have hr'0_2_le : r'₀ 2 ≤ ε₁ + D.s' := by
    have h := hQ_eq 2
    simp only [herzogVec3, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    have h1 : (r'₀ 2 : ℤ) ≤ (xu : ℤ) * r'₀ 2 := by nlinarith only [hxu1, hr'0_2]
    have h2 : (0 : ℤ) ≤ Q 2 := by positivity
    have : (r'₀ 2 : ℤ) ≤ ((ε₁ + D.s' : ℕ) : ℤ) := by linarith only [h, h1, h2]
    exact_mod_cast this
  have hs0 : g 1 = g 0 + δ := hS.step 0
  have hs1 : g 3 = g 2 + δ := hS.step 1
  have hs2 : g 5 = g 4 + δ := hS.step 2
  set A' := γ₁ - 1
  set B' := η₁ + 2
  set t₁' := K + 2 - B'
  have ht1'_lo : 1 ≤ t₁' := by omega
  have ht1'_hi : t₁' ≤ K := by omega
  have hAB'_eq : (A' + B') * g 2 = (β₁ + 1) * g 0 + (ε₁ + 1) * g 4 + t₁' * δ := by
    have hxe : γ₁ * g 2 + η₁ * g 3 = x₁ := hrepX1.2.2
    have hγs : γ₁ * g 2 = A' * g 2 + g 2 := by
      have : γ₁ = A' + 1 := (Nat.sub_add_cancel hγ1).symm
      conv_lhs => rw [this, add_mul, one_mul]
    have hAB_z : ((A' + B' : ℕ) : ℤ) * g 2 = ((β₁ + 1 : ℕ) : ℤ) * g 0 + ((ε₁ + 1 : ℕ) : ℤ) * g 4 + t₁' * δ := by
      have hx1z : (γ₁ : ℤ) * g 2 + η₁ * g 3 = x₁ := by exact_mod_cast hxe
      have hγz : (γ₁ : ℤ) * g 2 = A' * g 2 + g 2 := by exact_mod_cast hγs
      have hB_z : (B' : ℤ) = (η₁ : ℤ) + 2 := by push_cast [B']; ring
      have ht1_z : (t₁' : ℤ) = (β₁ : ℤ) + ε₁ + 2 - B' := by
        have : t₁' + B' = K + 2 := Nat.sub_add_cancel (by omega)
        have h1 : (t₁' : ℤ) + B' = K + 2 := by exact_mod_cast this
        have h2 : (β₁ : ℤ) + ε₁ = K := by exact_mod_cast hsum
        linarith only [h1, h2]
      unfold W05 at hx1; push_cast at hW1 ⊢
      have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
      have hs1z : (g 3 : ℤ) = g 2 + δ := by exact_mod_cast hs1
      have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
      rw [hB_z, ht1_z] at *; simp only [hs0z, hs1z, hs2z] at hx1z hγz hW1 hx1 ⊢
      ring_nf at hx1z hγz hW1 hx1 ⊢; linarith only [hx1z, hγz, hW1, hx1]
    exact_mod_cast hAB_z
  have hAB'_gt_q' : D.q' + 1 ≤ A' + B' := by
    by_contra hle; push Not at hle
    set t1a := min t₁' (β₁ + 1)
    set t1b := t₁' - t1a
    have ht1b_le : t1b ≤ ε₁ := by omega
    apply hq'_no4
    refine ⟨(β₁ + 1 - t1a) * g 0 + t1a * g 1 + (D.q' - (A' + B')) * g 2 + (ε₁ - t1b) * g 4 + t1b * g 5,
      by simpa only [zero_mul, add_zero, zero_add] using
        linComb_mem hS (β₁ + 1 - t1a) t1a (D.q' - (A' + B')) 0 (ε₁ - t1b) t1b, ?_⟩
    have hABz : ((A' + B' : ℕ) : ℤ) * g 2 = ((β₁ + 1 : ℕ) : ℤ) * g 0 + ((ε₁ + 1 : ℕ) : ℤ) * g 4 + t₁' * δ := by
      exact_mod_cast hAB'_eq
    have _c1 : ((β₁ + 1 - t1a : ℕ) : ℤ) = (β₁ : ℤ) + 1 - t1a := by omega
    have _c2 : ((D.q' - (A' + B') : ℕ) : ℤ) = (D.q' : ℤ) - (A' + B') := by omega
    have _c3 : ((ε₁ - t1b : ℕ) : ℤ) = (ε₁ : ℤ) - t1b := by omega
    have _ct : (t1b : ℤ) = (t₁' : ℤ) - t1a := by omega
    push_cast at hABz ⊢; simp only [_c1, _c2, _c3, _ct,
      show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
      show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at hABz ⊢
    ring_nf at hABz ⊢; linarith only [hABz]
  have hr'0_e : minMult3 (gDn g) 0 * g 0 = r'₀ 1 * g 2 + r'₀ 2 * g 4 := by
    have h := hr'0_rel.2
    change minMult3 (gDn g) 0 * g 0 = r'₀ 0 * g 0 + r'₀ 1 * g 2 + r'₀ 2 * g 4 at h
    rw [hr'0_rel.1, zero_mul, zero_add] at h; exact h
  have eK2 : (cK : ℤ) * g 4 + dK * g 5 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_2.2.2
  have hr0z : (minMult3 (gDn g) 0 : ℤ) * g 0 = r'₀ 1 * g 2 + r'₀ 2 * g 4 := by exact_mod_cast hr'0_e
  have hABz : ((A' + B' : ℕ) : ℤ) * g 2 = ((β₁ + 1 : ℕ) : ℤ) * g 0 + ((ε₁ + 1 : ℕ) : ℤ) * g 4 + t₁' * δ := by
    exact_mod_cast hAB'_eq
  apply hS.symmetric.greatest_gap.1
  by_cases hk : cK + t₁' ≤ r'₀ 2 + 1
  · set k := r'₀ 2 + 1 - (cK + t₁')
    have hk_le_m0 : k ≤ minMult3 (gDn g) 0 - 1 := by omega
    have hdK_ge : r'₀ 2 + 1 ≤ cK + dK := by
      by_contra hgt
      have : d₁ = 1 ∧ β₁ = 0 ∧ D.s' = cK := by omega
      exact hnot_bd_dn this
    refine ⟨(minMult3 (gDn g) 0 - 1 - k) * g 0 + k * g 1 + (A' + B' - r'₀ 1 - 1) * g 2 + (cK + dK - r'₀ 2 - 1) * g 5,
      by simpa only [zero_mul, add_zero, zero_add] using
        linComb_mem hS (minMult3 (gDn g) 0 - 1 - k) k (A' + B' - r'₀ 1 - 1) 0 0 (cK + dK - r'₀ 2 - 1), ?_⟩
    have _ck : (k : ℤ) = (r'₀ 2 : ℤ) + 1 - cK - t₁' := by omega
    have _cm : ((minMult3 (gDn g) 0 - 1 - k : ℕ) : ℤ) = (minMult3 (gDn g) 0 : ℤ) - 1 - k := by omega
    have _c2 : ((A' + B' - r'₀ 1 - 1 : ℕ) : ℤ) = (A' : ℤ) + B' - r'₀ 1 - 1 := by omega
    have _c5 : ((cK + dK - r'₀ 2 - 1 : ℕ) : ℤ) = (cK : ℤ) + dK - r'₀ 2 - 1 := by omega
    push_cast at eK2 hWK hABz ⊢
    simp only [_cm, _ck, _c2, _c5, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
      show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at eK2 hr0z hWK hABz ⊢
    ring_nf at eK2 hr0z hWK hABz ⊢; linarith only [eK2, hr0z, hWK, hABz]
  · set k' := cK + t₁' - (r'₀ 2 + 1)
    have ht1'_le_dK : t₁' ≤ dK := by omega
    refine ⟨(minMult3 (gDn g) 0 - 1) * g 0 + (A' + B' - r'₀ 1 - 1) * g 2 + k' * g 4 + (dK - t₁') * g 5,
      by simpa only [zero_mul, add_zero, zero_add] using
        linComb_mem hS (minMult3 (gDn g) 0 - 1) 0 (A' + B' - r'₀ 1 - 1) 0 k' (dK - t₁'), ?_⟩
    have _cm : ((minMult3 (gDn g) 0 - 1 : ℕ) : ℤ) = (minMult3 (gDn g) 0 : ℤ) - 1 := by omega
    have _c2 : ((A' + B' - r'₀ 1 - 1 : ℕ) : ℤ) = (A' : ℤ) + B' - r'₀ 1 - 1 := by omega
    have _c5 : ((dK - t₁' : ℕ) : ℤ) = (dK : ℤ) - t₁' := by omega
    have _ck : (k' : ℤ) = (cK : ℤ) + t₁' - r'₀ 2 - 1 := by omega
    push_cast at eK2 hWK hABz ⊢
    simp only [_cm, _c2, _c5, _ck, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
      show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at eK2 hr0z hWK hABz ⊢
    ring_nf at eK2 hr0z hWK hABz ⊢; linarith only [eK2, hr0z, hWK, hABz]

set_option maxHeartbeats 1600000 in
/-- Part (2) first half: `1 ≤ ηK` for every `AA` walk of length `K ≥ 4`. -/
theorem aa_etaK_pos {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K) (hK4 : 4 ≤ K)
    {β₁ ε₁ x₁ γ₁ η₁ xK γK ηK : ℕ}
    (hW1 : ((β₁ * g 1 + ε₁ * g 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ))
    (hsum : β₁ + ε₁ = K)
    (hx1 : (x₁ : ℤ) = W05 g F h₁) (hrepX1 : IsUnwrappedRep6 g 1 x₁ γ₁ η₁)
    (hxK : (xK : ℤ) = W05 g F (h₁ + (K - 1) * δ)) (hrepXK : IsUnwrappedRep6 g 1 xK γK ηK) :
    1 ≤ ηK := by
  by_contra h0
  have hηK0 : ηK = 0 := by omega
  have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by omega)
  have hcont := D.hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  obtain ⟨hγ_sh, hη_sh⟩ := aa_x_linear_shift hS hcont hx1 hrepX1 hxK hrepXK
  have hη1_eq : η₁ = K - 1 := by omega
  obtain ⟨⟨a₁, b₁, hrep1_0, ha1, hb1⟩, ⟨c₁, d₁, hrep1_2, hc1, hd1⟩, _⟩ := B0145_reps' hS hh1
  obtain ⟨⟨aK, bK, hrepK_0, haK, hbK⟩, ⟨cK, dK, hrepK_2, hcK, hdK⟩, _⟩ := B0145_reps' hS hhK
  obtain ⟨_, _, _, _, _, hK_no2, _, hK_nc⟩ := B0145_spec' hS hhK
  obtain ⟨hsa, hsb, hsc, hsd⟩ := walk_shift_ends hS hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨hq_lt, _, hp_le, hs_le, hp'_le, hs'_le⟩ := aa_basic_bounds hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  have hDUP_b : ![bK - 1, 0, 0] ∈ D_UP g F δ :=
    (lemma_6_1_6axis_proved hS D.hK hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK).2.2.1.1.1
  have ⟨hWK, hP2, hP2', hq_no1, hq_no5⟩ :
      ((β₁ * g 0 + ε₁ * g 4 : ℕ) : ℤ) = F - ((h₁ + (K - 1) * δ : ℕ) : ℤ) + (g 2 : ℤ) ∧
      ![β₁ + D.p, D.q, ε₁ + D.s] ∈ Z_UP g (F - δ) ∧
      ![β₁ + D.p', D.q', ε₁ + D.s'] ∈ Z_DN g (F + δ) ∧
      ¬ IntMem H ((D.q * g 3 : ℕ) - (g 1 : ℤ)) ∧
      ¬ IntMem H ((D.q * g 3 : ℕ) - (g 5 : ℤ)) := by
    obtain ⟨β₀, ε₀, _, _, hWK0, huniq10, _, hP2, hP2', _, _, hq_no1, hq_no5, _⟩ :=
      lemma_7_1_aa_setup_proved hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
    have hβε : β₁ = β₀ ∧ ε₁ = ε₀ := by
      have h1 := huniq10 ![0, β₁, 0, 0, 0, ε₁] (by unfold weightedDegree; rw [Fin.sum_univ_six]; simpa using hW1)
      exact ⟨by have t := h1.2.1; simp at t; exact t, by have t := h1.2.2.2.2.2; simp at t; exact t⟩
    rcases hβε with ⟨rfl, rfl⟩
    exact ⟨hWK0, hP2, hP2', hq_no1, hq_no5⟩
  have hs0 : g 1 = g 0 + δ := hS.step 0
  have hs1 : g 3 = g 2 + δ := hS.step 1
  have hs2 : g 5 = g 4 + δ := hS.step 2
  have hpqs' : (D.p' : ℤ) * g 0 + D.q' * g 2 + D.s' * g 4 = ((h₁ + K * δ : ℕ) : ℤ) - g 2 := by
    have h := D.hpqs'; unfold Z_DN dot3 gDn at h
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
  -- `(γK + 1) g 2 - δ = (β₁ + 1) g 0 + (ε₁ + 1) g 4 ∈ H`, so `D.q' ≤ γK - 1`!
  have hγK_rel : ((γK + 1 : ℕ) : ℤ) * g 2 - δ = ((β₁ + 1 : ℕ) : ℤ) * g 0 + ((ε₁ + 1 : ℕ) : ℤ) * g 4 := by
    have hxe : γK * g 2 + ηK * g 3 = xK := hrepXK.2.2
    rw [hηK0, zero_mul, add_zero] at hxe
    have hxz : (γK : ℤ) * g 2 = xK := by exact_mod_cast hxe
    unfold W05 at hxK; push_cast at hWK hxK ⊢
    have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
    linarith only [hxz, hxK, hWK, hs2z]
  have hI_γK : ![0, γK + 1, 0] ∈ I_DN H g δ := by
    unfold I_DN W_DN dot3 gDn
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      zero_mul, zero_add, add_zero]
    refine ⟨(β₁ + 1) * g 0 + (ε₁ + 1) * g 4,
      by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (β₁ + 1) 0 0 0 (ε₁ + 1) 0, ?_⟩
    push_cast at hγK_rel ⊢; linarith only [hγK_rel]
  have hq'_le_γK : D.q' ≤ γK := by
    by_contra hgt
    have hdom : ![0, γK + 1, 0] ∈ D_DN g F δ := ⟨_, hP2', fun t => by fin_cases t <;> simp <;> omega⟩
    exact ((proposition_2_4_z3dual_proved hS).1.2 ![0, γK + 1, 0]).mp hI_γK hdom
  have hq'_lt_γK : D.q' + 1 ≤ γK := by
    by_contra hgt
    have hq'_eq : D.q' = γK := by omega
    apply hK_nc 0 (by decide) 4 (by decide)
    refine ⟨(D.p' + β₁) * g 0 + (D.s' + ε₁) * g 4,
      by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (D.p' + β₁) 0 0 0 (D.s' + ε₁) 0, ?_⟩
    have hKs : ((h₁ + K * δ : ℕ) : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) + δ := by
      have : (K - 1) * δ + δ = K * δ := by conv_rhs => rw [← hK1, add_mul, one_mul]
      omega
    rw [hq'_eq] at hpqs'; push_cast at hγK_rel hpqs' hKs ⊢; linarith only [hpqs', hγK_rel, hKs]
  set A₀ := aK - D.p'
  set C₀ := cK - D.s'
  -- Master identity: `F = A₀ g 0 + (bK - 1) g 1 + (γ₁ - D.q') g 2 + (K - 2) g 3 + C₀ g 4 + (dK - 1) g 5 - (K - 4) δ`!
  have hmaster : F = (A₀ : ℤ) * g 0 + ((bK - 1 : ℕ) : ℤ) * g 1 + ((γ₁ : ℤ) - D.q') * g 2 +
      ((K - 2 : ℕ) : ℤ) * g 3 + (C₀ : ℤ) * g 4 + ((dK - 1 : ℕ) : ℤ) * g 5 - ((K - 4 : ℕ) : ℤ) * δ := by
    have eK0 : (aK : ℤ) * g 0 + bK * g 1 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_0.2.2
    have eK2 : (cK : ℤ) * g 4 + dK * g 5 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_2.2.2
    have ex1 : (γ₁ : ℤ) * g 2 + η₁ * g 3 = x₁ := by exact_mod_cast hrepX1.2.2
    rw [hη1_eq] at ex1
    have _cA : (A₀ : ℤ) = (aK : ℤ) - D.p' := Nat.cast_sub hp'_le
    have _cC : (C₀ : ℤ) = (cK : ℤ) - D.s' := Nat.cast_sub hs'_le
    have _cb : ((bK - 1 : ℕ) : ℤ) = (bK : ℤ) - 1 := by omega
    have _cd : ((dK - 1 : ℕ) : ℤ) = (dK : ℤ) - 1 := by omega
    have _cK1 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
    have _cK2 : ((K - 2 : ℕ) : ℤ) = (K : ℤ) - 2 := by omega
    have _cK4 : ((K - 4 : ℕ) : ℤ) = (K : ℤ) - 4 := by omega
    unfold W05 at hx1; push_cast at eK0 eK2 hpqs' ⊢
    simp only [_cA, _cC, _cb, _cd, _cK1, _cK2, _cK4,
      show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0,
      show (g 3 : ℤ) = g 2 + δ by exact_mod_cast hs1,
      show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2] at eK0 eK2 ex1 hpqs' hx1 ⊢
    ring_nf at eK0 eK2 ex1 hpqs' hx1 ⊢; linarith only [eK0, eK2, ex1, hpqs', hx1]
  by_cases hq_lt_γ1 : D.q' < γ₁
  · -- `r < 0`: convert `K - 4` copies of `g 1 → g 0 + δ`!
    apply hS.symmetric.greatest_gap.1
    refine ⟨(A₀ + (K - 4)) * g 0 + (bK - 1 - (K - 4)) * g 1 + (γ₁ - D.q') * g 2 +
        (K - 2) * g 3 + C₀ * g 4 + (dK - 1) * g 5,
      linComb_mem hS _ _ _ _ _ _, ?_⟩
    have _cb : ((bK - 1 - (K - 4) : ℕ) : ℤ) = ((bK - 1 : ℕ) : ℤ) - ((K - 4 : ℕ) : ℤ) := by omega
    have _cg : ((γ₁ - D.q' : ℕ) : ℤ) = (γ₁ : ℤ) - D.q' := by omega
    have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
    push_cast; rw [_cb, _cg]; simp only [hs0z] at hmaster ⊢; ring_nf at hmaster ⊢; linarith only [hmaster]
  · set r := D.q' - γ₁
    have hr_le : r ≤ K - 2 := by omega
    have hmaster_r : F = (A₀ : ℤ) * g 0 + ((bK - 1 : ℕ) : ℤ) * g 1 + ((K - 2 - r : ℕ) : ℤ) * g 3 +
        (C₀ : ℤ) * g 4 + ((dK - 1 : ℕ) : ℤ) * g 5 + ((r : ℤ) + 4 - K) * δ := by
      have _cr : (r : ℤ) = (D.q' : ℤ) - γ₁ := by omega
      have _cK2r : ((K - 2 - r : ℕ) : ℤ) = ((K - 2 : ℕ) : ℤ) - r := by omega
      have _cK4 : ((K - 4 : ℕ) : ℤ) = (K : ℤ) - 4 := by omega
      have hs1z : (g 3 : ℤ) = g 2 + δ := by exact_mod_cast hs1
      rw [_cK2r, _cr]; rw [_cK4] at hmaster; simp only [hs1z] at hmaster ⊢; ring_nf at hmaster ⊢; linarith only [hmaster]
    -- Case 1: `r ≤ K - 4`
    by_cases hr4 : r ≤ K - 4
    · apply hS.symmetric.greatest_gap.1
      refine ⟨(A₀ + (K - 4 - r)) * g 0 + (bK - 1 - (K - 4 - r)) * g 1 + 0 * g 2 +
          (K - 2 - r) * g 3 + C₀ * g 4 + (dK - 1) * g 5,
        linComb_mem hS _ _ _ _ _ _, ?_⟩
      have _c1 : ((K - 4 - r : ℕ) : ℤ) = (K : ℤ) - 4 - r := by omega
      have _c2 : ((bK - 1 - (K - 4 - r) : ℕ) : ℤ) = ((bK - 1 : ℕ) : ℤ) - ((K - 4 - r : ℕ) : ℤ) := by omega
      have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
      push_cast; rw [_c2, _c1, zero_mul]; simp only [hs0z] at hmaster_r ⊢; ring_nf at hmaster_r ⊢; linarith only [hmaster_r]
    -- Helper: `p' = aK → ![bK, 0, 0] ∈ I_UP` and `s' = cK → ![0, 0, dK] ∈ I_UP`
    have hI_bK : A₀ = 0 → ![bK, 0, 0] ∈ I_UP H g δ := by
      intro hA0
      have hp'eq : D.p' = aK := by omega
      unfold I_UP W_UP dot3 gUp
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        zero_mul, add_zero]
      refine ⟨(D.q' + 1) * g 2 + D.s' * g 4,
        by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 0 (D.q' + 1) 0 D.s' 0, ?_⟩
      have eK0 : (aK : ℤ) * g 0 + bK * g 1 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_0.2.2
      have hKs : ((h₁ + K * δ : ℕ) : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) + δ := by
        have : (K - 1) * δ + δ = K * δ := by conv_rhs => rw [← hK1, add_mul, one_mul]
        omega
      rw [hp'eq] at hpqs'; push_cast; linarith only [eK0, hpqs', hKs]
    have hI_dK : C₀ = 0 → ![0, 0, dK] ∈ I_UP H g δ := by
      intro hC0
      have hs'eq : D.s' = cK := by omega
      unfold I_UP W_UP dot3 gUp
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        zero_mul, zero_add]
      refine ⟨D.p' * g 0 + (D.q' + 1) * g 2,
        by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS D.p' 0 (D.q' + 1) 0 0 0, ?_⟩
      have eK2 : (cK : ℤ) * g 4 + dK * g 5 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_2.2.2
      have hKs : ((h₁ + K * δ : ℕ) : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) + δ := by
        have : (K - 1) * δ + δ = K * δ := by conv_rhs => rw [← hK1, add_mul, one_mul]
        omega
      rw [hs'eq] at hpqs'; push_cast; linarith only [eK2, hpqs', hKs]
    rcases (show r = K - 3 ∨ r = K - 2 by omega) with hr3 | hr2
    · -- `r = K - 3`
      by_cases hAC : 1 ≤ A₀ + C₀
      · apply hS.symmetric.greatest_gap.1
        by_cases hA1 : 1 ≤ A₀
        · refine ⟨(A₀ - 1) * g 0 + bK * g 1 + 0 * g 2 + (K - 2 - r) * g 3 + C₀ * g 4 + (dK - 1) * g 5,
            linComb_mem hS _ _ _ _ _ _, ?_⟩
          have _cA : ((A₀ - 1 : ℕ) : ℤ) = (A₀ : ℤ) - 1 := by omega
          have _cb : ((bK - 1 : ℕ) : ℤ) = (bK : ℤ) - 1 := by omega
          have _cr : (r : ℤ) = (K : ℤ) - 3 := by omega
          have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
          push_cast; rw [_cA, zero_mul]; rw [_cb, _cr] at hmaster_r
          simp only [hs0z] at hmaster_r ⊢; ring_nf at hmaster_r ⊢; linarith only [hmaster_r]
        · have hC1 : 1 ≤ C₀ := by omega
          refine ⟨A₀ * g 0 + (bK - 1) * g 1 + 0 * g 2 + (K - 2 - r) * g 3 + (C₀ - 1) * g 4 + dK * g 5,
            linComb_mem hS _ _ _ _ _ _, ?_⟩
          have _cC : ((C₀ - 1 : ℕ) : ℤ) = (C₀ : ℤ) - 1 := by omega
          have _cd : ((dK - 1 : ℕ) : ℤ) = (dK : ℤ) - 1 := by omega
          have _cr : (r : ℤ) = (K : ℤ) - 3 := by omega
          have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
          push_cast; rw [_cC, zero_mul]; rw [_cd, _cr] at hmaster_r
          simp only [hs2z] at hmaster_r ⊢; ring_nf at hmaster_r ⊢; linarith only [hmaster_r]
      · -- `r = K - 3, A₀ = C₀ = 0` → `P₀ = ![bK - 1, 1, dK - 1] ∈ Z_UP(F - δ)` → `K = 4, p, s, p', s' ≥ 1` → Prop 7.2!
        have hA0 : A₀ = 0 := by omega
        have hC0 : C₀ = 0 := by omega
        have hP0Z : ![bK - 1, 1, dK - 1] ∈ Z_UP g (F - δ) := by
          change (((bK - 1) * g 1 + 1 * g 3 + (dK - 1) * g 5 : ℕ) : ℤ) = F - δ
          have _cr : (r : ℤ) = (K : ℤ) - 3 := by omega
          have _cK2r : K - 2 - r = 1 := by omega
          rw [hA0, hC0, _cK2r, _cr] at hmaster_r
          push_cast at hmaster_r ⊢; ring_nf at hmaster_r ⊢; linarith only [hmaster_r]
        have hu2_le : β₁ + D.p ≤ bK - 1 := by
          by_contra hgt
          have hdom : ![bK, 0, 0] ∈ D_UP g F δ := ⟨_, hP2, fun t => by fin_cases t <;> simp <;> omega⟩
          exact ((proposition_2_4_z3dual_proved hS).1.1 ![bK, 0, 0]).mp (hI_bK hA0) hdom
        have hw2_le : ε₁ + D.s ≤ dK - 1 := by
          by_contra hgt
          have hdom : ![0, 0, dK] ∈ D_UP g F δ := ⟨_, hP2, fun t => by fin_cases t <;> simp <;> omega⟩
          exact ((proposition_2_4_z3dual_proved hS).1.1 ![0, 0, dK]).mp (hI_dK hC0) hdom
        have hdiff : ((bK - 1 - (β₁ + D.p)) * g 1 + (dK - 1 - (ε₁ + D.s)) * g 5 : ℕ) + g 3 = D.q * g 3 := by
          have h0 : ((bK - 1 : ℕ) : ℤ) * g 1 + g 3 + ((dK - 1 : ℕ) : ℤ) * g 5 = F - δ := by
            have h := hP0Z; unfold Z_UP dot3 gUp at h
            simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
          have h2 : ((β₁ + D.p : ℕ) : ℤ) * g 1 + D.q * g 3 + ((ε₁ + D.s : ℕ) : ℤ) * g 5 = F - δ := by
            have h := hP2; unfold Z_UP dot3 gUp at h
            simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
          have hsub1 : (bK - 1 - (β₁ + D.p)) * g 1 + (β₁ + D.p) * g 1 = (bK - 1) * g 1 := by
            rw [← add_mul, Nat.sub_add_cancel hu2_le]
          have hsub2 : (dK - 1 - (ε₁ + D.s)) * g 5 + (ε₁ + D.s) * g 5 = (dK - 1) * g 5 := by
            rw [← add_mul, Nat.sub_add_cancel hw2_le]
          omega
        have hq_pos : 1 ≤ D.q := by
          by_contra h0; have hq0 : D.q = 0 := by omega
          rw [hq0, zero_mul] at hdiff; have := hS.gen_pos 3; omega
        have hq_eq1 : D.q = 1 := by
          by_contra hne
          have hq2 : 2 ≤ D.q := by omega
          have hm3_le : minMult3 (gUp g) 1 ≤ D.q - 1 := by
            apply minMult3_le (r := ![bK - 1 - (β₁ + D.p), 0, dK - 1 - (ε₁ + D.s)]) (by omega) (by simp)
            change (D.q - 1) * g 3 = (bK - 1 - (β₁ + D.p)) * g 1 + 0 * g 3 + (dK - 1 - (ε₁ + D.s)) * g 5
            have : D.q * g 3 = (D.q - 1) * g 3 + g 3 := by
              have : D.q = (D.q - 1) + 1 := by omega
              conv_lhs => rw [this, add_mul, one_mul]
            omega
          omega
        rw [hq_eq1, one_mul] at hdiff
        have hu_eq : β₁ + D.p = bK - 1 := by
          have := hS.gen_pos 1; by_contra hne; have : 1 * g 1 ≤ (bK - 1 - (β₁ + D.p)) * g 1 := Nat.mul_le_mul_right _ (by omega); omega
        have hw_eq : ε₁ + D.s = dK - 1 := by
          have := hS.gen_pos 5; by_contra hne; have : 1 * g 5 ≤ (dK - 1 - (ε₁ + D.s)) * g 5 := Nat.mul_le_mul_right _ (by omega); omega
        have hp_pos : 1 ≤ D.p := by omega
        have hs_pos : 1 ≤ D.s := by omega
        have hp'_pos : 1 ≤ D.p' := by omega
        have hs'_pos : 1 ≤ D.s' := by omega
        have hK3 := proposition_7_2_aa_interior_proved hS D hp_pos hs_pos hp'_pos hs'_pos
        omega
    · -- `r = K - 2`
      by_cases hAC2 : 2 ≤ A₀ + C₀
      · apply hS.symmetric.greatest_gap.1
        set jA := min 2 A₀
        set jC := 2 - jA
        have hjC_le : jC ≤ C₀ := by omega
        refine ⟨(A₀ - jA) * g 0 + (bK - 1 + jA) * g 1 + 0 * g 2 + (K - 2 - r) * g 3 + (C₀ - jC) * g 4 + (dK - 1 + jC) * g 5,
          linComb_mem hS _ _ _ _ _ _, ?_⟩
        have _cA : ((A₀ - jA : ℕ) : ℤ) = (A₀ : ℤ) - jA := by omega
        have _cC : ((C₀ - jC : ℕ) : ℤ) = (C₀ : ℤ) - jC := by omega
        have _cj : (jC : ℤ) = 2 - jA := by omega
        have _cr : (r : ℤ) = (K : ℤ) - 2 := by omega
        have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
        have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
        push_cast; rw [_cA, _cC, _cj, zero_mul]; rw [_cr] at hmaster_r
        simp only [hs0z, hs2z] at hmaster_r ⊢; ring_nf at hmaster_r ⊢; linarith only [hmaster_r]
      · by_cases hAC0 : A₀ + C₀ = 0
        · -- `A₀ = C₀ = 0` → `P ∈ Z_UP(F - δ)` covering `(bK - 1, 0, 0)` gives `hK - g 2 ∈ H`!
          have hA0 : A₀ = 0 := by omega
          have hC0 : C₀ = 0 := by omega
          obtain ⟨P, hPZ, hPdom⟩ := hDUP_b
          have hP0_ge : bK - 1 ≤ P 0 := by simpa using hPdom 0
          have hP0_le : P 0 ≤ bK - 1 := by
            by_contra hgt
            have hdom : ![bK, 0, 0] ∈ D_UP g F δ := ⟨P, hPZ, fun t => by fin_cases t <;> simp <;> omega⟩
            exact ((proposition_2_4_z3dual_proved hS).1.1 ![bK, 0, 0]).mp (hI_bK hA0) hdom
          have hP2_le : P 2 ≤ dK - 1 := by
            by_contra hgt
            have hdom : ![0, 0, dK] ∈ D_UP g F δ := ⟨P, hPZ, fun t => by fin_cases t <;> simp <;> omega⟩
            exact ((proposition_2_4_z3dual_proved hS).1.1 ![0, 0, dK]).mp (hI_dK hC0) hdom
          have hP0_eq : P 0 = bK - 1 := by omega
          have hP_dot : ((P 0 : ℕ) : ℤ) * g 1 + P 1 * g 3 + P 2 * g 5 = F - δ := by
            have h := hPZ; unfold Z_UP dot3 gUp at h; simpa using h
          have hrel : (P 1 : ℤ) * g 3 = ((dK - 1 - P 2 : ℕ) : ℤ) * g 5 + δ := by
            have _cr : (r : ℤ) = (K : ℤ) - 2 := by omega
            have _cK2r : K - 2 - r = 0 := by omega
            rw [hA0, hC0, _cK2r, _cr] at hmaster_r
            have _c5 : ((dK - 1 - P 2 : ℕ) : ℤ) = ((dK - 1 : ℕ) : ℤ) - P 2 := by omega
            rw [hP0_eq] at hP_dot; push_cast at hmaster_r hP_dot ⊢; rw [_c5]; ring_nf at hmaster_r ⊢; linarith only [hmaster_r, hP_dot]
          have hP1_pos : 1 ≤ P 1 := by
            by_contra h0; have hP10 : P 1 = 0 := by omega
            rw [hP10, Nat.cast_zero, zero_mul] at hrel
            have hnn : (0 : ℤ) ≤ ((dK - 1 - P 2 : ℕ) : ℤ) * g 5 := by positivity
            have hδp : (0 : ℤ) < δ := by exact_mod_cast hS.hδ
            linarith only [hrel, hnn, hδp]
          apply hK_no2
          refine ⟨(P 1 - 1) * g 3 + cK * g 4 + (P 2 + 1) * g 5,
            by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 0 0 (P 1 - 1) cK (P 2 + 1), ?_⟩
          have eK2 : (cK : ℤ) * g 4 + dK * g 5 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_2.2.2
          have _c1 : ((P 1 - 1 : ℕ) : ℤ) = (P 1 : ℤ) - 1 := by omega
          have _c5 : ((dK - 1 - P 2 : ℕ) : ℤ) = (dK : ℤ) - 1 - P 2 := by omega
          have hs1z : (g 3 : ℤ) = g 2 + δ := by exact_mod_cast hs1
          push_cast at hrel eK2 ⊢; rw [_c5] at hrel; rw [_c1]
          linarith only [eK2, hrel, hs1z]
        · -- `A₀ + C₀ = 1`
          have hcase : (A₀ = 0 ∧ C₀ = 1) ∨ (A₀ = 1 ∧ C₀ = 0) := by omega
          rcases hcase with ⟨hA0, hC1⟩ | ⟨hA1, hC0⟩
          · -- `A₀ = 0, C₀ = 1` (`p' = aK, s' = cK - 1`) → `P₀ = ![bK - 1, 0, dK] ∈ Z_UP(F - δ)`
            have hP0Z : ![bK - 1, 0, dK] ∈ Z_UP g (F - δ) := by
              change (((bK - 1) * g 1 + 0 * g 3 + dK * g 5 : ℕ) : ℤ) = F - δ
              have _cr : (r : ℤ) = (K : ℤ) - 2 := by omega
              have _cK2r : K - 2 - r = 0 := by omega
              have _cd : ((dK - 1 : ℕ) : ℤ) = (dK : ℤ) - 1 := by omega
              rw [hA0, hC1, _cK2r, _cr] at hmaster_r
              have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
              push_cast at hmaster_r ⊢; rw [_cd] at hmaster_r; ring_nf at hmaster_r ⊢; linarith only [hmaster_r, hs2z]
            have hI_dK1 : ![0, 0, dK + 1] ∈ I_UP H g δ := by
              unfold I_UP W_UP dot3 gUp
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
                zero_mul, zero_add]
              refine ⟨(aK - 1) * g 0 + 1 * g 1 + (D.q' + 1) * g 2,
                by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (aK - 1) 1 (D.q' + 1) 0 0 0, ?_⟩
              have eK2 : (cK : ℤ) * g 4 + dK * g 5 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_2.2.2
              have hKs : ((h₁ + K * δ : ℕ) : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) + δ := by
                have : (K - 1) * δ + δ = K * δ := by conv_rhs => rw [← hK1, add_mul, one_mul]
                omega
              have hp'eq : D.p' = aK := by omega
              have hs'eq : D.s' = cK - 1 := by omega
              have _ca : ((aK - 1 : ℕ) : ℤ) = (aK : ℤ) - 1 := by omega
              have _cc : ((cK - 1 : ℕ) : ℤ) = (cK : ℤ) - 1 := by omega
              rw [hp'eq, hs'eq] at hpqs'
              have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
              have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
              push_cast at hpqs' eK2 hKs ⊢; rw [_cc] at hpqs'; rw [_ca]; linarith only [eK2, hpqs', hKs, hs0z, hs2z]
            have hu2_le : β₁ + D.p ≤ bK - 1 := by
              by_contra hgt
              have hdom : ![bK, 0, 0] ∈ D_UP g F δ := ⟨_, hP2, fun t => by fin_cases t <;> simp <;> omega⟩
              exact ((proposition_2_4_z3dual_proved hS).1.1 ![bK, 0, 0]).mp (hI_bK hA0) hdom
            have hw2_le : ε₁ + D.s ≤ dK := by
              by_contra hgt
              have hdom : ![0, 0, dK + 1] ∈ D_UP g F δ := ⟨_, hP2, fun t => by fin_cases t <;> simp <;> omega⟩
              exact ((proposition_2_4_z3dual_proved hS).1.1 ![0, 0, dK + 1]).mp hI_dK1 hdom
            have hdiff : D.q * g 3 = (bK - 1 - (β₁ + D.p)) * g 1 + (dK - (ε₁ + D.s)) * g 5 := by
              have h0 : ((bK - 1 : ℕ) : ℤ) * g 1 + (dK : ℤ) * g 5 = F - δ := by
                have h := hP0Z; unfold Z_UP dot3 gUp at h
                simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
              have h2 : ((β₁ + D.p : ℕ) : ℤ) * g 1 + D.q * g 3 + ((ε₁ + D.s : ℕ) : ℤ) * g 5 = F - δ := by
                have h := hP2; unfold Z_UP dot3 gUp at h
                simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
              have hsub1 : (bK - 1 - (β₁ + D.p)) * g 1 + (β₁ + D.p) * g 1 = (bK - 1) * g 1 := by
                rw [← add_mul, Nat.sub_add_cancel hu2_le]
              have hsub2 : (dK - (ε₁ + D.s)) * g 5 + (ε₁ + D.s) * g 5 = dK * g 5 := by
                rw [← add_mul, Nat.sub_add_cancel hw2_le]
              omega
            by_cases hq0 : D.q = 0
            · rw [hq0, zero_mul] at hdiff
              have hu_eq : β₁ + D.p = bK - 1 := by
                have := hS.gen_pos 1; by_contra hne; have : 1 * g 1 ≤ (bK - 1 - (β₁ + D.p)) * g 1 := Nat.mul_le_mul_right _ (by omega); omega
              have hw_eq : ε₁ + D.s = dK := by
                have := hS.gen_pos 5; by_contra hne; have : 1 * g 5 ≤ (dK - (ε₁ + D.s)) * g 5 := Nat.mul_le_mul_right _ (by omega); omega
              omega
            · by_cases h1 : 1 ≤ bK - 1 - (β₁ + D.p)
              · apply hq_no1
                refine ⟨(bK - 1 - (β₁ + D.p) - 1) * g 1 + (dK - (ε₁ + D.s)) * g 5,
                  by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 (bK - 1 - (β₁ + D.p) - 1) 0 0 0 (dK - (ε₁ + D.s)), ?_⟩
                have : (bK - 1 - (β₁ + D.p)) * g 1 = (bK - 1 - (β₁ + D.p) - 1) * g 1 + g 1 := by
                  have : bK - 1 - (β₁ + D.p) = (bK - 1 - (β₁ + D.p) - 1) + 1 := by omega
                  conv_lhs => rw [this, add_mul, one_mul]
                omega
              · have h5 : 1 ≤ dK - (ε₁ + D.s) := by
                  have h0a : bK - 1 - (β₁ + D.p) = 0 := by omega
                  rw [h0a, zero_mul, zero_add] at hdiff
                  have hq1 : 1 ≤ D.q := by omega
                  by_contra h0b; have : dK - (ε₁ + D.s) = 0 := by omega
                  rw [this, zero_mul] at hdiff; nlinarith only [hdiff, hq1, hS.gen_pos 3]
                apply hq_no5
                refine ⟨(bK - 1 - (β₁ + D.p)) * g 1 + (dK - (ε₁ + D.s) - 1) * g 5,
                  by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 (bK - 1 - (β₁ + D.p)) 0 0 0 (dK - (ε₁ + D.s) - 1), ?_⟩
                have : (dK - (ε₁ + D.s)) * g 5 = (dK - (ε₁ + D.s) - 1) * g 5 + g 5 := by
                  have : dK - (ε₁ + D.s) = (dK - (ε₁ + D.s) - 1) + 1 := by omega
                  conv_lhs => rw [this, add_mul, one_mul]
                omega
          · -- `A₀ = 1, C₀ = 0` (`p' = aK - 1, s' = cK`) → `P₀ = ![bK, 0, dK - 1] ∈ Z_UP(F - δ)`
            have hP0Z : ![bK, 0, dK - 1] ∈ Z_UP g (F - δ) := by
              change ((bK * g 1 + 0 * g 3 + (dK - 1) * g 5 : ℕ) : ℤ) = F - δ
              have _cr : (r : ℤ) = (K : ℤ) - 2 := by omega
              have _cK2r : K - 2 - r = 0 := by omega
              have _cb : ((bK - 1 : ℕ) : ℤ) = (bK : ℤ) - 1 := by omega
              rw [hA1, hC0, _cK2r, _cr] at hmaster_r
              have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
              push_cast at hmaster_r ⊢; rw [_cb] at hmaster_r; ring_nf at hmaster_r ⊢; linarith only [hmaster_r, hs0z]
            have hI_bK1 : ![bK + 1, 0, 0] ∈ I_UP H g δ := by
              unfold I_UP W_UP dot3 gUp
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
                zero_mul, add_zero]
              refine ⟨(D.q' + 1) * g 2 + (cK - 1) * g 4 + 1 * g 5,
                by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 0 (D.q' + 1) 0 (cK - 1) 1, ?_⟩
              have eK0 : (aK : ℤ) * g 0 + bK * g 1 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_0.2.2
              have hKs : ((h₁ + K * δ : ℕ) : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) + δ := by
                have : (K - 1) * δ + δ = K * δ := by conv_rhs => rw [← hK1, add_mul, one_mul]
                omega
              have hp'eq : D.p' = aK - 1 := by omega
              have hs'eq : D.s' = cK := by omega
              have _ca : ((aK - 1 : ℕ) : ℤ) = (aK : ℤ) - 1 := by omega
              have _cc : ((cK - 1 : ℕ) : ℤ) = (cK : ℤ) - 1 := by omega
              rw [hp'eq, hs'eq] at hpqs'
              have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
              have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
              push_cast at hpqs' eK0 hKs ⊢; rw [_ca] at hpqs'; rw [_cc]; linarith only [eK0, hpqs', hKs, hs0z, hs2z]
            have hu2_le : β₁ + D.p ≤ bK := by
              by_contra hgt
              have hdom : ![bK + 1, 0, 0] ∈ D_UP g F δ := ⟨_, hP2, fun t => by fin_cases t <;> simp <;> omega⟩
              exact ((proposition_2_4_z3dual_proved hS).1.1 ![bK + 1, 0, 0]).mp hI_bK1 hdom
            have hw2_le : ε₁ + D.s ≤ dK - 1 := by
              by_contra hgt
              have hdom : ![0, 0, dK] ∈ D_UP g F δ := ⟨_, hP2, fun t => by fin_cases t <;> simp <;> omega⟩
              exact ((proposition_2_4_z3dual_proved hS).1.1 ![0, 0, dK]).mp (hI_dK hC0) hdom
            have hdiff : D.q * g 3 = (bK - (β₁ + D.p)) * g 1 + (dK - 1 - (ε₁ + D.s)) * g 5 := by
              have h0 : (bK : ℤ) * g 1 + ((dK - 1 : ℕ) : ℤ) * g 5 = F - δ := by
                have h := hP0Z; unfold Z_UP dot3 gUp at h
                simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
              have h2 : ((β₁ + D.p : ℕ) : ℤ) * g 1 + D.q * g 3 + ((ε₁ + D.s : ℕ) : ℤ) * g 5 = F - δ := by
                have h := hP2; unfold Z_UP dot3 gUp at h
                simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
              have hsub1 : (bK - (β₁ + D.p)) * g 1 + (β₁ + D.p) * g 1 = bK * g 1 := by
                rw [← add_mul, Nat.sub_add_cancel hu2_le]
              have hsub2 : (dK - 1 - (ε₁ + D.s)) * g 5 + (ε₁ + D.s) * g 5 = (dK - 1) * g 5 := by
                rw [← add_mul, Nat.sub_add_cancel hw2_le]
              omega
            by_cases hq0 : D.q = 0
            · rw [hq0, zero_mul] at hdiff
              have hu_eq : β₁ + D.p = bK := by
                have := hS.gen_pos 1; by_contra hne; have : 1 * g 1 ≤ (bK - (β₁ + D.p)) * g 1 := Nat.mul_le_mul_right _ (by omega); omega
              have hw_eq : ε₁ + D.s = dK - 1 := by
                have := hS.gen_pos 5; by_contra hne; have : 1 * g 5 ≤ (dK - 1 - (ε₁ + D.s)) * g 5 := Nat.mul_le_mul_right _ (by omega); omega
              omega
            · by_cases h1 : 1 ≤ bK - (β₁ + D.p)
              · apply hq_no1
                refine ⟨(bK - (β₁ + D.p) - 1) * g 1 + (dK - 1 - (ε₁ + D.s)) * g 5,
                  by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 (bK - (β₁ + D.p) - 1) 0 0 0 (dK - 1 - (ε₁ + D.s)), ?_⟩
                have : (bK - (β₁ + D.p)) * g 1 = (bK - (β₁ + D.p) - 1) * g 1 + g 1 := by
                  have : bK - (β₁ + D.p) = (bK - (β₁ + D.p) - 1) + 1 := by omega
                  conv_lhs => rw [this, add_mul, one_mul]
                omega
              · have h5 : 1 ≤ dK - 1 - (ε₁ + D.s) := by
                  have h0a : bK - (β₁ + D.p) = 0 := by omega
                  rw [h0a, zero_mul, zero_add] at hdiff
                  have hq1 : 1 ≤ D.q := by omega
                  by_contra h0b; have : dK - 1 - (ε₁ + D.s) = 0 := by omega
                  rw [this, zero_mul] at hdiff; nlinarith only [hdiff, hq1, hS.gen_pos 3]
                apply hq_no5
                refine ⟨(bK - (β₁ + D.p)) * g 1 + (dK - 1 - (ε₁ + D.s) - 1) * g 5,
                  by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 (bK - (β₁ + D.p)) 0 0 0 (dK - 1 - (ε₁ + D.s) - 1), ?_⟩
                have : (dK - 1 - (ε₁ + D.s)) * g 5 = (dK - 1 - (ε₁ + D.s) - 1) * g 5 + g 5 := by
                  have : dK - 1 - (ε₁ + D.s) = (dK - 1 - (ε₁ + D.s) - 1) + 1 := by omega
                  conv_lhs => rw [this, add_mul, one_mul]
                omega


end BresinskyB.Proofs.Sec7
