/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import BresinskyB.Proofs.Sec2_NoWrap
public import BresinskyB.Proofs.Herzog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2 (Part 2): Three-Dimensional Box-Partition Duality and Unconditional Axis Bounds

Proves Proposition 2.4 (`prop:z3dual`) and Lemma 2.5 (`lem:axis_uncond`).
-/

@[expose] public section

namespace BresinskyB.Proofs

open Bresinsky BresinskyB

private theorem fin3_cases' (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

theorem dot3_gUp_mem {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (x : Fin 3 → ℕ) :
    dot3 x (gUp g) ∈ H := by
  unfold dot3 gUp
  exact H.add_mem (H.add_mem (H.nsmul_mem (hS.gen_mem 1) _) (H.nsmul_mem (hS.gen_mem 3) _))
    (H.nsmul_mem (hS.gen_mem 5) _)

theorem dot3_gDn_mem {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (x : Fin 3 → ℕ) :
    dot3 x (gDn g) ∈ H := by
  unfold dot3 gDn
  exact H.add_mem (H.add_mem (H.nsmul_mem (hS.gen_mem 0) _) (H.nsmul_mem (hS.gen_mem 2) _))
    (H.nsmul_mem (hS.gen_mem 4) _)

/-- If `Y ∈ H` excludes `g 0, g 2, g 4`, then `Y = dot3 y (gUp g)` for some `y : Fin 3 → ℕ`. -/
theorem mem_S_UP_of_excludes_even {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {Y : ℕ} (hY : Y ∈ H)
    (hno0 : ¬ IntMem H ((Y : ℤ) - g 0))
    (hno2 : ¬ IntMem H ((Y : ℤ) - g 2))
    (hno4 : ¬ IntMem H ((Y : ℤ) - g 4)) :
    ∃ y : Fin 3 → ℕ, dot3 y (gUp g) = Y := by
  rw [← hS.generates] at hY
  obtain ⟨c, hc⟩ := (mem_closure_iff_weightedDegree g).mp hY
  have hzero : ∀ j : Fin 6, j = 0 ∨ j = 2 ∨ j = 4 → c j = 0 := by
    intro j hj
    by_contra hne
    have hpos : 0 < c j := by omega
    have hge : g j ≤ Y := by
      have h1 : 1 * g j ≤ c j * g j := Nat.mul_le_mul_right _ hpos
      have h2 : c j * g j ≤ weightedDegree g c :=
        Finset.single_le_sum (f := fun t => c t * g t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    let c' : Fin 6 → ℕ := fun t => if t = j then c t - 1 else c t
    have hsum : weightedDegree g c = weightedDegree g c' + g j := by
      unfold weightedDegree
      have h1 : ∑ t : Fin 6, c t * g t = c j * g j + ∑ t ∈ Finset.univ.erase j, c t * g t :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
      have h2 : ∑ t : Fin 6, c' t * g t = c' j * g j + ∑ t ∈ Finset.univ.erase j, c' t * g t :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
      have her : ∑ t ∈ Finset.univ.erase j, c' t * g t = ∑ t ∈ Finset.univ.erase j, c t * g t :=
        Finset.sum_congr rfl fun t ht => by simp [c', (Finset.mem_erase.mp ht).1]
      rw [h1, h2, her]
      simp only [c', ↓reduceIte]
      have hcj : c j * g j = (c j - 1) * g j + g j := by
        have : c j = (c j - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      omega
    have hmem : IntMem H ((Y : ℤ) - g j) := by
      refine ⟨weightedDegree g c', ?_, by omega⟩
      rw [← hS.generates, mem_closure_iff_weightedDegree]
      exact ⟨c', rfl⟩
    rcases hj with rfl | rfl | rfl
    · exact hno0 hmem
    · exact hno2 hmem
    · exact hno4 hmem
  refine ⟨![c 1, c 3, c 5], ?_⟩
  have hc0 := hzero 0 (by simp)
  have hc2 := hzero 2 (by simp)
  have hc4 := hzero 4 (by simp)
  unfold dot3 gUp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [← hc]
  unfold weightedDegree
  rw [Fin.sum_univ_six]
  simp only [hc0, hc2, hc4, zero_mul, zero_add, add_zero]

/-- If `Y ∈ H` excludes `g 1, g 3, g 5`, then `Y = dot3 y (gDn g)` for some `y : Fin 3 → ℕ`. -/
theorem mem_S_DN_of_excludes_odd {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {Y : ℕ} (hY : Y ∈ H)
    (hno1 : ¬ IntMem H ((Y : ℤ) - g 1))
    (hno3 : ¬ IntMem H ((Y : ℤ) - g 3))
    (hno5 : ¬ IntMem H ((Y : ℤ) - g 5)) :
    ∃ y : Fin 3 → ℕ, dot3 y (gDn g) = Y := by
  rw [← hS.generates] at hY
  obtain ⟨c, hc⟩ := (mem_closure_iff_weightedDegree g).mp hY
  have hzero : ∀ j : Fin 6, j = 1 ∨ j = 3 ∨ j = 5 → c j = 0 := by
    intro j hj
    by_contra hne
    have hpos : 0 < c j := by omega
    have hge : g j ≤ Y := by
      have h1 : 1 * g j ≤ c j * g j := Nat.mul_le_mul_right _ hpos
      have h2 : c j * g j ≤ weightedDegree g c :=
        Finset.single_le_sum (f := fun t => c t * g t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    let c' : Fin 6 → ℕ := fun t => if t = j then c t - 1 else c t
    have hsum : weightedDegree g c = weightedDegree g c' + g j := by
      unfold weightedDegree
      have h1 : ∑ t : Fin 6, c t * g t = c j * g j + ∑ t ∈ Finset.univ.erase j, c t * g t :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
      have h2 : ∑ t : Fin 6, c' t * g t = c' j * g j + ∑ t ∈ Finset.univ.erase j, c' t * g t :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
      have her : ∑ t ∈ Finset.univ.erase j, c' t * g t = ∑ t ∈ Finset.univ.erase j, c t * g t :=
        Finset.sum_congr rfl fun t ht => by simp [c', (Finset.mem_erase.mp ht).1]
      rw [h1, h2, her]
      simp only [c', ↓reduceIte]
      have hcj : c j * g j = (c j - 1) * g j + g j := by
        have : c j = (c j - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      omega
    have hmem : IntMem H ((Y : ℤ) - g j) := by
      refine ⟨weightedDegree g c', ?_, by omega⟩
      rw [← hS.generates, mem_closure_iff_weightedDegree]
      exact ⟨c', rfl⟩
    rcases hj with rfl | rfl | rfl
    · exact hno1 hmem
    · exact hno3 hmem
    · exact hno5 hmem
  refine ⟨![c 0, c 2, c 4], ?_⟩
  have hc1 := hzero 1 (by simp)
  have hc3 := hzero 3 (by simp)
  have hc5 := hzero 5 (by simp)
  unfold dot3 gDn
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [← hc]
  unfold weightedDegree
  rw [Fin.sum_univ_six]
  simp only [hc1, hc3, hc5, zero_mul, add_zero]

/-! ### Proposition 2.4: Three-Dimensional Box-Partition Duality -/

theorem proposition_2_4_z3dual_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
    ((∀ x : Fin 3 → ℕ, (x ∈ I_UP H g δ ↔ x ∉ D_UP g F δ)) ∧
     (∀ x : Fin 3 → ℕ, (x ∈ I_DN H g δ ↔ x ∉ D_DN g F δ))) ∧
    ((∀ P ∈ Z_UP g (F - δ), P 0 < cHi6 g 0 ∧ P 1 < cHi6 g 1 ∧ P 2 < cHi6 g 2) ∧
     (∀ Q ∈ Z_DN g (F + δ), Q 0 < cLo6 g 0 ∧ Q 1 < cLo6 g 1 ∧ Q 2 < cLo6 g 2)) ∧
    (((Z_UP g (F - δ)).ncard = 1 ↔
        (minMult3 (gUp g) 0 * g 1 + δ ∈ H ∧
         minMult3 (gUp g) 1 * g 3 + δ ∈ H ∧
         minMult3 (gUp g) 2 * g 5 + δ ∈ H)) ∧
     ((Z_DN g (F + δ)).ncard = 1 ↔
        (IntMem H ((minMult3 (gDn g) 0 * g 0 : ℕ) - (δ : ℤ)) ∧
         IntMem H ((minMult3 (gDn g) 1 * g 2 : ℕ) - (δ : ℤ)) ∧
         IntMem H ((minMult3 (gDn g) 2 * g 4 : ℕ) - (δ : ℤ))))) ∧
    (∀ h₁ K : ℕ, IsContiguousWalk (B0145 g) δ h₁ K → HasXJump g F δ h₁ K →
      minMult3 (gUp g) 1 * g 3 + δ ∈ H ∧
      IntMem H ((minMult3 (gDn g) 1 * g 2 : ℕ) - (δ : ℤ))) := by
  have hstep0 : g 1 = g 0 + δ := hS.step 0
  have hstep1 : g 3 = g 2 + δ := hS.step 1
  have hstep2 : g 5 = g 4 + δ := hS.step 2
  -- Part (1): exact disjoint partitions
  have hpart1_up : ∀ x : Fin 3 → ℕ, x ∈ I_UP H g δ ↔ x ∉ D_UP g F δ := by
    intro x
    constructor
    · rintro hx ⟨P, hP, hle⟩
      obtain ⟨w, hwH, hweq⟩ := hx
      have hdiff : dot3 (fun i => P i - x i) (gUp g) + dot3 x (gUp g) = dot3 P (gUp g) := by
        unfold dot3
        have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
        have e0 : (P 0 - x 0) * gUp g 0 + x 0 * gUp g 0 = P 0 * gUp g 0 := by
          rw [← add_mul, Nat.sub_add_cancel h0]
        have e1 : (P 1 - x 1) * gUp g 1 + x 1 * gUp g 1 = P 1 * gUp g 1 := by
          rw [← add_mul, Nat.sub_add_cancel h1]
        have e2 : (P 2 - x 2) * gUp g 2 + x 2 * gUp g 2 = P 2 * gUp g 2 := by
          rw [← add_mul, Nat.sub_add_cancel h2]
        dsimp only; linarith only [e0, e1, e2]
      have hF_mem : IntMem H F := by
        refine ⟨w + dot3 (fun i => P i - x i) (gUp g), H.add_mem hwH (dot3_gUp_mem hS _), ?_⟩
        change (dot3 P (gUp g) : ℤ) = F - δ at hP
        change (w : ℤ) = (dot3 x (gUp g) : ℤ) + δ at hweq
        push_cast; linarith [show (dot3 (fun i => P i - x i) (gUp g) : ℤ) + dot3 x (gUp g) = dot3 P (gUp g) by exact_mod_cast hdiff]
      exact hS.symmetric.greatest_gap.1 hF_mem
    · intro hnotD
      by_contra hnotI
      have hY_int : IntMem H (F - W_UP g δ x) := hS.symmetric.complement_of_gap hnotI
      obtain ⟨Y, hYH, hYeq⟩ := hY_int
      have hno_ev : ∀ (j : Fin 3), ¬ IntMem H ((Y : ℤ) - g ⟨2 * j.val, by omega⟩) := by
        intro j hm
        have hsym := (hS.symmetric _).mp hm
        apply hsym
        have hj_step : g ⟨2 * j.val + 1, by omega⟩ = g ⟨2 * j.val, by omega⟩ + δ := hS.step j
        have heq : F - ((Y : ℤ) - g ⟨2 * j.val, by omega⟩) =
            (dot3 x (gUp g) + g ⟨2 * j.val + 1, by omega⟩ : ℕ) := by
          unfold W_UP at hYeq; push_cast; omega
        rw [heq]
        exact intMem_natCast_iff.mpr (H.add_mem (dot3_gUp_mem hS x) (hS.gen_mem _))
      obtain ⟨y, hy⟩ := mem_S_UP_of_excludes_even hS hYH (hno_ev 0) (hno_ev 1) (hno_ev 2)
      apply hnotD
      refine ⟨fun i => x i + y i, ?_, fun i => by dsimp only; omega⟩
      change (dot3 (fun i => x i + y i) (gUp g) : ℤ) = F - δ
      have hadd : dot3 (fun i => x i + y i) (gUp g) = dot3 x (gUp g) + dot3 y (gUp g) := by
        unfold dot3; ring
      unfold W_UP at hYeq
      rw [hadd, hy]; push_cast; linarith
  have hpart1_dn : ∀ x : Fin 3 → ℕ, x ∈ I_DN H g δ ↔ x ∉ D_DN g F δ := by
    intro x
    constructor
    · rintro hx ⟨Q, hQ, hle⟩
      obtain ⟨w, hwH, hweq⟩ := hx
      have hdiff : dot3 (fun i => Q i - x i) (gDn g) + dot3 x (gDn g) = dot3 Q (gDn g) := by
        unfold dot3
        have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
        have e0 : (Q 0 - x 0) * gDn g 0 + x 0 * gDn g 0 = Q 0 * gDn g 0 := by
          rw [← add_mul, Nat.sub_add_cancel h0]
        have e1 : (Q 1 - x 1) * gDn g 1 + x 1 * gDn g 1 = Q 1 * gDn g 1 := by
          rw [← add_mul, Nat.sub_add_cancel h1]
        have e2 : (Q 2 - x 2) * gDn g 2 + x 2 * gDn g 2 = Q 2 * gDn g 2 := by
          rw [← add_mul, Nat.sub_add_cancel h2]
        dsimp only; linarith only [e0, e1, e2]
      have hF_mem : IntMem H F := by
        refine ⟨w + dot3 (fun i => Q i - x i) (gDn g), H.add_mem hwH (dot3_gDn_mem hS _), ?_⟩
        change (dot3 Q (gDn g) : ℤ) = F + δ at hQ
        change (w : ℤ) = (dot3 x (gDn g) : ℤ) - δ at hweq
        push_cast; linarith [show (dot3 (fun i => Q i - x i) (gDn g) : ℤ) + dot3 x (gDn g) = dot3 Q (gDn g) by exact_mod_cast hdiff]
      exact hS.symmetric.greatest_gap.1 hF_mem
    · intro hnotD
      by_contra hnotI
      have hY_int : IntMem H (F - W_DN g δ x) := hS.symmetric.complement_of_gap hnotI
      obtain ⟨Y, hYH, hYeq⟩ := hY_int
      have hno_odd : ∀ (j : Fin 3), ¬ IntMem H ((Y : ℤ) - g ⟨2 * j.val + 1, by omega⟩) := by
        intro j hm
        have hsym := (hS.symmetric _).mp hm
        apply hsym
        have hj_step : g ⟨2 * j.val + 1, by omega⟩ = g ⟨2 * j.val, by omega⟩ + δ := hS.step j
        have heq : F - ((Y : ℤ) - g ⟨2 * j.val + 1, by omega⟩) =
            (dot3 x (gDn g) + g ⟨2 * j.val, by omega⟩ : ℕ) := by
          unfold W_DN at hYeq; push_cast; omega
        rw [heq]
        exact intMem_natCast_iff.mpr (H.add_mem (dot3_gDn_mem hS x) (hS.gen_mem _))
      obtain ⟨y, hy⟩ := mem_S_DN_of_excludes_odd hS hYH (hno_odd 0) (hno_odd 1) (hno_odd 2)
      apply hnotD
      refine ⟨fun i => x i + y i, ?_, fun i => by dsimp only; omega⟩
      change (dot3 (fun i => x i + y i) (gDn g) : ℤ) = F + δ
      have hadd : dot3 (fun i => x i + y i) (gDn g) = dot3 x (gDn g) + dot3 y (gDn g) := by
        unfold dot3; ring
      unfold W_DN at hYeq
      rw [hadd, hy]; push_cast; linarith
  -- Part (2): coordinate bounds on Z_UP(F - δ) and Z_DN(F + δ)
  have hup_axis : ∀ j : Fin 3, (fun t => if t = j then cHi6 g j else 0) ∈ I_UP H g δ := by
    intro j
    have hmul : cLo6 g j * g ⟨2 * j.val, by omega⟩ = cHi6 g j * g ⟨2 * j.val + 1, by omega⟩ :=
      cLo_mul_eq_cHi_mul (k := 3) g j
    have hcLo_pos : 1 ≤ cLo6 g j := by
      have h1 : 0 < cHi6 g j := cHi_pos (k := 3) hS j; have h2 : cHi6 g j < cLo6 g j := cHi_lt_cLo (k := 3) hS j; omega
    have hstep_j : g ⟨2 * j.val + 1, by omega⟩ = g ⟨2 * j.val, by omega⟩ + δ := hS.step j
    have hval : cHi6 g j * g ⟨2 * j.val + 1, by omega⟩ + δ =
        (cLo6 g j - 1) * g ⟨2 * j.val, by omega⟩ + g ⟨2 * j.val + 1, by omega⟩ := by
      have h1 : cLo6 g j * g ⟨2 * j.val, by omega⟩ =
          (cLo6 g j - 1) * g ⟨2 * j.val, by omega⟩ + g ⟨2 * j.val, by omega⟩ := by
        have : cLo6 g j = (cLo6 g j - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      linarith only [hmul, h1, hstep_j]
    have hmem : cHi6 g j * g ⟨2 * j.val + 1, by omega⟩ + δ ∈ H := by
      rw [hval]; exact H.add_mem (H.nsmul_mem (hS.gen_mem _) _) (hS.gen_mem _)
    change IntMem H ((dot3 (fun t => if t = j then cHi6 g j else 0) (gUp g) : ℤ) + δ)
    rcases fin3_cases' j with rfl | rfl | rfl <;>
      exact intMem_natCast_iff.mpr (by simpa [dot3, gUp] using hmem)
  have hdn_axis : ∀ j : Fin 3, (fun t => if t = j then cLo6 g j else 0) ∈ I_DN H g δ := by
    intro j
    have hmul : cLo6 g j * g ⟨2 * j.val, by omega⟩ = cHi6 g j * g ⟨2 * j.val + 1, by omega⟩ :=
      cLo_mul_eq_cHi_mul (k := 3) g j
    have hcHi_pos : 1 ≤ cHi6 g j := cHi_pos (k := 3) hS j
    have hstep_j := hS.step j
    have hval : (cLo6 g j * g ⟨2 * j.val, by omega⟩ : ℤ) - δ =
        ((cHi6 g j - 1) * g ⟨2 * j.val + 1, by omega⟩ + g ⟨2 * j.val, by omega⟩ : ℕ) := by
      have h1 : cHi6 g j * g ⟨2 * j.val + 1, by omega⟩ =
          (cHi6 g j - 1) * g ⟨2 * j.val + 1, by omega⟩ + g ⟨2 * j.val + 1, by omega⟩ := by
        have : cHi6 g j = (cHi6 g j - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      push_cast; omega
    have hmem : IntMem H ((cLo6 g j * g ⟨2 * j.val, by omega⟩ : ℤ) - δ) := by
      rw [hval, intMem_natCast_iff]
      exact H.add_mem (H.nsmul_mem (hS.gen_mem _) _) (hS.gen_mem _)
    change IntMem H ((dot3 (fun t => if t = j then cLo6 g j else 0) (gDn g) : ℤ) - δ)
    rcases fin3_cases' j with rfl | rfl | rfl <;>
      simpa [dot3, gDn] using hmem
  have hpart2_up : ∀ P ∈ Z_UP g (F - δ), P 0 < cHi6 g 0 ∧ P 1 < cHi6 g 1 ∧ P 2 < cHi6 g 2 := by
    intro P hP
    have hlt : ∀ j : Fin 3, P j < cHi6 g j := by
      intro j
      by_contra hge
      have hD : (fun t => if t = j then cHi6 g j else 0) ∈ D_UP g F δ :=
        ⟨P, hP, fun t => by by_cases ht : t = j <;> simp [ht] <;> omega⟩
      exact (hpart1_up _).mp (hup_axis j) hD
    exact ⟨hlt 0, hlt 1, hlt 2⟩
  have hpart2_dn : ∀ Q ∈ Z_DN g (F + δ), Q 0 < cLo6 g 0 ∧ Q 1 < cLo6 g 1 ∧ Q 2 < cLo6 g 2 := by
    intro Q hQ
    have hlt : ∀ j : Fin 3, Q j < cLo6 g j := by
      intro j
      by_contra hge
      have hD : (fun t => if t = j then cLo6 g j else 0) ∈ D_DN g F δ :=
        ⟨Q, hQ, fun t => by by_cases ht : t = j <;> simp [ht] <;> omega⟩
      exact (hpart1_dn _).mp (hdn_axis j) hD
    exact ⟨hlt 0, hlt 1, hlt 2⟩
  -- Finiteness and nonemptiness of Z_UP(F - δ) and Z_DN(F + δ)
  have hZup_fin : (Z_UP g (F - δ)).Finite := by
    let B := max (cHi6 g 0) (max (cHi6 g 1) (cHi6 g 2))
    let enc : (Z_UP g (F - δ)) → (Fin 3 → Fin (B + 1)) := fun P t =>
      ⟨P.val t, by
        have h := hpart2_up P.val P.property
        rcases fin3_cases' t with rfl | rfl | rfl <;> omega⟩
    exact Set.finite_coe_iff.mp (Finite.of_injective enc (fun P Q h => by
      apply Subtype.ext; funext t; exact congrArg Fin.val (congrFun h t)))
  have hZdn_fin : (Z_DN g (F + δ)).Finite := by
    let B := max (cLo6 g 0) (max (cLo6 g 1) (cLo6 g 2))
    let enc : (Z_DN g (F + δ)) → (Fin 3 → Fin (B + 1)) := fun Q t =>
      ⟨Q.val t, by
        have h := hpart2_dn Q.val Q.property
        rcases fin3_cases' t with rfl | rfl | rfl <;> omega⟩
    exact Set.finite_coe_iff.mp (Finite.of_injective enc (fun P Q h => by
      apply Subtype.ext; funext t; exact congrArg Fin.val (congrFun h t)))
  have hZup_ne : (Z_UP g (F - δ)).Nonempty := by
    have h0_notI : (0 : Fin 3 → ℕ) ∉ I_UP H g δ := by
      intro h0
      have hδ : IntMem H (δ : ℤ) := by simpa [I_UP, W_UP, dot3] using h0
      exact hS.delta_not_mem (intMem_natCast_iff.mp hδ)
    obtain ⟨P, hP, _⟩ := of_not_not ((hpart1_up 0).not.mp h0_notI)
    exact ⟨P, hP⟩
  have hZdn_ne : (Z_DN g (F + δ)).Nonempty := by
    have h0_notI : (0 : Fin 3 → ℕ) ∉ I_DN H g δ := by
      intro h0
      have hneg := intMem_nonneg h0
      have hδ := hS.hδ
      simp [W_DN, dot3] at hneg; omega
    obtain ⟨Q, hQ, _⟩ := of_not_not ((hpart1_dn 0).not.mp h0_notI)
    exact ⟨Q, hQ⟩
  -- Part (3): singleton characterization
  have hgUp_pos : ∀ i : Fin 3, 0 < gUp g i := fun i => by
    rcases fin3_cases' i with rfl | rfl | rfl <;> simp [gUp, hS.gen_pos]
  have hgDn_pos : ∀ i : Fin 3, 0 < gDn g i := fun i => by
    rcases fin3_cases' i with rfl | rfl | rfl <;> simp [gDn, hS.gen_pos]
  have hpart3_up : (Z_UP g (F - δ)).ncard = 1 ↔
      (minMult3 (gUp g) 0 * g 1 + δ ∈ H ∧
       minMult3 (gUp g) 1 * g 3 + δ ∈ H ∧
       minMult3 (gUp g) 2 * g 5 + δ ∈ H) := by
    have hcard1 : (Z_UP g (F - δ)).ncard = 1 ↔ ∀ P₁ ∈ Z_UP g (F - δ), ∀ P₂ ∈ Z_UP g (F - δ), P₁ = P₂ := by
      constructor
      · intro h1 P₁ hP1 P₂ hP2
        obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
        rw [ha] at hP1 hP2
        exact (Set.mem_singleton_iff.mp hP1).trans (Set.mem_singleton_iff.mp hP2).symm
      · intro hsub
        obtain ⟨P₀, hP0⟩ := hZup_ne
        have heq : Z_UP g (F - δ) = {P₀} := Set.ext fun P =>
          ⟨fun hP => Set.mem_singleton_iff.mpr (hsub P hP P₀ hP0),
           fun hP => (Set.mem_singleton_iff.mp hP) ▸ hP0⟩
        rw [heq, Set.ncard_singleton]
    rw [hcard1]
    constructor
    · intro huniq
      have hmem_i : ∀ i : Fin 3, minMult3 (gUp g) i * gUp g i + δ ∈ H := by
        intro i
        by_contra hnot
        let ei : Fin 3 → ℕ := fun t => if t = i then minMult3 (gUp g) i else 0
        have hei_notI : ei ∉ I_UP H g δ := by
          intro hI
          apply hnot
          have hdot : dot3 ei (gUp g) = minMult3 (gUp g) i * gUp g i := by
            rcases fin3_cases' i with rfl | rfl | rfl <;> simp [ei, dot3]
          have hmem : IntMem H ((minMult3 (gUp g) i * gUp g i + δ : ℕ) : ℤ) := by
            change IntMem H ((dot3 ei (gUp g) : ℤ) + δ) at hI
            rw [hdot] at hI; simpa using hI
          exact intMem_natCast_iff.mp hmem
        obtain ⟨P, hP, hle⟩ := of_not_not ((hpart1_up ei).not.mp hei_notI)
        obtain ⟨hm_pos, r, hr⟩ := minMult3_spec (gUp g) hgUp_pos i
        let y : Fin 3 → ℕ := fun t => P t - ei t
        let P2 : Fin 3 → ℕ := fun t => y t + r t
        have hP2_mem : P2 ∈ Z_UP g (F - δ) := by
          change (dot3 P2 (gUp g) : ℤ) = F - δ
          have hPeq : dot3 P (gUp g) = dot3 y (gUp g) + minMult3 (gUp g) i * gUp g i := by
            have hsub_add : ∀ t : Fin 3, y t + ei t = P t := fun t => Nat.sub_add_cancel (hle t)
            have hdot_ei : dot3 ei (gUp g) = minMult3 (gUp g) i * gUp g i := by
              rcases fin3_cases' i with rfl | rfl | rfl <;> simp [ei, dot3]
            have hsum : dot3 P (gUp g) = dot3 y (gUp g) + dot3 ei (gUp g) := by
              unfold dot3
              have e0 := hsub_add 0; have e1 := hsub_add 1; have e2 := hsub_add 2
              rw [← e0, ← e1, ← e2]; ring
            omega
          have hP2eq : dot3 P2 (gUp g) = dot3 y (gUp g) + dot3 r (gUp g) := by
            unfold dot3 P2; ring
          have hreq := hr.2
          change (dot3 P (gUp g) : ℤ) = F - δ at hP
          omega
        have hne : P ≠ P2 := by
          intro heq
          have hi := congrFun heq i
          have hli := hle i
          have hri := hr.1
          simp only [P2, y, ei, ↓reduceIte, hri, add_zero] at hi hli
          omega
        exact hne (huniq P hP P2 hP2_mem)
      exact ⟨hmem_i 0, hmem_i 1, hmem_i 2⟩
    · rintro ⟨h0, h1, h2⟩ P₁ hP1 P₂ hP2
      by_contra hne
      have hdot_eq : dot3 P₁ (gUp g) = dot3 P₂ (gUp g) := by
        change (dot3 P₁ (gUp g) : ℤ) = F - δ at hP1
        change (dot3 P₂ (gUp g) : ℤ) = F - δ at hP2
        omega
      -- Helper: if Q₁, Q₂ ∈ Z_UP(F - δ) and Q₂ has strictly larger coord i than Q₁ while Q₂ ≤ Q₁ on the other two coords, contradiction!
      have hkill : ∀ (Q₁ Q₂ : Fin 3 → ℕ), Q₁ ∈ Z_UP g (F - δ) → Q₂ ∈ Z_UP g (F - δ) →
          ∀ i : Fin 3, Q₁ i < Q₂ i → (∀ j : Fin 3, j ≠ i → Q₂ j ≤ Q₁ j) → False := by
        intro Q₁ Q₂ hQ1 hQ2 i hlt hle
        have hdeq : dot3 Q₁ (gUp g) = dot3 Q₂ (gUp g) := by
          change (dot3 Q₁ (gUp g) : ℤ) = F - δ at hQ1
          change (dot3 Q₂ (gUp g) : ℤ) = F - δ at hQ2
          omega
        let R : Fin 3 → ℕ := fun j => if j = i then 0 else Q₁ j - Q₂ j
        have hrel : (Q₂ i - Q₁ i) * gUp g i = dot3 R (gUp g) := by
          rcases fin3_cases' i with rfl | rfl | rfl
          · have h1 := hle 1 (by decide); have h2 := hle 2 (by decide)
            simp only [R, dot3, ↓reduceIte, Fin.reduceEq, zero_mul, zero_add]
            unfold dot3 at hdeq
            zify [Nat.le_of_lt hlt, h1, h2]
            have hdeqZ : (Q₁ 0 : ℤ) * gUp g 0 + (Q₁ 1 : ℤ) * gUp g 1 + (Q₁ 2 : ℤ) * gUp g 2 =
                (Q₂ 0 : ℤ) * gUp g 0 + (Q₂ 1 : ℤ) * gUp g 1 + (Q₂ 2 : ℤ) * gUp g 2 := by exact_mod_cast hdeq
            linarith only [hdeqZ]
          · have h0 := hle 0 (by decide); have h2 := hle 2 (by decide)
            simp only [R, dot3, ↓reduceIte, Fin.reduceEq, zero_mul, add_zero]
            unfold dot3 at hdeq
            zify [Nat.le_of_lt hlt, h0, h2]
            have hdeqZ : (Q₁ 0 : ℤ) * gUp g 0 + (Q₁ 1 : ℤ) * gUp g 1 + (Q₁ 2 : ℤ) * gUp g 2 =
                (Q₂ 0 : ℤ) * gUp g 0 + (Q₂ 1 : ℤ) * gUp g 1 + (Q₂ 2 : ℤ) * gUp g 2 := by exact_mod_cast hdeq
            linarith only [hdeqZ]
          · have h0 := hle 0 (by decide); have h1 := hle 1 (by decide)
            simp only [R, dot3, ↓reduceIte, Fin.reduceEq, zero_mul, add_zero]
            unfold dot3 at hdeq
            zify [Nat.le_of_lt hlt, h0, h1]
            have hdeqZ : (Q₁ 0 : ℤ) * gUp g 0 + (Q₁ 1 : ℤ) * gUp g 1 + (Q₁ 2 : ℤ) * gUp g 2 =
                (Q₂ 0 : ℤ) * gUp g 0 + (Q₂ 1 : ℤ) * gUp g 1 + (Q₂ 2 : ℤ) * gUp g 2 := by exact_mod_cast hdeq
            linarith only [hdeqZ]
        have hm_le : minMult3 (gUp g) i ≤ Q₂ i - Q₁ i :=
          minMult3_le (by omega) (by simp [R]) hrel
        let ei : Fin 3 → ℕ := fun t => if t = i then minMult3 (gUp g) i else 0
        have hei_D : ei ∈ D_UP g F δ := ⟨Q₂, hQ2, fun t => by
          by_cases ht : t = i
          · subst ht; simp [ei]; omega
          · simp [ei, ht]⟩
        have hei_I : ei ∈ I_UP H g δ := by
          change IntMem H ((dot3 ei (gUp g) : ℤ) + δ)
          rcases fin3_cases' i with rfl | rfl | rfl <;>
            simp only [ei, dot3, gUp, ↓reduceIte, Fin.reduceEq, zero_mul, zero_add, add_zero]
          · exact intMem_natCast_iff.mpr (by simpa [gUp] using h0)
          · exact intMem_natCast_iff.mpr (by simpa [gUp] using h1)
          · exact intMem_natCast_iff.mpr (by simpa [gUp] using h2)
        exact (hpart1_up ei).mp hei_I hei_D
      -- Pigeonhole on the 3 coordinates of P₂ - P₁
      have hg0 := hgUp_pos 0; have hg1 := hgUp_pos 1; have hg2 := hgUp_pos 2
      unfold dot3 at hdot_eq
      by_cases c0 : P₁ 0 < P₂ 0
      · by_cases c1 : P₁ 1 < P₂ 1
        · have c2 : P₂ 2 < P₁ 2 := by nlinarith only [hdot_eq, c0, c1, hg0, hg1, hg2]
          exact hkill P₂ P₁ hP2 hP1 2 c2 (fun j hj => by rcases fin3_cases' j with rfl | rfl | rfl <;> first | exact (hj rfl).elim | omega)
        · by_cases c2 : P₁ 2 < P₂ 2
          · have c1' : P₂ 1 < P₁ 1 := by nlinarith only [hdot_eq, c0, c2, hg0, hg1, hg2]
            exact hkill P₂ P₁ hP2 hP1 1 c1' (fun j hj => by rcases fin3_cases' j with rfl | rfl | rfl <;> first | exact (hj rfl).elim | omega)
          · exact hkill P₁ P₂ hP1 hP2 0 c0 (fun j hj => by rcases fin3_cases' j with rfl | rfl | rfl <;> first | exact (hj rfl).elim | omega)
      · by_cases c1 : P₁ 1 < P₂ 1
        · by_cases c2 : P₁ 2 < P₂ 2
          · have c0' : P₂ 0 < P₁ 0 := by nlinarith only [hdot_eq, c1, c2, hg0, hg1, hg2]
            exact hkill P₂ P₁ hP2 hP1 0 c0' (fun j hj => by rcases fin3_cases' j with rfl | rfl | rfl <;> first | exact (hj rfl).elim | omega)
          · exact hkill P₁ P₂ hP1 hP2 1 c1 (fun j hj => by rcases fin3_cases' j with rfl | rfl | rfl <;> first | exact (hj rfl).elim | omega)
        · by_cases c2 : P₁ 2 < P₂ 2
          · exact hkill P₁ P₂ hP1 hP2 2 c2 (fun j hj => by rcases fin3_cases' j with rfl | rfl | rfl <;> first | exact (hj rfl).elim | omega)
          · have heq : P₁ = P₂ := by
              funext t
              have e0 : P₁ 0 = P₂ 0 := by nlinarith only [hdot_eq, c0, c1, c2, hg0, hg1, hg2]
              have e1 : P₁ 1 = P₂ 1 := by nlinarith only [hdot_eq, c0, c1, c2, hg0, hg1, hg2]
              have e2 : P₁ 2 = P₂ 2 := by nlinarith only [hdot_eq, c0, c1, c2, hg0, hg1, hg2]
              rcases fin3_cases' t with rfl | rfl | rfl <;> assumption
            exact hne heq
  have hpart3_dn : (Z_DN g (F + δ)).ncard = 1 ↔
      (IntMem H ((minMult3 (gDn g) 0 * g 0 : ℕ) - (δ : ℤ)) ∧
       IntMem H ((minMult3 (gDn g) 1 * g 2 : ℕ) - (δ : ℤ)) ∧
       IntMem H ((minMult3 (gDn g) 2 * g 4 : ℕ) - (δ : ℤ))) := by
    have hcard1 : (Z_DN g (F + δ)).ncard = 1 ↔ ∀ Q₁ ∈ Z_DN g (F + δ), ∀ Q₂ ∈ Z_DN g (F + δ), Q₁ = Q₂ := by
      constructor
      · intro h1 Q₁ hQ1 Q₂ hQ2
        obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
        rw [ha] at hQ1 hQ2
        exact (Set.mem_singleton_iff.mp hQ1).trans (Set.mem_singleton_iff.mp hQ2).symm
      · intro hsub
        obtain ⟨Q₀, hQ0⟩ := hZdn_ne
        have heq : Z_DN g (F + δ) = {Q₀} := Set.ext fun Q =>
          ⟨fun hQ => Set.mem_singleton_iff.mpr (hsub Q hQ Q₀ hQ0),
           fun hQ => (Set.mem_singleton_iff.mp hQ) ▸ hQ0⟩
        rw [heq, Set.ncard_singleton]
    rw [hcard1]
    constructor
    · intro huniq
      have hmem_i : ∀ i : Fin 3, IntMem H ((minMult3 (gDn g) i * gDn g i : ℕ) - (δ : ℤ)) := by
        intro i
        by_contra hnot
        let ei : Fin 3 → ℕ := fun t => if t = i then minMult3 (gDn g) i else 0
        have hei_notI : ei ∉ I_DN H g δ := by
          intro hI
          apply hnot
          have hdot : dot3 ei (gDn g) = minMult3 (gDn g) i * gDn g i := by
            rcases fin3_cases' i with rfl | rfl | rfl <;> simp [ei, dot3]
          change IntMem H ((dot3 ei (gDn g) : ℤ) - δ) at hI
          rwa [hdot] at hI
        obtain ⟨Q, hQ, hle⟩ := of_not_not ((hpart1_dn ei).not.mp hei_notI)
        obtain ⟨hm_pos, r, hr⟩ := minMult3_spec (gDn g) hgDn_pos i
        let y : Fin 3 → ℕ := fun t => Q t - ei t
        let Q2 : Fin 3 → ℕ := fun t => y t + r t
        have hQ2_mem : Q2 ∈ Z_DN g (F + δ) := by
          change (dot3 Q2 (gDn g) : ℤ) = F + δ
          have hQeq : dot3 Q (gDn g) = dot3 y (gDn g) + minMult3 (gDn g) i * gDn g i := by
            have hsub_add : ∀ t : Fin 3, y t + ei t = Q t := fun t => Nat.sub_add_cancel (hle t)
            have hdot_ei : dot3 ei (gDn g) = minMult3 (gDn g) i * gDn g i := by
              rcases fin3_cases' i with rfl | rfl | rfl <;> simp [ei, dot3]
            have hsum : dot3 Q (gDn g) = dot3 y (gDn g) + dot3 ei (gDn g) := by
              unfold dot3
              have e0 := hsub_add 0; have e1 := hsub_add 1; have e2 := hsub_add 2
              rw [← e0, ← e1, ← e2]; ring
            omega
          have hQ2eq : dot3 Q2 (gDn g) = dot3 y (gDn g) + dot3 r (gDn g) := by
            unfold dot3 Q2; ring
          have hreq := hr.2
          change (dot3 Q (gDn g) : ℤ) = F + δ at hQ
          omega
        have hne : Q ≠ Q2 := by
          intro heq
          have hi := congrFun heq i
          have hli := hle i
          have hri := hr.1
          simp only [Q2, y, ei, ↓reduceIte, hri, add_zero] at hi hli
          omega
        exact hne (huniq Q hQ Q2 hQ2_mem)
      exact ⟨hmem_i 0, hmem_i 1, hmem_i 2⟩
    · rintro ⟨h0, h1, h2⟩ Q₁ hQ1 Q₂ hQ2
      by_contra hne
      have hdot_eq : dot3 Q₁ (gDn g) = dot3 Q₂ (gDn g) := by
        change (dot3 Q₁ (gDn g) : ℤ) = F + δ at hQ1
        change (dot3 Q₂ (gDn g) : ℤ) = F + δ at hQ2
        omega
      have hkill : ∀ (P₁ P₂ : Fin 3 → ℕ), P₁ ∈ Z_DN g (F + δ) → P₂ ∈ Z_DN g (F + δ) →
          ∀ i : Fin 3, P₁ i < P₂ i → (∀ j : Fin 3, j ≠ i → P₂ j ≤ P₁ j) → False := by
        intro P₁ P₂ hP1 hP2 i hlt hle
        have hdeq : dot3 P₁ (gDn g) = dot3 P₂ (gDn g) := by
          change (dot3 P₁ (gDn g) : ℤ) = F + δ at hP1
          change (dot3 P₂ (gDn g) : ℤ) = F + δ at hP2
          omega
        let R : Fin 3 → ℕ := fun j => if j = i then 0 else P₁ j - P₂ j
        have hrel : (P₂ i - P₁ i) * gDn g i = dot3 R (gDn g) := by
          rcases fin3_cases' i with rfl | rfl | rfl
          · have h1 := hle 1 (by decide); have h2 := hle 2 (by decide)
            simp only [R, dot3, ↓reduceIte, Fin.reduceEq, zero_mul, zero_add]
            unfold dot3 at hdeq; zify [Nat.le_of_lt hlt, h1, h2]
            have hdeqZ : (P₁ 0 : ℤ) * gDn g 0 + (P₁ 1 : ℤ) * gDn g 1 + (P₁ 2 : ℤ) * gDn g 2 =
                (P₂ 0 : ℤ) * gDn g 0 + (P₂ 1 : ℤ) * gDn g 1 + (P₂ 2 : ℤ) * gDn g 2 := by exact_mod_cast hdeq
            linarith only [hdeqZ]
          · have h0 := hle 0 (by decide); have h2 := hle 2 (by decide)
            simp only [R, dot3, ↓reduceIte, Fin.reduceEq, zero_mul, add_zero]
            unfold dot3 at hdeq; zify [Nat.le_of_lt hlt, h0, h2]
            have hdeqZ : (P₁ 0 : ℤ) * gDn g 0 + (P₁ 1 : ℤ) * gDn g 1 + (P₁ 2 : ℤ) * gDn g 2 =
                (P₂ 0 : ℤ) * gDn g 0 + (P₂ 1 : ℤ) * gDn g 1 + (P₂ 2 : ℤ) * gDn g 2 := by exact_mod_cast hdeq
            linarith only [hdeqZ]
          · have h0 := hle 0 (by decide); have h1 := hle 1 (by decide)
            simp only [R, dot3, ↓reduceIte, Fin.reduceEq, zero_mul, add_zero]
            unfold dot3 at hdeq; zify [Nat.le_of_lt hlt, h0, h1]
            have hdeqZ : (P₁ 0 : ℤ) * gDn g 0 + (P₁ 1 : ℤ) * gDn g 1 + (P₁ 2 : ℤ) * gDn g 2 =
                (P₂ 0 : ℤ) * gDn g 0 + (P₂ 1 : ℤ) * gDn g 1 + (P₂ 2 : ℤ) * gDn g 2 := by exact_mod_cast hdeq
            linarith only [hdeqZ]
        have hm_le : minMult3 (gDn g) i ≤ P₂ i - P₁ i :=
          minMult3_le (by omega) (by simp [R]) hrel
        let ei : Fin 3 → ℕ := fun t => if t = i then minMult3 (gDn g) i else 0
        have hei_D : ei ∈ D_DN g F δ := ⟨P₂, hP2, fun t => by
          by_cases ht : t = i
          · subst ht; simp [ei]; omega
          · simp [ei, ht]⟩
        have hei_I : ei ∈ I_DN H g δ := by
          change IntMem H ((dot3 ei (gDn g) : ℤ) - δ)
          rcases fin3_cases' i with rfl | rfl | rfl <;>
            simp only [ei, dot3, gDn, ↓reduceIte, Fin.reduceEq, zero_mul, zero_add, add_zero]
          · simpa [gDn] using h0
          · simpa [gDn] using h1
          · simpa [gDn] using h2
        exact (hpart1_dn ei).mp hei_I hei_D
      have hg0 := hgDn_pos 0; have hg1 := hgDn_pos 1; have hg2 := hgDn_pos 2
      unfold dot3 at hdot_eq
      by_cases c0 : Q₁ 0 < Q₂ 0
      · by_cases c1 : Q₁ 1 < Q₂ 1
        · have c2 : Q₂ 2 < Q₁ 2 := by nlinarith only [hdot_eq, c0, c1, hg0, hg1, hg2]
          exact hkill Q₂ Q₁ hQ2 hQ1 2 c2 (fun j hj => by rcases fin3_cases' j with rfl | rfl | rfl <;> first | exact (hj rfl).elim | omega)
        · by_cases c2 : Q₁ 2 < Q₂ 2
          · have c1' : Q₂ 1 < Q₁ 1 := by nlinarith only [hdot_eq, c0, c2, hg0, hg1, hg2]
            exact hkill Q₂ Q₁ hQ2 hQ1 1 c1' (fun j hj => by rcases fin3_cases' j with rfl | rfl | rfl <;> first | exact (hj rfl).elim | omega)
          · exact hkill Q₁ Q₂ hQ1 hQ2 0 c0 (fun j hj => by rcases fin3_cases' j with rfl | rfl | rfl <;> first | exact (hj rfl).elim | omega)
      · by_cases c1 : Q₁ 1 < Q₂ 1
        · by_cases c2 : Q₁ 2 < Q₂ 2
          · have c0' : Q₂ 0 < Q₁ 0 := by nlinarith only [hdot_eq, c1, c2, hg0, hg1, hg2]
            exact hkill Q₂ Q₁ hQ2 hQ1 0 c0' (fun j hj => by rcases fin3_cases' j with rfl | rfl | rfl <;> first | exact (hj rfl).elim | omega)
          · exact hkill Q₁ Q₂ hQ1 hQ2 1 c1 (fun j hj => by rcases fin3_cases' j with rfl | rfl | rfl <;> first | exact (hj rfl).elim | omega)
        · by_cases c2 : Q₁ 2 < Q₂ 2
          · exact hkill Q₁ Q₂ hQ1 hQ2 2 c2 (fun j hj => by rcases fin3_cases' j with rfl | rfl | rfl <;> first | exact (hj rfl).elim | omega)
          · have heq : Q₁ = Q₂ := by
              funext t
              have e0 : Q₁ 0 = Q₂ 0 := by nlinarith only [hdot_eq, c0, c1, c2, hg0, hg1, hg2]
              have e1 : Q₁ 1 = Q₂ 1 := by nlinarith only [hdot_eq, c0, c1, c2, hg0, hg1, hg2]
              have e2 : Q₁ 2 = Q₂ 2 := by nlinarith only [hdot_eq, c0, c1, c2, hg0, hg1, hg2]
              rcases fin3_cases' t with rfl | rfl | rfl <;> assumption
            exact hne heq
  -- Part (4): X-jump implies m₃ g₃ + δ ∈ H and m'₂ g₂ - δ ∈ H
  have hpart4 : ∀ h₁ K : ℕ, IsContiguousWalk (B0145 g) δ h₁ K → HasXJump g F δ h₁ K →
      minMult3 (gUp g) 1 * g 3 + δ ∈ H ∧
      IntMem H ((minMult3 (gDn g) 1 * g 2 : ℕ) - (δ : ℤ)) := by
    rintro h₁ K hwalk ⟨r₀, hr0_1, hr0_K, hX_prev, hX_cur⟩
    have hcur_slot : h₁ + r₀ * δ ∈ B0145 g := hwalk.2 r₀ hr0_K
    have hprev_slot : h₁ + (r₀ - 1) * δ ∈ B0145 g := hwalk.2 (r₀ - 1) (by omega)
    have hcur_no1 : ¬ IntMem H (W05 g F (h₁ + r₀ * δ) - g 1) := by
      intro hm
      apply (hS.symmetric _).mp hm
      have heq : F - (W05 g F (h₁ + r₀ * δ) - g 1) = ((h₁ + r₀ * δ : ℕ) : ℤ) - g 4 := by
        unfold W05; omega
      rw [heq, ← hS.generates]
      exact mem_rosales_of_mem_compPartition (by rw [hcur_slot]; simp : matchedPair 2 ∈ compPartition g _)
        (Finset.mem_insert_self _ _)
    have hcur_no5 : ¬ IntMem H (W05 g F (h₁ + r₀ * δ) - g 5) := by
      intro hm
      apply (hS.symmetric _).mp hm
      have heq : F - (W05 g F (h₁ + r₀ * δ) - g 5) = ((h₁ + r₀ * δ : ℕ) : ℤ) - g 0 := by
        unfold W05; omega
      rw [heq, ← hS.generates]
      exact mem_rosales_of_mem_compPartition (by rw [hcur_slot]; simp : matchedPair 0 ∈ compPartition g _)
        (Finset.mem_insert_self _ _)
    have hm3_ge : cHi6 g 1 ≤ minMult3 (gUp g) 1 := by
      by_contra hlt
      obtain ⟨hm3_pos, r, hr⟩ := minMult3_spec (gUp g) hgUp_pos 1
      have hre : minMult3 (gUp g) 1 * g 3 = r 0 * g 1 + r 2 * g 5 := by
        have h := hr.2; have h1 := hr.1; simp only [dot3, gUp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, h1, zero_mul, add_zero] at h
        exact h
      have hr02_pos : 0 < r 0 ∨ 0 < r 2 := by
        by_contra h0; push Not at h0
        have hz0 : r 0 = 0 := by omega
        have hz2 : r 2 = 0 := by omega
        have hg3 := hS.gen_pos 3
        rw [hz0, hz2] at hre; nlinarith only [hre, hm3_pos, hg3]
      have hdecomp : (cHi6 g 1 - 1) * g 3 = (cHi6 g 1 - 1 - minMult3 (gUp g) 1) * g 3 + r 0 * g 1 + r 2 * g 5 := by
        have hle : minMult3 (gUp g) 1 ≤ cHi6 g 1 - 1 := by omega
        have h1 : (cHi6 g 1 - 1) * g 3 = (cHi6 g 1 - 1 - minMult3 (gUp g) 1) * g 3 + minMult3 (gUp g) 1 * g 3 := by
          have : cHi6 g 1 - 1 = (cHi6 g 1 - 1 - minMult3 (gUp g) 1) + minMult3 (gUp g) 1 := by omega
          conv_lhs => rw [this, add_mul]
        omega
      rcases hr02_pos with hr0 | hr2
      · apply hcur_no1
        rw [hX_cur, hdecomp]
        refine ⟨(cHi6 g 1 - 1 - minMult3 (gUp g) 1) * g 3 + (r 0 - 1) * g 1 + r 2 * g 5,
          H.add_mem (H.add_mem (H.nsmul_mem (hS.gen_mem 3) _) (H.nsmul_mem (hS.gen_mem 1) _))
            (H.nsmul_mem (hS.gen_mem 5) _), ?_⟩
        have : r 0 * g 1 = (r 0 - 1) * g 1 + g 1 := by
          have : r 0 = (r 0 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        push_cast; omega
      · apply hcur_no5
        rw [hX_cur, hdecomp]
        refine ⟨(cHi6 g 1 - 1 - minMult3 (gUp g) 1) * g 3 + r 0 * g 1 + (r 2 - 1) * g 5,
          H.add_mem (H.add_mem (H.nsmul_mem (hS.gen_mem 3) _) (H.nsmul_mem (hS.gen_mem 1) _))
            (H.nsmul_mem (hS.gen_mem 5) _), ?_⟩
        have : r 2 * g 5 = (r 2 - 1) * g 5 + g 5 := by
          have : r 2 = (r 2 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        push_cast; omega
    have hm3_mem : minMult3 (gUp g) 1 * g 3 + δ ∈ H := by
      have haxis : cHi6 g 1 * g 3 + δ ∈ H := by
        have h := hup_axis 1
        change IntMem H ((dot3 (fun t => if t = 1 then cHi6 g 1 else 0) (gUp g) : ℤ) + δ) at h
        have h' : IntMem H ((cHi6 g 1 * g 3 + δ : ℕ) : ℤ) := by
          simpa [dot3, gUp] using h
        exact intMem_natCast_iff.mp h' 
      have heq : minMult3 (gUp g) 1 * g 3 + δ =
          (minMult3 (gUp g) 1 - cHi6 g 1) * g 3 + (cHi6 g 1 * g 3 + δ) := by
        have : minMult3 (gUp g) 1 = (minMult3 (gUp g) 1 - cHi6 g 1) + cHi6 g 1 := by omega
        have hmul : minMult3 (gUp g) 1 * g 3 = (minMult3 (gUp g) 1 - cHi6 g 1) * g 3 + cHi6 g 1 * g 3 := by
          conv_lhs => rw [this, add_mul]
        omega
      rw [heq]; exact H.add_mem (H.nsmul_mem (hS.gen_mem 3) _) haxis
    -- Symmetric DN half for m'₂ g₂ - δ ∈ H
    have hprev_no0 : ¬ IntMem H (W05 g F (h₁ + (r₀ - 1) * δ) - g 0) := by
      intro hm
      apply (hS.symmetric _).mp hm
      have heq : F - (W05 g F (h₁ + (r₀ - 1) * δ) - g 0) = ((h₁ + (r₀ - 1) * δ : ℕ) : ℤ) - g 5 := by
        unfold W05; omega
      rw [heq, ← hS.generates]
      exact mem_rosales_of_mem_compPartition (by rw [hprev_slot]; simp : matchedPair 2 ∈ compPartition g _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hprev_no4 : ¬ IntMem H (W05 g F (h₁ + (r₀ - 1) * δ) - g 4) := by
      intro hm
      apply (hS.symmetric _).mp hm
      have heq : F - (W05 g F (h₁ + (r₀ - 1) * δ) - g 4) = ((h₁ + (r₀ - 1) * δ : ℕ) : ℤ) - g 1 := by
        unfold W05; omega
      rw [heq, ← hS.generates]
      exact mem_rosales_of_mem_compPartition (by rw [hprev_slot]; simp : matchedPair 0 ∈ compPartition g _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hm2_ge : cLo6 g 1 ≤ minMult3 (gDn g) 1 := by
      by_contra hlt
      obtain ⟨hm2_pos, r, hr⟩ := minMult3_spec (gDn g) hgDn_pos 1
      have hre : minMult3 (gDn g) 1 * g 2 = r 0 * g 0 + r 2 * g 4 := by
        have h := hr.2; have h1 := hr.1; simp only [dot3, gDn, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, h1, zero_mul, add_zero] at h
        exact h
      have hr02_pos : 0 < r 0 ∨ 0 < r 2 := by
        by_contra h0; push Not at h0
        have hz0 : r 0 = 0 := by omega
        have hz2 : r 2 = 0 := by omega
        have hg2 := hS.gen_pos 2
        rw [hz0, hz2] at hre; nlinarith only [hre, hm2_pos, hg2]
      have hdecomp : (cLo6 g 1 - 1) * g 2 = (cLo6 g 1 - 1 - minMult3 (gDn g) 1) * g 2 + r 0 * g 0 + r 2 * g 4 := by
        have hle : minMult3 (gDn g) 1 ≤ cLo6 g 1 - 1 := by omega
        have h1 : (cLo6 g 1 - 1) * g 2 = (cLo6 g 1 - 1 - minMult3 (gDn g) 1) * g 2 + minMult3 (gDn g) 1 * g 2 := by
          have : cLo6 g 1 - 1 = (cLo6 g 1 - 1 - minMult3 (gDn g) 1) + minMult3 (gDn g) 1 := by omega
          conv_lhs => rw [this, add_mul]
        omega
      rcases hr02_pos with hr0 | hr2
      · apply hprev_no0
        rw [hX_prev, hdecomp]
        refine ⟨(cLo6 g 1 - 1 - minMult3 (gDn g) 1) * g 2 + (r 0 - 1) * g 0 + r 2 * g 4,
          H.add_mem (H.add_mem (H.nsmul_mem (hS.gen_mem 2) _) (H.nsmul_mem (hS.gen_mem 0) _))
            (H.nsmul_mem (hS.gen_mem 4) _), ?_⟩
        have : r 0 * g 0 = (r 0 - 1) * g 0 + g 0 := by
          have : r 0 = (r 0 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        push_cast; omega
      · apply hprev_no4
        rw [hX_prev, hdecomp]
        refine ⟨(cLo6 g 1 - 1 - minMult3 (gDn g) 1) * g 2 + r 0 * g 0 + (r 2 - 1) * g 4,
          H.add_mem (H.add_mem (H.nsmul_mem (hS.gen_mem 2) _) (H.nsmul_mem (hS.gen_mem 0) _))
            (H.nsmul_mem (hS.gen_mem 4) _), ?_⟩
        have : r 2 * g 4 = (r 2 - 1) * g 4 + g 4 := by
          have : r 2 = (r 2 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        push_cast; omega
    have hm2_mem : IntMem H ((minMult3 (gDn g) 1 * g 2 : ℕ) - (δ : ℤ)) := by
      have haxis : IntMem H ((cLo6 g 1 * g 2 : ℕ) - (δ : ℤ)) := by
        have h := hdn_axis 1
        change IntMem H ((dot3 (fun t => if t = 1 then cLo6 g 1 else 0) (gDn g) : ℤ) - δ) at h
        simpa [dot3, gDn] using h
      obtain ⟨w, hwH, hweq⟩ := haxis
      refine ⟨(minMult3 (gDn g) 1 - cLo6 g 1) * g 2 + w,
        H.add_mem (H.nsmul_mem (hS.gen_mem 2) _) hwH, ?_⟩
      have hmul : minMult3 (gDn g) 1 * g 2 = (minMult3 (gDn g) 1 - cLo6 g 1) * g 2 + cLo6 g 1 * g 2 := by
        have : minMult3 (gDn g) 1 = (minMult3 (gDn g) 1 - cLo6 g 1) + cLo6 g 1 := by omega
        conv_lhs => rw [this, add_mul]
      push_cast; omega
    exact ⟨hm3_mem, hm2_mem⟩
  exact ⟨⟨hpart1_up, hpart1_dn⟩, ⟨hpart2_up, hpart2_dn⟩, ⟨hpart3_up, hpart3_dn⟩, hpart4⟩

/-! ### Lemma 2.5: Unconditional Axis Bounds -/

/-- Pair-symmetric UP axis bound: if `h₁` has isolated matched pairs `p ≠ q`,
`h₁ = a_p g_{2p} + b_p g_{2p+1}` is unwrapped with `a_p, b_p ≥ 1`, `h₁ + δ ∈ H`
(actually `h₁ + δ - (b_p + 1) g_{2p+1} = (a_p - 1) g_{2p} ∈ H`), and `h₁ - δ = dot3 x (gUp g)`,
then `x p ≤ b_p`. -/
private theorem axis_bound_up_pair {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h₁ : ℕ} {p q : Fin 3} (hpq : p ≠ q)
    (hp_c : matchedPair p ∈ compPartition g h₁) (hq_c : matchedPair q ∈ compPartition g h₁)
    {ap bp : ℕ} (hrep : IsUnwrappedRep6 g p h₁ ap bp)
    {x : Fin 3 → ℕ} (hx : (dot3 x (gUp g) : ℤ) = (h₁ : ℤ) - (δ : ℤ)) :
    x p ≤ bp := by
  let ip0 : Fin 6 := ⟨2 * p.val, by omega⟩
  let ip1 : Fin 6 := ⟨2 * p.val + 1, by omega⟩
  let iq0 : Fin 6 := ⟨2 * q.val, by omega⟩
  have hstep_p : g ip1 = g ip0 + δ := hS.step p
  have hmp_ne : matchedPair p ≠ matchedPair q := by
    intro heq
    have hm : ip0 ∈ matchedPair q := heq ▸ (Finset.mem_insert_self _ _)
    simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm
    have := Fin.val_ne_of_ne hpq; change 2 * p.val = 2 * q.val ∨ 2 * p.val = 2 * q.val + 1 at hm; omega
  obtain ⟨⟨a0, b0⟩, ⟨hrep0, ha0, hb0⟩, huniq0⟩ := pair_component_rep hS p hp_c ⟨matchedPair q, hq_c, hmp_ne.symm⟩
  have heq_ab : ap = a0 ∧ bp = b0 := unwrapped_unique (k := 3) hS p hrep hrep0
  have hap1 : 1 ≤ ap := by omega
  have hbp1 : 1 ≤ bp := by omega
  have hrep_eq : ap * g ip0 + bp * g ip1 = h₁ := hrep.2.2
  -- Show h₁ - (bp + 1) * g ip1 ∉ H
  have hnot_sub : ¬ IntMem H ((h₁ : ℤ) - ((bp + 1) * g ip1 : ℕ)) := by
    intro hmem
    obtain ⟨w, hwH, hweq⟩ := hmem
    -- w excludes every outside generator (else h₁ has a cross-edge between ip1 and that generator)
    have hw_no_out : ∀ v : Fin 6, v ∉ matchedPairK p → ¬ IntMem H ((w : ℤ) - g v) := by
      intro v hv ⟨m, hmH, hmeq⟩
      have hne : ip1 ≠ v := fun heq => hv (heq ▸ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hedge : hasRosalesEdge g h₁ ip1 v := by
        refine ⟨hne, ?_⟩
        rw [signedDivisorFace_pair_iff _ g h₁ hne, hS.generates]
        refine ⟨m + bp * g ip1, H.add_mem hmH (H.nsmul_mem (hS.gen_mem ip1) _), ?_⟩
        have : (bp + 1) * g ip1 = bp * g ip1 + g ip1 := by ring
        push_cast; omega
      by_cases hv_in : ∃ B ∈ compPartition g h₁, v ∈ B
      · obtain ⟨B, hB, hvB⟩ := hv_in
        exact no_edge_between_distinct_comps hp_c hB (fun heq => hv (by change v ∈ matchedPair p; rw [heq]; exact hvB))
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hvB hedge
      · push Not at hv_in
        apply not_mem_rosales_of_not_in_compPartition hv_in
        rw [hS.generates]
        refine ⟨m + (bp + 1) * g ip1, H.add_mem hmH (H.nsmul_mem (hS.gen_mem ip1) _), ?_⟩
        push_cast at hweq hmeq ⊢; linarith only [hweq, hmeq]
    have hw_pair : w ∈ pairSubmonoid6 g p := mem_pairSubmonoid_of_excludes_outside (k := 3) hS p hwH hw_no_out
    obtain ⟨wa, wb, hwab⟩ := (mem_pairSubmonoid_iff (k := 3) g p).mp hw_pair
    have hrep_new : wa * g ip0 + (wb + bp + 1) * g ip1 = h₁ := by
      change wa * g ip0 + wb * g ip1 = w at hwab
      have : (wb + bp + 1) * g ip1 = wb * g ip1 + (bp + 1) * g ip1 := by ring
      omega
    -- By nowrap_pair, this representation is also unwrapped, contradicting uniqueness!
    have hno_cross : ∀ u ∈ matchedPairK p, ∀ v : Fin 6, v ∉ matchedPairK p → ¬ hasRosalesEdge g h₁ u v := by
      intro u hu v hv hedge
      by_cases hv_in : ∃ B ∈ compPartition g h₁, v ∈ B
      · obtain ⟨B, hB, hvB⟩ := hv_in
        exact no_edge_between_distinct_comps hp_c hB (fun heq => hv (by change v ∈ matchedPair p; rw [heq]; exact hvB)) hu hvB hedge
      · push Not at hv_in
        apply not_mem_rosales_of_not_in_compPartition hv_in
        obtain ⟨m, hm, hme⟩ := (signedDivisorFace_pair_iff _ g h₁ hedge.1).mp hedge.2
        refine ⟨m + g u, AddSubmonoid.add_mem _ hm (AddSubmonoid.subset_closure ⟨u, rfl⟩), ?_⟩
        push_cast; linarith
    have hout : ∃ v : Fin 6, v ∉ matchedPairK p ∧ IntMem H ((h₁ : ℤ) - g v) := by
      refine ⟨iq0, ?_, ?_⟩
      · intro hm
        simp only [matchedPairK, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm
        have := Fin.val_ne_of_ne hpq; change 2 * q.val = 2 * p.val ∨ 2 * q.val = 2 * p.val + 1 at hm; omega
      · rw [← hS.generates]
        exact mem_rosales_of_mem_compPartition hq_c (Finset.mem_insert_self _ _)
    have hnw := nowrap_pair (k := 3) hS p hno_cross hout wa (wb + bp + 1) hrep_new
    have huniq := unwrapped_unique (k := 3) hS p ⟨hnw.1, hnw.2, hrep_new⟩ hrep
    omega
  -- Now assume for contradiction x p ≥ bp + 1
  by_contra hgt
  set t := bp + 1
  have hxp_ge : t ≤ x p := by omega
  let x' : Fin 3 → ℕ := fun j => if j = p then x p - t else x j
  have hdot_x' : (dot3 x' (gUp g) : ℤ) = (dot3 x (gUp g) : ℤ) - ((t * g ip1 : ℕ) : ℤ) := by
    have h1 : x p * g ip1 = (x p - t) * g ip1 + t * g ip1 := by
      have : x p = (x p - t) + t := by omega
      conv_lhs => rw [this, add_mul]
    have hgp : g ip1 = gUp g p := by rcases fin3_cases' p with rfl | rfl | rfl <;> rfl
    rw [hgp] at h1 ⊢
    rcases fin3_cases' p with rfl | rfl | rfl <;>
      (simp only [x', dot3, ↓reduceIte, Fin.reduceEq] at h1 ⊢;
       push_cast at h1 ⊢; linarith only [h1])
  have hx'_notI : x' ∉ I_UP H g δ := by
    intro hI
    apply hnot_sub
    change IntMem H ((dot3 x' (gUp g) : ℤ) + δ) at hI
    have heq : (dot3 x' (gUp g) : ℤ) + δ = (h₁ : ℤ) - ((t * g ip1 : ℕ) : ℤ) := by omega
    rwa [heq] at hI
  have hdual := (proposition_2_4_z3dual_proved hS).1.1
  obtain ⟨P, hP, hle⟩ := of_not_not ((hdual x').not.mp hx'_notI)
  -- Show P p = x p - t (because W_UP(x' + e_p) = ap * g ip0 ∈ H)
  have hPp_eq : P p = x p - t := by
    by_contra hne
    have hPp_ge : x p - t + 1 ≤ P p := by have := hle p; simp [x'] at this; omega
    let x'' : Fin 3 → ℕ := fun j => if j = p then x p - t + 1 else x j
    have hx''_D : x'' ∈ D_UP g F δ := ⟨P, hP, fun j => by
      by_cases hj : j = p
      · subst hj; simp [x'', hPp_ge]
      · have := hle j; simpa [x'', x', hj] using this⟩
    have hx''_I : x'' ∈ I_UP H g δ := by
      change IntMem H ((dot3 x'' (gUp g) : ℤ) + δ)
      have hdot_x'' : (dot3 x'' (gUp g) : ℤ) = (dot3 x' (gUp g) : ℤ) + g ip1 := by
        have hgp : g ip1 = gUp g p := by rcases fin3_cases' p with rfl | rfl | rfl <;> rfl
        rw [hgp]
        rcases fin3_cases' p with rfl | rfl | rfl <;>
          (simp only [x'', x', dot3, ↓reduceIte, Fin.reduceEq]; push_cast; ring)
      have heq : (dot3 x'' (gUp g) : ℤ) + δ = (ap * g ip0 : ℕ) := by
        have : t * g ip1 = bp * g ip1 + g ip1 := by ring
        push_cast; omega
      rw [heq, intMem_natCast_iff]
      exact H.nsmul_mem (hS.gen_mem ip0) ap
    exact (hdual x'').mp hx''_I hx''_D
  -- Compute F - (h₁ - t g ip1) = ∑_{j ≠ p} (P j - x j) * gUp g j
  have hF_diff : F - ((h₁ : ℤ) - ((t * g ip1 : ℕ) : ℤ)) =
      dot3 (fun j => P j - x' j) (gUp g) := by
    have hadd : dot3 (fun j => P j - x' j) (gUp g) + dot3 x' (gUp g) = dot3 P (gUp g) := by
      unfold dot3
      have e0 : (P 0 - x' 0) * gUp g 0 + x' 0 * gUp g 0 = P 0 * gUp g 0 := by
        rw [← add_mul, Nat.sub_add_cancel (hle 0)]
      have e1 : (P 1 - x' 1) * gUp g 1 + x' 1 * gUp g 1 = P 1 * gUp g 1 := by
        rw [← add_mul, Nat.sub_add_cancel (hle 1)]
      have e2 : (P 2 - x' 2) * gUp g 2 + x' 2 * gUp g 2 = P 2 * gUp g 2 := by
        rw [← add_mul, Nat.sub_add_cancel (hle 2)]
      dsimp only; linarith only [e0, e1, e2]
    change (dot3 P (gUp g) : ℤ) = F - δ at hP
    have haddZ : (dot3 (fun j => P j - x' j) (gUp g) : ℤ) + (dot3 x' (gUp g) : ℤ) = (dot3 P (gUp g) : ℤ) := by
      exact_mod_cast hadd
    omega
  by_cases hex : ∃ j : Fin 3, 1 ≤ P j - x' j
  · obtain ⟨j, hj1⟩ := hex
    -- Lower one copy of g_{2j+1} -> g_{2j} + δ to put F - (h₂ - t g ip1) ∈ H, contradicting (ap - 1) g ip0 ∈ H!
    have hj_step : g ⟨2 * j.val + 1, by omega⟩ = g ⟨2 * j.val, by omega⟩ + δ := hS.step j
    have hF_h2 : IntMem H (F - ((h₁ + δ : ℕ) - ((t * g ip1 : ℕ) : ℤ))) := by
      let dvec : Fin 3 → ℕ := fun u => if u = j then P j - x' j - 1 else P u - x' u
      refine ⟨dot3 dvec (gUp g) + g ⟨2 * j.val, by omega⟩,
        H.add_mem (dot3_gUp_mem hS dvec) (hS.gen_mem _), ?_⟩
      have hdot_d : dot3 (fun u => P u - x' u) (gUp g) =
          dot3 dvec (gUp g) + g ⟨2 * j.val + 1, by omega⟩ := by
        have hgj : g ⟨2 * j.val + 1, by omega⟩ = gUp g j := by rcases fin3_cases' j with rfl | rfl | rfl <;> rfl
        have h1 : (P j - x' j) * gUp g j = (P j - x' j - 1) * gUp g j + gUp g j := by
          have : P j - x' j = (P j - x' j - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        rw [hgj]
        rcases fin3_cases' j with rfl | rfl | rfl <;>
          (simp only [dvec, dot3, ↓reduceIte, Fin.reduceEq]; linarith only [h1])
      push_cast; omega
    have hh2_mem : IntMem H (((h₁ + δ : ℕ) : ℤ) - ((t * g ip1 : ℕ) : ℤ)) := by
      have heq : ((h₁ + δ : ℕ) : ℤ) - ((t * g ip1 : ℕ) : ℤ) = ((ap - 1) * g ip0 : ℕ) := by
        have h1 : ap * g ip0 = (ap - 1) * g ip0 + g ip0 := by
          have : ap = (ap - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have h2 : t * g ip1 = bp * g ip1 + g ip1 := by ring
        push_cast; omega
      rw [heq, intMem_natCast_iff]
      exact H.nsmul_mem (hS.gen_mem ip0) (ap - 1)
    exact (hS.symmetric _).mp hh2_mem hF_h2
  · -- P = x', so F = h₁ - t g ip1; then W_{2q, 2p+1}(h₁) ∈ H contradicts minimal generation of g_{2q}!
    push Not at hex
    have hdiff0 : dot3 (fun j => P j - x' j) (gUp g) = 0 := by
      have e0 : P 0 - x' 0 = 0 := by have := hex 0; omega
      have e1 : P 1 - x' 1 = 0 := by have := hex 1; omega
      have e2 : P 2 - x' 2 = 0 := by have := hex 2; omega
      simp [dot3, e0, e1, e2]
    have hF_eq : F = (h₁ : ℤ) - ((t * g ip1 : ℕ) : ℤ) := by
      rw [hdiff0] at hF_diff; simp only [Nat.cast_zero] at hF_diff; linarith only [hF_diff]
    have hno_qp : ¬ IntMem H ((h₁ : ℤ) - g iq0 - g ip1) := by
      intro hm
      have hne : iq0 ≠ ip1 := fun heq => by
        have h1 : (iq0 : ℕ) = (ip1 : ℕ) := congrArg Fin.val heq
        change 2 * q.val = 2 * p.val + 1 at h1; omega
      apply no_edge_between_distinct_comps hq_c hp_c hmp_ne.symm
        (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      refine ⟨hne, ?_⟩
      rw [signedDivisorFace_pair_iff _ g h₁ hne, hS.generates]; exact hm
    have hW_H : IntMem H (F - (h₁ : ℤ) + g iq0 + g ip1) := by
      have hc := hS.symmetric.complement_of_gap hno_qp
      have heq : F - ((h₁ : ℤ) - g iq0 - g ip1) = F - (h₁ : ℤ) + g iq0 + g ip1 := by ring
      rwa [heq] at hc
    obtain ⟨w, hwH, hweq⟩ := hW_H
    have hgiq0 : g iq0 = w + bp * g ip1 := by
      have : t * g ip1 = bp * g ip1 + g ip1 := by ring
      omega
    have hat := hS.gen_atom iq0
    rcases hat.2.2 w hwH (bp * g ip1) (H.nsmul_mem (hS.gen_mem ip1) bp) hgiq0 with hw0 | hbp0
    · have heq : g iq0 = bp * g ip1 := by omega
      have hbp_eq1 : bp = 1 := by
        by_contra hne1
        have hbp2 : 2 ≤ bp := by omega
        have hsplit := hat.2.2 (g ip1) (hS.gen_mem ip1) ((bp - 1) * g ip1)
          (H.nsmul_mem (hS.gen_mem ip1) _) (by
            have : bp * g ip1 = g ip1 + (bp - 1) * g ip1 := by
              have : bp = 1 + (bp - 1) := by omega
              conv_lhs => rw [this, add_mul, one_mul]
            omega)
        rcases hsplit with h0 | h0
        · have := hS.gen_pos ip1; omega
        · have : 0 < (bp - 1) * g ip1 := Nat.mul_pos (by omega) (hS.gen_pos ip1); omega
      rw [hbp_eq1, one_mul] at heq
      have hval := congrArg Fin.val (hS.injective heq)
      change 2 * q.val = 2 * p.val + 1 at hval; omega
    · have : 0 < bp * g ip1 := Nat.mul_pos hbp1 (hS.gen_pos ip1); omega

/-- Pair-symmetric DN axis bound (mirror of `axis_bound_up_pair`): for `hK` with
isolated matched pairs `p ≠ q`, `hK = a_p g_{2p} + b_p g_{2p+1}` unwrapped, and
`hK + δ = dot3 x' (gDn g)`, we have `x' p ≤ a_p`. -/
private theorem axis_bound_dn_pair {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {hK : ℕ} {p q : Fin 3} (hpq : p ≠ q)
    (hp_c : matchedPair p ∈ compPartition g hK) (hq_c : matchedPair q ∈ compPartition g hK)
    {ap bp : ℕ} (hrep : IsUnwrappedRep6 g p hK ap bp)
    {x : Fin 3 → ℕ} (hx : dot3 x (gDn g) = hK + δ) :
    x p ≤ ap := by
  let ip0 : Fin 6 := ⟨2 * p.val, by omega⟩
  let ip1 : Fin 6 := ⟨2 * p.val + 1, by omega⟩
  let iq1 : Fin 6 := ⟨2 * q.val + 1, by omega⟩
  have hstep_p : g ip1 = g ip0 + δ := hS.step p
  have hmp_ne : matchedPair p ≠ matchedPair q := by
    intro heq
    have hm : ip0 ∈ matchedPair q := heq ▸ (Finset.mem_insert_self _ _)
    simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm
    have := Fin.val_ne_of_ne hpq; change 2 * p.val = 2 * q.val ∨ 2 * p.val = 2 * q.val + 1 at hm; omega
  obtain ⟨⟨a0, b0⟩, ⟨hrep0, ha0, hb0⟩, _⟩ := pair_component_rep hS p hp_c ⟨matchedPair q, hq_c, hmp_ne.symm⟩
  have heq_ab : ap = a0 ∧ bp = b0 := unwrapped_unique (k := 3) hS p hrep hrep0
  have hap1 : 1 ≤ ap := by omega
  have hbp1 : 1 ≤ bp := by omega
  have hrep_eq : ap * g ip0 + bp * g ip1 = hK := hrep.2.2
  have hnot_sub : ¬ IntMem H ((hK : ℤ) - ((ap + 1) * g ip0 : ℕ)) := by
    intro hmem
    obtain ⟨w, hwH, hweq⟩ := hmem
    have hw_no_out : ∀ v : Fin 6, v ∉ matchedPairK p → ¬ IntMem H ((w : ℤ) - g v) := by
      intro v hv ⟨m, hmH, hmeq⟩
      have hne : ip0 ≠ v := fun heq => hv (heq ▸ (Finset.mem_insert_self _ _))
      have hedge : hasRosalesEdge g hK ip0 v := by
        refine ⟨hne, ?_⟩
        rw [signedDivisorFace_pair_iff _ g hK hne, hS.generates]
        refine ⟨m + ap * g ip0, H.add_mem hmH (H.nsmul_mem (hS.gen_mem ip0) _), ?_⟩
        have : (ap + 1) * g ip0 = ap * g ip0 + g ip0 := by ring
        push_cast; omega
      by_cases hv_in : ∃ B ∈ compPartition g hK, v ∈ B
      · obtain ⟨B, hB, hvB⟩ := hv_in
        exact no_edge_between_distinct_comps hp_c hB (fun heq => hv (by change v ∈ matchedPair p; rw [heq]; exact hvB))
          (Finset.mem_insert_self _ _) hvB hedge
      · push Not at hv_in
        apply not_mem_rosales_of_not_in_compPartition hv_in
        rw [hS.generates]
        refine ⟨m + (ap + 1) * g ip0, H.add_mem hmH (H.nsmul_mem (hS.gen_mem ip0) _), ?_⟩
        push_cast at hweq hmeq ⊢; linarith only [hweq, hmeq]
    have hw_pair : w ∈ pairSubmonoid6 g p := mem_pairSubmonoid_of_excludes_outside (k := 3) hS p hwH hw_no_out
    obtain ⟨wa, wb, hwab⟩ := (mem_pairSubmonoid_iff (k := 3) g p).mp hw_pair
    have hrep_new : (wa + ap + 1) * g ip0 + wb * g ip1 = hK := by
      change wa * g ip0 + wb * g ip1 = w at hwab
      have : (wa + ap + 1) * g ip0 = wa * g ip0 + (ap + 1) * g ip0 := by ring
      omega
    have hno_cross : ∀ u ∈ matchedPairK p, ∀ v : Fin 6, v ∉ matchedPairK p → ¬ hasRosalesEdge g hK u v := by
      intro u hu v hv hedge
      by_cases hv_in : ∃ B ∈ compPartition g hK, v ∈ B
      · obtain ⟨B, hB, hvB⟩ := hv_in
        exact no_edge_between_distinct_comps hp_c hB (fun heq => hv (by change v ∈ matchedPair p; rw [heq]; exact hvB)) hu hvB hedge
      · push Not at hv_in
        apply not_mem_rosales_of_not_in_compPartition hv_in
        obtain ⟨m, hm, hme⟩ := (signedDivisorFace_pair_iff _ g hK hedge.1).mp hedge.2
        refine ⟨m + g u, AddSubmonoid.add_mem _ hm (AddSubmonoid.subset_closure ⟨u, rfl⟩), ?_⟩
        push_cast; linarith
    have hout : ∃ v : Fin 6, v ∉ matchedPairK p ∧ IntMem H ((hK : ℤ) - g v) := by
      refine ⟨iq1, ?_, ?_⟩
      · intro hm
        simp only [matchedPairK, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm
        have := Fin.val_ne_of_ne hpq; change 2 * q.val + 1 = 2 * p.val ∨ 2 * q.val + 1 = 2 * p.val + 1 at hm; omega
      · rw [← hS.generates]
        exact mem_rosales_of_mem_compPartition hq_c (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hnw := nowrap_pair (k := 3) hS p hno_cross hout (wa + ap + 1) wb hrep_new
    have huniq := unwrapped_unique (k := 3) hS p ⟨hnw.1, hnw.2, hrep_new⟩ hrep
    omega
  by_contra hgt
  set t := ap + 1
  have hxp_ge : t ≤ x p := by omega
  let x' : Fin 3 → ℕ := fun j => if j = p then x p - t else x j
  have hdot_x' : (dot3 x' (gDn g) : ℤ) = (dot3 x (gDn g) : ℤ) - ((t * g ip0 : ℕ) : ℤ) := by
    have h1 : x p * g ip0 = (x p - t) * g ip0 + t * g ip0 := by
      have : x p = (x p - t) + t := by omega
      conv_lhs => rw [this, add_mul]
    have hgp : g ip0 = gDn g p := by rcases fin3_cases' p with rfl | rfl | rfl <;> rfl
    rw [hgp] at h1 ⊢
    rcases fin3_cases' p with rfl | rfl | rfl <;>
      (simp only [x', dot3, ↓reduceIte, Fin.reduceEq] at h1 ⊢;
       push_cast at h1 ⊢; linarith only [h1])
  have hx'_notI : x' ∉ I_DN H g δ := by
    intro hI
    apply hnot_sub
    change IntMem H ((dot3 x' (gDn g) : ℤ) - δ) at hI
    have heq : (dot3 x' (gDn g) : ℤ) - δ = (hK : ℤ) - ((t * g ip0 : ℕ) : ℤ) := by omega
    rwa [heq] at hI
  have hdual := (proposition_2_4_z3dual_proved hS).1.2
  obtain ⟨Q, hQ, hle⟩ := of_not_not ((hdual x').not.mp hx'_notI)
  have hQp_eq : Q p = x p - t := by
    by_contra hne
    have hQp_ge : x p - t + 1 ≤ Q p := by have := hle p; simp [x'] at this; omega
    let x'' : Fin 3 → ℕ := fun j => if j = p then x p - t + 1 else x j
    have hx''_D : x'' ∈ D_DN g F δ := ⟨Q, hQ, fun j => by
      by_cases hj : j = p
      · subst hj; simp [x'', hQp_ge]
      · have := hle j; simpa [x'', x', hj] using this⟩
    have hx''_I : x'' ∈ I_DN H g δ := by
      change IntMem H ((dot3 x'' (gDn g) : ℤ) - δ)
      have hdot_x'' : (dot3 x'' (gDn g) : ℤ) = (dot3 x' (gDn g) : ℤ) + g ip0 := by
        have hgp : g ip0 = gDn g p := by rcases fin3_cases' p with rfl | rfl | rfl <;> rfl
        rw [hgp]
        rcases fin3_cases' p with rfl | rfl | rfl <;>
          (simp only [x'', x', dot3, ↓reduceIte, Fin.reduceEq]; push_cast; ring)
      have heq : (dot3 x'' (gDn g) : ℤ) - δ = (bp * g ip1 : ℕ) := by
        have : t * g ip0 = ap * g ip0 + g ip0 := by ring
        push_cast; omega
      rw [heq, intMem_natCast_iff]
      exact H.nsmul_mem (hS.gen_mem ip1) bp
    exact (hdual x'').mp hx''_I hx''_D
  have hF_diff : F - ((hK : ℤ) - ((t * g ip0 : ℕ) : ℤ)) =
      dot3 (fun j => Q j - x' j) (gDn g) := by
    have hadd : dot3 (fun j => Q j - x' j) (gDn g) + dot3 x' (gDn g) = dot3 Q (gDn g) := by
      unfold dot3
      have e0 : (Q 0 - x' 0) * gDn g 0 + x' 0 * gDn g 0 = Q 0 * gDn g 0 := by
        rw [← add_mul, Nat.sub_add_cancel (hle 0)]
      have e1 : (Q 1 - x' 1) * gDn g 1 + x' 1 * gDn g 1 = Q 1 * gDn g 1 := by
        rw [← add_mul, Nat.sub_add_cancel (hle 1)]
      have e2 : (Q 2 - x' 2) * gDn g 2 + x' 2 * gDn g 2 = Q 2 * gDn g 2 := by
        rw [← add_mul, Nat.sub_add_cancel (hle 2)]
      dsimp only; linarith only [e0, e1, e2]
    change (dot3 Q (gDn g) : ℤ) = F + δ at hQ
    have haddZ : (dot3 (fun j => Q j - x' j) (gDn g) : ℤ) + (dot3 x' (gDn g) : ℤ) = (dot3 Q (gDn g) : ℤ) := by
      exact_mod_cast hadd
    omega
  by_cases hex : ∃ j : Fin 3, 1 ≤ Q j - x' j
  · obtain ⟨j, hj1⟩ := hex
    have hj_step : g ⟨2 * j.val + 1, by omega⟩ = g ⟨2 * j.val, by omega⟩ + δ := hS.step j
    have hF_hm : IntMem H (F - ((hK : ℤ) - (δ : ℤ) - ((t * g ip0 : ℕ) : ℤ))) := by
      let dvec : Fin 3 → ℕ := fun u => if u = j then Q j - x' j - 1 else Q u - x' u
      refine ⟨dot3 dvec (gDn g) + g ⟨2 * j.val + 1, by omega⟩,
        H.add_mem (dot3_gDn_mem hS dvec) (hS.gen_mem _), ?_⟩
      have hdot_d : dot3 (fun u => Q u - x' u) (gDn g) =
          dot3 dvec (gDn g) + g ⟨2 * j.val, by omega⟩ := by
        have hgj : g ⟨2 * j.val, by omega⟩ = gDn g j := by rcases fin3_cases' j with rfl | rfl | rfl <;> rfl
        have h1 : (Q j - x' j) * gDn g j = (Q j - x' j - 1) * gDn g j + gDn g j := by
          have : Q j - x' j = (Q j - x' j - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        rw [hgj]
        rcases fin3_cases' j with rfl | rfl | rfl <;>
          (simp only [dvec, dot3, ↓reduceIte, Fin.reduceEq]; linarith only [h1])
      push_cast; omega
    have hhm_mem : IntMem H ((hK : ℤ) - (δ : ℤ) - ((t * g ip0 : ℕ) : ℤ)) := by
      have heq : (hK : ℤ) - (δ : ℤ) - ((t * g ip0 : ℕ) : ℤ) = ((bp - 1) * g ip1 : ℕ) := by
        have h1 : bp * g ip1 = (bp - 1) * g ip1 + g ip1 := by
          have : bp = (bp - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have h2 : t * g ip0 = ap * g ip0 + g ip0 := by ring
        push_cast; omega
      rw [heq, intMem_natCast_iff]
      exact H.nsmul_mem (hS.gen_mem ip1) (bp - 1)
    exact (hS.symmetric _).mp hhm_mem hF_hm
  · push Not at hex
    have hdiff0 : dot3 (fun j => Q j - x' j) (gDn g) = 0 := by
      have e0 : Q 0 - x' 0 = 0 := by have := hex 0; omega
      have e1 : Q 1 - x' 1 = 0 := by have := hex 1; omega
      have e2 : Q 2 - x' 2 = 0 := by have := hex 2; omega
      simp [dot3, e0, e1, e2]
    have hF_eq : F = (hK : ℤ) - ((t * g ip0 : ℕ) : ℤ) := by
      rw [hdiff0] at hF_diff; simp only [Nat.cast_zero] at hF_diff; linarith only [hF_diff]
    have hno_pq : ¬ IntMem H ((hK : ℤ) - g ip0 - g iq1) := by
      intro hm
      have hne : ip0 ≠ iq1 := fun heq => by
        have h1 : (ip0 : ℕ) = (iq1 : ℕ) := congrArg Fin.val heq
        change 2 * p.val = 2 * q.val + 1 at h1; omega
      apply no_edge_between_distinct_comps hp_c hq_c hmp_ne
        (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      refine ⟨hne, ?_⟩
      rw [signedDivisorFace_pair_iff _ g hK hne, hS.generates]; exact hm
    have hW_H : IntMem H (F - (hK : ℤ) + g ip0 + g iq1) := by
      have hc := hS.symmetric.complement_of_gap hno_pq
      have heq : F - ((hK : ℤ) - g ip0 - g iq1) = F - (hK : ℤ) + g ip0 + g iq1 := by ring
      rwa [heq] at hc
    obtain ⟨w, hwH, hweq⟩ := hW_H
    have hgiq1 : g iq1 = w + ap * g ip0 := by
      have : t * g ip0 = ap * g ip0 + g ip0 := by ring
      omega
    have hat := hS.gen_atom iq1
    rcases hat.2.2 w hwH (ap * g ip0) (H.nsmul_mem (hS.gen_mem ip0) ap) hgiq1 with hw0 | hap0
    · have heq : g iq1 = ap * g ip0 := by omega
      have hap_eq1 : ap = 1 := by
        by_contra hne1
        have hap2 : 2 ≤ ap := by omega
        have hsplit := hat.2.2 (g ip0) (hS.gen_mem ip0) ((ap - 1) * g ip0)
          (H.nsmul_mem (hS.gen_mem ip0) _) (by
            have : ap * g ip0 = g ip0 + (ap - 1) * g ip0 := by
              have : ap = 1 + (ap - 1) := by omega
              conv_lhs => rw [this, add_mul, one_mul]
            omega)
        rcases hsplit with h0 | h0
        · have := hS.gen_pos ip0; omega
        · have : 0 < (ap - 1) * g ip0 := Nat.mul_pos (by omega) (hS.gen_pos ip0); omega
      rw [hap_eq1, one_mul] at heq
      have hval := congrArg Fin.val (hS.injective heq)
      change 2 * q.val + 1 = 2 * p.val at hval; omega
    · have : 0 < ap * g ip0 := Nat.mul_pos hap1 (hS.gen_pos ip0); omega

theorem lemma_2_5_axis_uncond_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h₁ K : ℕ} (hK : 2 ≤ K)
    (hwalk : IsContiguousWalk (B0145 g) δ h₁ K ∨ IsContiguousWalk (B123 g) δ h₁ K) :
    (∀ a₁ b₁ c₁ d₁ p v s : ℕ,
      IsUnwrappedRep6 g 0 h₁ a₁ b₁ → IsUnwrappedRep6 g 2 h₁ c₁ d₁ →
      ((p * g 1 + v * g 3 + s * g 5 : ℕ) : ℤ) = (h₁ : ℤ) - (δ : ℤ) →
      p ≤ b₁ ∧ s ≤ d₁ ∧
      (IsContiguousWalk (B123 g) δ h₁ K →
        ∀ c'₁ d'₁ : ℕ, IsUnwrappedRep6 g 1 h₁ c'₁ d'₁ → v ≤ d'₁)) ∧
    (∀ aK bK cK dK p' v' s' : ℕ,
      IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK →
      IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK →
      p' * g 0 + v' * g 2 + s' * g 4 = h₁ + K * δ →
      p' ≤ aK ∧ s' ≤ cK ∧
      (IsContiguousWalk (B123 g) δ h₁ K →
        ∀ c'K d'K : ℕ, IsUnwrappedRep6 g 1 (h₁ + (K - 1) * δ) c'K d'K → v' ≤ c'K)) := by
  have hh1_p0 : matchedPair 0 ∈ compPartition g h₁ := by
    rcases hwalk with hw | hw
    · have h := hw.2 0 (by omega); simp only [zero_mul, add_zero] at h; rw [h]; simp
    · have h := hw.2 0 (by omega); simp only [zero_mul, add_zero] at h; rw [h]; simp
  have hh1_p2 : matchedPair 2 ∈ compPartition g h₁ := by
    rcases hwalk with hw | hw
    · have h := hw.2 0 (by omega); simp only [zero_mul, add_zero] at h; rw [h]; simp
    · have h := hw.2 0 (by omega); simp only [zero_mul, add_zero] at h; rw [h]; simp
  have hhK_p0 : matchedPair 0 ∈ compPartition g (h₁ + (K - 1) * δ) := by
    rcases hwalk with hw | hw
    · have h := hw.2 (K - 1) (by omega); rw [h]; simp
    · have h := hw.2 (K - 1) (by omega); rw [h]; simp
  have hhK_p2 : matchedPair 2 ∈ compPartition g (h₁ + (K - 1) * δ) := by
    rcases hwalk with hw | hw
    · have h := hw.2 (K - 1) (by omega); rw [h]; simp
    · have h := hw.2 (K - 1) (by omega); rw [h]; simp
  constructor
  · intro a₁ b₁ c₁ d₁ p v s hrep0 hrep2 hx
    have hx' : (dot3 ![p, v, s] (gUp g) : ℤ) = (h₁ : ℤ) - (δ : ℤ) := by
      simpa [dot3, gUp] using hx
    refine ⟨axis_bound_up_pair hS (p := 0) (q := 2) (by decide) hh1_p0 hh1_p2 hrep0 hx',
            axis_bound_up_pair hS (p := 2) (q := 0) (by decide) hh1_p2 hh1_p0 hrep2 hx',
            fun hw123 c'₁ d'₁ hrep1 => ?_⟩
    have hh1_p1 : matchedPair 1 ∈ compPartition g h₁ := by
      have h := hw123.2 0 (by omega); simp only [zero_mul, add_zero] at h; rw [h]; simp
    exact axis_bound_up_pair hS (p := 1) (q := 0) (by decide) hh1_p1 hh1_p0 hrep1 hx'
  · intro aK bK cK dK p' v' s' hrep0 hrep2 hx
    have hx' : dot3 ![p', v', s'] (gDn g) = (h₁ + (K - 1) * δ) + δ := by
      have hK_eq : K * δ = (K - 1) * δ + δ := by
        have : K = (K - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      simpa [dot3, gDn, hK_eq, add_assoc] using hx
    refine ⟨axis_bound_dn_pair hS (p := 0) (q := 2) (by decide) hhK_p0 hhK_p2 hrep0 hx',
            axis_bound_dn_pair hS (p := 2) (q := 0) (by decide) hhK_p2 hhK_p0 hrep2 hx',
            fun hw123 c'K d'K hrep1 => ?_⟩
    have hhK_p1 : matchedPair 1 ∈ compPartition g (h₁ + (K - 1) * δ) := by
      have h := hw123.2 (K - 1) (by omega); rw [h]; simp
    exact axis_bound_dn_pair hS (p := 1) (q := 0) (by decide) hhK_p1 hhK_p0 hrep1 hx'

end BresinskyB.Proofs
