/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.Cube
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Independent coordinate counts in factorizations of the Boolean cube. -/

@[expose] public section

namespace Bresinsky

def boxValue (m L r p q : ℕ) := L * base m + r * layer m + p * m + q * (m+1)

private theorem one_step {m r p q : ℕ} (hr : r ≤ 1) (hp : p ≤ 1) (hq : q ≤ 1) :
    boxValue m 1 r p q ∈ H8 m := by
  apply AddSubmonoid.subset_closure
  refine ⟨⟨p + 2*q + 4*r, by omega⟩, ?_⟩
  interval_cases r <;> interval_cases p <;> interval_cases q <;>
    dsimp [boxValue, gen] <;> ring

/-- Each coordinate count can be chosen independently from zero to the length.
Peel off a vertex using every coordinate with positive remaining count. -/
theorem box_mem (m L r p q : ℕ) (hr : r ≤ L) (hp : p ≤ L) (hq : q ≤ L) :
    boxValue m L r p q ∈ H8 m := by
  induction L generalizing r p q with
  | zero =>
    obtain rfl : r = 0 := by omega
    obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    simp [boxValue]
  | succ L ih =>
    have smaller := ih (r-1) (p-1) (q-1) (by omega) (by omega) (by omega)
    have step := one_step (m := m) (r := min r 1) (p := min p 1) (q := min q 1)
      (min_le_right ..) (min_le_right ..) (min_le_right ..)
    convert (H8 m).add_mem smaller step using 1
    unfold boxValue
    have hr' : r = (r-1) + min r 1 := by omega
    have hp' : p = (p-1) + min p 1 := by omega
    have hq' : q = (q-1) + min q 1 := by omega
    conv_lhs => rw [hr', hp', hq']
    ring

def degree (m : ℕ) (c : Fin 8 → ℕ) := ∑ i, c i * gen m i

def length8 (c : Fin 8 → ℕ) := c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7
def upperCount (c : Fin 8 → ℕ) := c 4 + c 5 + c 6 + c 7
def firstCount (c : Fin 8 → ℕ) := c 1 + c 3 + c 5 + c 7
def secondCount (c : Fin 8 → ℕ) := c 2 + c 3 + c 6 + c 7

theorem degree_box (m : ℕ) (c : Fin 8 → ℕ) :
    degree m c = boxValue m (length8 c) (upperCount c) (firstCount c) (secondCount c) := by
  simp [degree, Fin.sum_univ_succ, boxValue, gen, length8, upperCount, firstCount, secondCount]
  ring

theorem mem_iff_degree {m x : ℕ} :
    x ∈ H8 m ↔ ∃ c : Fin 8 → ℕ, degree m c = x := by
  simpa [H8, degree, nsmul_eq_mul, eq_comm (a := x)] using
    (AddSubmonoid.mem_closure_range_iff_of_fintype (f := gen m) (x := x))

theorem mem_iff_box {m x : ℕ} :
    x ∈ H8 m ↔ ∃ L r p q, r ≤ L ∧ p ≤ L ∧ q ≤ L ∧ x = boxValue m L r p q := by
  constructor
  · intro hx
    obtain ⟨c, rfl⟩ := mem_iff_degree.mp hx
    exact ⟨_, _, _, _, by unfold upperCount length8; omega,
      by unfold firstCount length8; omega, by unfold secondCount length8; omega, degree_box m c⟩
  · rintro ⟨L, r, p, q, hr, hp, hq, rfl⟩
    exact box_mem m L r p q hr hp hq

end Bresinsky
