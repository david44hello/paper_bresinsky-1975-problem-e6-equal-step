/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The eight-generator family in Theorem 1.1 -/

@[expose] public section

namespace Bresinsky

def base (m : ℕ) : ℕ := m * (m + 1) * (2 * m + 3)
def layer (m : ℕ) : ℕ := 2 * (m + 1)^2

/-- Vertices in the binary order of Section 3. -/
def gen (m : ℕ) : Fin 8 → ℕ :=
  ![base m, base m + m, base m + m + 1, base m + 2*m + 1,
    base m + layer m, base m + layer m + m, base m + layer m + m + 1,
    base m + layer m + 2*m + 1]

def H8 (m : ℕ) : AddSubmonoid ℕ := AddSubmonoid.closure (Set.range (gen m))

/-- The nonzero elements which do not split as a sum of two positive members. -/
def atoms (H : AddSubmonoid ℕ) : Set ℕ :=
  {x | x ∈ H ∧ x ≠ 0 ∧ ∀ y ∈ H, ∀ z ∈ H, x = y + z → y = 0 ∨ z = 0}

theorem gen_mem (m : ℕ) (i : Fin 8) : gen m i ∈ H8 m :=
  AddSubmonoid.subset_closure ⟨i, rfl⟩

theorem gen_strictMono {m : ℕ} (hm : 2 ≤ m) : StrictMono (gen m) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  fin_cases i <;> dsimp [gen, layer] <;> ring_nf <;> omega

theorem gen_window {m : ℕ} (hm : 2 ≤ m) (i : Fin 8) :
    0 < base m ∧ base m ≤ gen m i ∧ gen m i < 2 * base m := by
  have mono := (gen_strictMono hm).monotone
  refine ⟨?_, mono (show (0 : Fin 8) ≤ i from Fin.zero_le _),
    (mono (show i ≤ (7 : Fin 8) from Fin.le_last _)).trans_lt ?_⟩ <;>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  · dsimp [base]; positivity
  · change base _ + layer _ + 2 * (2 + t) + 1 < 2 * base (2 + t)
    dsimp [base, layer]; ring_nf; omega

theorem cube_setGcd (m : ℕ) : Nat.setGcd (Set.range (gen m)) = 1 := by
  have h₁ := Nat.setGcd_dvd_of_mem (Set.mem_range_self (f := gen m) 1)
  have h₂ := Nat.setGcd_dvd_of_mem (Set.mem_range_self (f := gen m) 2)
  exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right h₁).mpr h₂)

theorem cube_cofinite (m : ℕ) : {x : ℕ | x ∉ H8 m}.Finite := by
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge (Set.range (gen m))
  refine (Finset.range N).finite_toSet.subset fun x hx ↦ Finset.mem_range.mpr ?_
  exact lt_of_not_ge fun h ↦ hx (hN x h (by simp [cube_setGcd]))

private theorem base_le_of_mem {m x : ℕ} (hm : 2 ≤ m) (hx : x ∈ H8 m) :
    x = 0 ∨ base m ≤ x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Or.inr (gen_window hm i).2.1
  | zero => exact Or.inl rfl
  | add x y _ _ hx hy => omega

theorem cube_atoms {m : ℕ} (hm : 2 ≤ m) : atoms (H8 m) = Set.range (gen m) := by
  ext x
  constructor
  · rintro ⟨hx, hn, ha⟩
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx => exact hx
    | zero => exact (hn rfl).elim
    | add x y hx hy ihx ihy =>
      rcases ha x hx y hy rfl with rfl | rfl
      · simp only [zero_add] at hn ha ⊢
        exact ihy hn ha
      · simp only [add_zero] at hn ha ⊢
        exact ihx hn ha
  · rintro ⟨i, rfl⟩
    obtain ⟨hp, hlo, hhi⟩ := gen_window hm i
    refine ⟨gen_mem m i, by omega, ?_⟩
    intro y hy z hz h
    have := base_le_of_mem hm hy
    have := base_le_of_mem hm hz
    omega

/-- Focused Theorem 1.1(1). The finite complement and embedding dimension
refer to the closure of the eight displayed generators. -/
theorem H8_numerical_edim_eight {m : ℕ} (hm : 2 ≤ m) :
    {x : ℕ | x ∉ H8 m}.Finite ∧ (atoms (H8 m)).ncard = 8 := by
  refine ⟨cube_cofinite m, ?_⟩
  rw [cube_atoms hm, Set.ncard_range_of_injective (gen_strictMono hm).injective]
  simp

end Bresinsky
