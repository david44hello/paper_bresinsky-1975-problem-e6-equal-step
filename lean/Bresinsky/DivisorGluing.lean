/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.Gluing
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Embedding
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Squarefree divisor faces under odd gluing and signed symmetry -/

@[expose] public section

namespace Bresinsky

/-- Integer membership handles degrees below the weight of a proposed face. -/
def SignedDivisorFace {e : ℕ} (S : AddSubmonoid ℕ) (g : Fin e → ℕ)
    (h : ℤ) (I : Finset (Fin e)) : Prop :=
  IntMem S (h - ∑ i ∈ I, (g i : ℤ))

namespace DivisorGluing

variable {e : ℕ} {S : AddSubmonoid ℕ} {d : ℕ}

def generators (g : Fin e → ℕ) (d : ℕ) : Fin (e + 1) → ℕ :=
  Fin.cons d (fun i => 2 * g i)

def oldFace (I : Finset (Fin e)) : Finset (Fin (e + 1)) := I.map (Fin.succEmb e)

private theorem zero_not_oldFace (I : Finset (Fin e)) : 0 ∉ oldFace I := by
  rintro h
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
  exact Fin.succ_ne_zero i hi

private theorem old_weight (g : Fin e → ℕ) (d : ℕ) (I : Finset (Fin e)) :
    (∑ i ∈ oldFace I, (generators g d i : ℤ)) = 2 * ∑ i ∈ I, (g i : ℤ) := by
  simp [oldFace, generators, Finset.mul_sum, Fin.succEmb]

private theorem new_weight (g : Fin e → ℕ) (d : ℕ) (I : Finset (Fin e)) :
    (∑ i ∈ insert 0 (oldFace I), (generators g d i : ℤ)) =
      d + 2 * ∑ i ∈ I, (g i : ℤ) := by
  rw [Finset.sum_insert (zero_not_oldFace I), old_weight]
  rfl

/-- At an even degree, the old faces give Δ(h), and the link of the new
vertex gives Δ(h−d). At an odd degree both give Δ(h). -/
theorem face_parity (g : Fin e → ℕ) (hd : d ∈ S) (ho : Odd d)
    (h : ℤ) (I : Finset (Fin e)) :
    (SignedDivisorFace (oddGluing S d) (generators g d) (2*h) (oldFace I) ↔
      SignedDivisorFace S g h I) ∧
    (SignedDivisorFace (oddGluing S d) (generators g d) (2*h) (insert 0 (oldFace I)) ↔
      SignedDivisorFace S g (h-d) I) ∧
    (SignedDivisorFace (oddGluing S d) (generators g d) (d+2*h) (oldFace I) ↔
      SignedDivisorFace S g h I) ∧
    (SignedDivisorFace (oddGluing S d) (generators g d) (d+2*h) (insert 0 (oldFace I)) ↔
      SignedDivisorFace S g h I) := by
  simp only [SignedDivisorFace, old_weight, new_weight]
  let w := ∑ i ∈ I, (g i : ℤ)
  change
    (IntMem _ (2*h-2*w) ↔ IntMem _ (h-w)) ∧
    (IntMem _ (2*h-(d+2*w)) ↔ IntMem _ (h-d-w)) ∧
    (IntMem _ (d+2*h-2*w) ↔ IntMem _ (h-w)) ∧
    (IntMem _ (d+2*h-(d+2*w)) ↔ IntMem _ (h-w))
  rw [show 2*h-2*w = 2*(h-w) by omega,
      show 2*h-((d : ℤ)+2*w) = d+2*(h-d-w) by omega,
      show (d : ℤ)+2*h-2*w = d+2*(h-w) by omega,
      show (d : ℤ)+2*h-(d+2*w) = 2*(h-w) by omega]
  exact ⟨oddGluing_int_double_mem_iff hd ho _, oddGluing_int_shift_double_mem_iff hd ho _,
    oddGluing_int_shift_double_mem_iff hd ho _, oddGluing_int_double_mem_iff hd ho _⟩

/-- A summand of d cones the inclusion Δ(h−d) → Δ(h). -/
theorem cone_face (g : Fin e → ℕ) (hd : d ∈ S) (j : Fin e)
    (hj : IntMem S ((d : ℤ) - g j)) (h : ℤ) (I : Finset (Fin e))
    (hI : SignedDivisorFace S g (h-d) I) : SignedDivisorFace S g h (insert j I) := by
  unfold SignedDivisorFace at *
  by_cases hji : j ∈ I
  · rw [Finset.insert_eq_of_mem hji]
    have hh := intMem_add hI (show IntMem S (d : ℤ) from ⟨d, hd, rfl⟩)
    convert hh using 1 <;> omega
  · rw [Finset.sum_insert hji]
    have hh := intMem_add hI hj
    convert hh using 1 <;> omega

/-- The divisor complex at the reflected degree is the combinatorial
Alexander dual on all e generator vertices. -/
theorem complement_face_iff (g : Fin e → ℕ) {F : ℤ} (hs : SymmetricAt S F)
    (h : ℤ) (I : Finset (Fin e)) :
    SignedDivisorFace S g h I ↔
      ¬ SignedDivisorFace S g (F + (∑ i, (g i : ℤ)) - h) Iᶜ := by
  unfold SignedDivisorFace
  have reflected : F + (∑ i, (g i : ℤ)) - h - (∑ i ∈ Iᶜ, (g i : ℤ)) =
      F - (h - ∑ i ∈ I, (g i : ℤ)) := by
    rw [← I.sum_add_sum_compl (fun i => (g i : ℤ))]
    omega
  rw [reflected]
  exact hs _

end DivisorGluing
end Bresinsky
