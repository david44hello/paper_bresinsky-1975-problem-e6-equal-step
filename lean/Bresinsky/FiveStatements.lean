/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.Presentation
public import Bresinsky.Type

/-! # Presentation bounds in embedding dimension five -/

@[expose] public section

namespace Bresinsky

def weightedDegree {e : ℕ} (g x : Fin e → ℕ) : ℕ := ∑ i, x i * g i

/-- A presentation of at most the stated size on the chosen generators. -/
def PresentationAtMost {e : ℕ} (g : Fin e → ℕ) (bound : ℕ) : Prop :=
  ∃ R, IsPresentation (weightedDegree g) R ∧ R.card ≤ bound

theorem PresentationAtMost.mono {e b B : ℕ} {g : Fin e → ℕ}
    (h : PresentationAtMost g b) (hb : b ≤ B) : PresentationAtMost g B := by
  obtain ⟨R, hR, hcard⟩ := h
  exact ⟨R, hR, hcard.trans hb⟩

/-- A five-term minimal generating system in the order used by the paper. -/
structure FiveSystem (S : AddSubmonoid ℕ) (g : Fin 5 → ℕ) : Prop where
  finite_complement : {n : ℕ | n ∉ S}.Finite
  strict : StrictMono g
  generates : AddSubmonoid.closure (Set.range g) = S
  minimal : atoms S = Set.range g

theorem FiveSystem.edim {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ}
    (h : FiveSystem S g) : (atoms S).ncard = 5 := by
  rw [h.minimal, Set.ncard_range_of_injective h.strict.injective]
  simp

/-- The corollary's deduction from the quadratic estimate for the same
semigroup and the cited type bound. Moscariello, Communications in Algebra
51 (2023), Theorem 16 and Remark 17, obtains 473 using a GAP enumeration of
216 configurations. The external type bound is an explicit local hypothesis. -/
theorem almostSymmetric_bound_of_quadratic
    {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ} {F : ℤ}
    (hg : FiveSystem S g) (hF : IsGreatest {z : ℤ | ¬ IntMem S z} F)
    (ha : AlmostSymmetricAt S F)
    (hQuadratic : PresentationAtMost g (5 + 75 * semigroupType S ^ 2))
    (hMoscariello : {n : ℕ | n ∉ S}.Finite → (atoms S).ncard = 5 →
      IsGreatest {z : ℤ | ¬ IntMem S z} F → AlmostSymmetricAt S F →
      {f : ℤ | IsPseudoFrobenius S f}.ncard ≤ 473) :
    PresentationAtMost g 16779680 := by
  have ht : semigroupType S ≤ 473 := hMoscariello hg.finite_complement hg.edim hF ha
  have hs : semigroupType S ^ 2 ≤ 473 ^ 2 := Nat.pow_le_pow_left ht 2
  exact hQuadratic.mono ((Nat.add_le_add_left (Nat.mul_le_mul_left 75 hs) 5).trans
    (show 5 + 75 * 473 ^ 2 ≤ 16779680 by decide))

/-- The uniform conclusion applies to every member of the original family
with one and the same bound. The quadratic estimate is supplied per member. -/
theorem family_bound_of_quadratic {ι : Type*} (S : ι → AddSubmonoid ℕ)
    (g : ι → Fin 5 → ℕ) (T : ℕ) (ht : ∀ i, semigroupType (S i) ≤ T)
    (hq : ∀ i, PresentationAtMost (g i) (5 + 75 * semigroupType (S i) ^ 2)) :
    ∀ i, PresentationAtMost (g i) (5 + 75 * T ^ 2) := by
  intro i
  exact (hq i).mono (Nat.add_le_add_left
    (Nat.mul_le_mul_left 75 (Nat.pow_le_pow_left (ht i) 2)) 5)

end Bresinsky
