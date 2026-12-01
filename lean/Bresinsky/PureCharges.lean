/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.MixedSupports
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # The five exceptional singleton components in the presentation bound -/

@[expose] public section

namespace Bresinsky

/-- At degree h there is a pure i factorization and an alternative using
another generator, but no factorization joins i to any other generator. -/
def PureCharge {e : ℕ} (g : Fin e → ℕ) (h : ℕ) (i : Fin e) : Prop :=
  (∃ k : ℕ, 0 < k ∧ h = k * g i) ∧
  (∃ x : FactorFiber g h, ∃ j, j ≠ i ∧ 0 < x.val j) ∧
  ∀ x : FactorFiber g h, 0 < x.val i → ∀ j, j ≠ i → x.val j = 0

private theorem weightedDegree_single {e : ℕ} (g : Fin e → ℕ) (i : Fin e) (k : ℕ) :
    weightedDegree g (Pi.single i k) = k * g i := by
  classical
  simp [weightedDegree, Pi.single_apply, ite_mul]

private theorem not_pureCharge_larger {e h h' : ℕ} {g : Fin e → ℕ} {i : Fin e}
    (hh : h < h') (ha : PureCharge g h i) (hb : PureCharge g h' i) : False := by
  classical
  obtain ⟨⟨k, _, hk⟩, ⟨y, j, hji, hyj⟩, _⟩ := ha
  obtain ⟨⟨l, _, hl⟩, _, hsingle⟩ := hb
  have hkl : k < l := by
    by_contra! hle
    have := Nat.mul_le_mul_right (g i) hle
    omega
  let z := y.val + Pi.single i (l - k)
  have hdeg : weightedDegree g z = h' := by
    change weightedDegree g (y.val + Pi.single i (l-k)) = h'
    rw [weightedDegree_add, y.property, weightedDegree_single, hk, hl, ← Nat.add_mul]
    congr 1
    omega
  have hzi : 0 < z i := by
    simp only [z, Pi.add_apply, Pi.single_eq_same]
    omega
  have hzj : 0 < z j := by
    simpa [z, Pi.single_apply, hji, Ne.symm hji] using hyj
  exact (Nat.ne_of_gt hzj) (hsingle ⟨z, hdeg⟩ hzi j hji)

/-- Each generator contributes at most one exceptional degree, even when
several generators have their exceptional components at the same degree. -/
theorem pureCharge_unique {e h h' : ℕ} {g : Fin e → ℕ} {i : Fin e}
    (ha : PureCharge g h i) (hb : PureCharge g h' i) : h = h' := by
  rcases lt_trichotomy h h' with hlt | heq | hgt
  · exact (not_pureCharge_larger hlt ha hb).elim
  · exact heq
  · exact (not_pureCharge_larger hgt hb ha).elim

/-- Count all the exceptional pairs in any finite collection. The
projection to generator indices is injective on these pairs. -/
theorem pureCharge_card_le {e : ℕ} (g : Fin e → ℕ) (s : Finset (ℕ × Fin e))
    (hs : ∀ p ∈ s, PureCharge g p.1 p.2) : s.card ≤ e := by
  classical
  have hinj : Set.InjOn Prod.snd (s : Set (ℕ × Fin e)) := by
    rintro ⟨h, i⟩ ha ⟨h', i'⟩ hb he
    change i = i' at he
    subst i'
    exact Prod.ext (pureCharge_unique (hs _ ha) (hs _ hb)) rfl
  rw [← Finset.card_image_of_injOn hinj]
  simpa using (Finset.card_le_card (Finset.subset_univ (s.image Prod.snd)))

end Bresinsky
