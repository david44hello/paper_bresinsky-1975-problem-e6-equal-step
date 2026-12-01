/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.CubeWitness
public import Mathlib.GroupTheory.Congruence.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-! # Finite presentations of the degree kernel and Theorem 1.1(3) -/

@[expose] public section

namespace Bresinsky

/-- The least additive congruence containing the finite relation set `R` is
exactly equality of degrees. Both orientations of a pair and all its
translates are therefore available in a presentation. -/
def IsPresentation {e : ℕ} (d : (Fin e → ℕ) → ℕ)
    (R : Finset ((Fin e → ℕ) × (Fin e → ℕ))) : Prop :=
  ∀ x y, (addConGen (fun a b ↦ (a, b) ∈ R)) x y ↔ d x = d y

theorem IsPresentation.degree_eq {e : ℕ} {d : (Fin e → ℕ) → ℕ}
    {R : Finset ((Fin e → ℕ) × (Fin e → ℕ))} (hR : IsPresentation d R)
    {x y : Fin e → ℕ} (hxy : (x, y) ∈ R) : d x = d y :=
  (hR x y).mp (AddConGen.Rel.of (r := fun a b ↦ (a, b) ∈ R) x y hxy)

private theorem degree_add (m : ℕ) (a b : Fin 8 → ℕ) :
    degree m (a + b) = degree m a + degree m b := by
  simp only [degree, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Refine the degree kernel at the single degree `h` by requiring the
two factorizations in that fiber to belong to the same component. -/
private def componentSetoid (m h : ℕ) : Setoid (Fin 8 → ℕ) where
  r a b := degree m a = degree m b ∧
    ∀ (ha : degree m a = h) (hb : degree m b = h),
      (factGraph m h).Reachable ⟨a, ha⟩ ⟨b, hb⟩
  iseqv := {
    refl := fun _ ↦ ⟨rfl, fun _ _ ↦ SimpleGraph.Reachable.rfl⟩
    symm := fun hab ↦ ⟨hab.1.symm, fun hb ha ↦ (hab.2 ha hb).symm⟩
    trans := fun hab hbc ↦ ⟨hab.1.trans hbc.1, fun ha hc ↦
      let hb := hab.1.symm.trans ha
      (hab.2 ha hb).trans (hbc.2 hb hc)⟩ }

/-- Testing a setoid at every common shift gives an additive congruence.
To replace both summands, first replace the first with the second fixed,
then replace the second with the new first fixed. -/
private def translateCon {A : Type*} [AddCommSemigroup A] (s : Setoid A) : AddCon A where
  r x y := ∀ w, s.r (w + x) (w + y)
  iseqv := {
    refl := fun _ _ ↦ s.refl' _
    symm := fun h w ↦ s.symm' (h w)
    trans := fun h₁ h₂ w ↦ s.trans' (h₁ w) (h₂ w) }
  add' := by
    intro a b c d hab hcd w
    have hab' : s.r (w + (a + c)) (w + (b + c)) := by
      simpa only [add_assoc, add_left_comm, add_comm] using hab (w + c)
    have hcd' : s.r (w + (b + c)) (w + (b + d)) := by
      simpa only [add_assoc] using hcd (w + b)
    exact s.trans' hab' hcd'

private theorem reachable_of_nonzero_shift {m h : ℕ} (w x y : Fin 8 → ℕ) (hw : w ≠ 0)
    (hx : degree m (w + x) = h) (hy : degree m (w + y) = h) :
    (factGraph m h).Reachable ⟨w + x, hx⟩ ⟨w + y, hy⟩ := by
  classical
  let u : {c : Fin 8 → ℕ // degree m c = h} := ⟨w + x, hx⟩
  let v : {c : Fin 8 → ℕ // degree m c = h} := ⟨w + y, hy⟩
  change (factGraph m h).Reachable u v
  by_cases huv : u = v
  · exact huv ▸ SimpleGraph.Reachable.rfl
  · obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
      by_contra hn
      apply hw
      funext i
      change w i = 0
      have : ¬ 0 < w i := fun hi ↦ hn ⟨i, hi⟩
      omega
    apply SimpleGraph.Adj.reachable
    refine ⟨huv, i, ?_, ?_⟩
    · change 0 < w i + x i
      omega
    · change 0 < w i + y i
      omega

/-- Every finite presentation contains a pair of degree `h` whenever the
factorization graph of that degree is disconnected. -/
theorem exists_relation_of_disconnected {m h : ℕ}
    {R : Finset ((Fin 8 → ℕ) × (Fin 8 → ℕ))} (hR : IsPresentation (degree m) R)
    (hd : ¬ (factGraph m h).Preconnected) : ∃ p ∈ R, degree m p.1 = h := by
  classical
  by_contra hmiss
  apply hd
  have hle : addConGen (fun a b ↦ (a, b) ∈ R) ≤ translateCon (componentSetoid m h) := by
    apply AddCon.addConGen_le.mpr
    intro x y hxy w
    have heq : degree m x = degree m y := hR.degree_eq hxy
    refine ⟨by simp only [degree_add, heq], ?_⟩
    intro hx hy
    have hw : w ≠ 0 := by
      intro hw
      exact hmiss ⟨(x, y), hxy, by simpa only [hw, zero_add] using hx⟩
    exact reachable_of_nonzero_shift w x y hw hx hy
  intro u v
  have hgen := (hR u.val v.val).mpr (u.property.trans v.property.symm)
  have hshift : translateCon (componentSetoid m h) u.val v.val := hle hgen
  have hzero : (componentSetoid m h).r u.val v.val := by
    simpa only [zero_add] using hshift (0 : Fin 8 → ℕ)
  exact hzero.2 u.property v.property

/-- Theorem 1.1(3). Every finite generating presentation of the kernel of
the Bresinsky degree map has at least `m - 1` relations. -/
theorem presentation_card_lower_bound {m : ℕ} {R : Finset ((Fin 8 → ℕ) × (Fin 8 → ℕ))}
    (hR : IsPresentation (degree m) R) : m - 1 ≤ R.card := by
  let weights := R.image (fun p ↦ degree m p.1)
  have hsub : (Finset.Ico 1 m).image (witness m) ⊆ weights := by
    intro h hh
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hk
    obtain ⟨p, hp, hdeg⟩ := exists_relation_of_disconnected hR
      (witness_disconnected hlo hhi).2
    exact Finset.mem_image.mpr ⟨p, hp, hdeg⟩
  calc
    m - 1 = (Finset.Ico 1 m).card := (Nat.card_Ico 1 m).symm
    _ = ((Finset.Ico 1 m).image (witness m)).card :=
      (Finset.card_image_of_injective _ (witness_strictMono m).injective).symm
    _ ≤ weights.card := Finset.card_le_card hsub
    _ ≤ R.card := Finset.card_image_le

end Bresinsky
