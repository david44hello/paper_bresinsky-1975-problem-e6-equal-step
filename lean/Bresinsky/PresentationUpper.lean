/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.FiveStatements
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.GroupTheory.Congruence.Hom

/-! # A fiber connectivity criterion for generating the degree kernel -/

@[expose] public section

namespace Bresinsky

/-- On a fixed degree fiber, join distinct factorizations that share a
positive coordinate or form a pair in `R` in either orientation. -/
def presentationFiberGraph {e : ℕ} (g : Fin e → ℕ)
    (R : Finset ((Fin e → ℕ) × (Fin e → ℕ))) (h : ℕ) :
    SimpleGraph {x : Fin e → ℕ // weightedDegree g x = h} where
  Adj u v := u ≠ v ∧ ((∃ i, 0 < u.val i ∧ 0 < v.val i) ∨
    (u.val, v.val) ∈ R ∨ (v.val, u.val) ∈ R)
  symm := ⟨by
    rintro u v ⟨hne, hs | huv | hvu⟩
    · obtain ⟨i, hu, hv⟩ := hs
      exact ⟨hne.symm, Or.inl ⟨i, hv, hu⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inr huv)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl hvu)⟩⟩
  loopless := ⟨fun _ hadj ↦ hadj.1 rfl⟩

theorem weightedDegree_add {e : ℕ} (g a b : Fin e → ℕ) :
    weightedDegree g (a + b) = weightedDegree g a + weightedDegree g b := by
  simp only [weightedDegree, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem weightedDegree_add_single {e : ℕ} (g a : Fin e → ℕ) (i : Fin e) :
    weightedDegree g (a + Pi.single i 1) = weightedDegree g a + g i := by
  rw [weightedDegree_add]
  simp [weightedDegree, Pi.single_apply, ite_mul]

private theorem split_off_single {e : ℕ} {x : Fin e → ℕ} {i : Fin e} (hi : 0 < x i) :
    ∃ a : Fin e → ℕ, a + Pi.single i 1 = x := by
  refine ⟨x - Pi.single i 1, ?_⟩
  funext j
  simp only [Pi.add_apply, Pi.sub_apply]
  apply Nat.sub_add_cancel
  by_cases hj : j = i
  · subst j
    simpa only [Pi.single_eq_same] using (show 1 ≤ x i from hi)
  · simp [Pi.single_apply, hj]

/-- Removing a common coordinate unit takes both endpoints into a single
strictly smaller fiber. Congruence there lifts back by adding the unit. -/
private theorem congruent_of_shared_coordinate {e h : ℕ} {g : Fin e → ℕ}
    (C : AddCon (Fin e → ℕ)) (hg : ∀ i, 0 < g i)
    (ih : ∀ n < h, ∀ u v : {x : Fin e → ℕ // weightedDegree g x = n}, C u.val v.val)
    {u v : {x : Fin e → ℕ // weightedDegree g x = h}} {i : Fin e}
    (hu : 0 < u.val i) (hv : 0 < v.val i) : C u.val v.val := by
  obtain ⟨a, ha⟩ := split_off_single (x := u.val) (i := i) hu
  obtain ⟨b, hb⟩ := split_off_single (x := v.val) (i := i) hv
  have h₁ : weightedDegree g a + g i = h := by
    rw [← weightedDegree_add_single g a i, ha, u.property]
  have h₂ : weightedDegree g b + g i = h := by
    rw [← weightedDegree_add_single g b i, hb, v.property]
  have hpos := hg i
  have hab : C a b := ih (weightedDegree g a) (by omega) ⟨a, rfl⟩ ⟨b, by omega⟩
  simpa only [ha, hb] using C.add hab (C.refl (Pi.single i 1))

/-- For positive weights, if degree-preserving pairs connect every fiber
together with the shared-coordinate edges, they generate the degree kernel. -/
theorem isPresentation_of_fiberGraph_preconnected {e : ℕ} {g : Fin e → ℕ}
    {R : Finset ((Fin e → ℕ) × (Fin e → ℕ))} (hg : ∀ i, 0 < g i)
    (hdeg : ∀ p ∈ R, weightedDegree g p.1 = weightedDegree g p.2)
    (hconn : ∀ h, (presentationFiberGraph g R h).Preconnected) :
    IsPresentation (weightedDegree g) R := by
  let C : AddCon (Fin e → ℕ) := addConGen (fun a b ↦ (a, b) ∈ R)
  let d : (Fin e → ℕ) →+ ℕ := {
    toFun := weightedDegree g
    map_zero' := by simp [weightedDegree]
    map_add' := weightedDegree_add g }
  have hker : C ≤ AddCon.ker d :=
    AddCon.addConGen_le.mpr fun a b hab ↦ hdeg (a, b) hab
  have of_pair {a b : Fin e → ℕ} (hab : (a, b) ∈ R) : C a b :=
    AddConGen.Rel.of (r := fun x y ↦ (x, y) ∈ R) a b hab
  have hgen : ∀ h, ∀ u v : {x : Fin e → ℕ // weightedDegree g x = h}, C u.val v.val := by
    intro h
    induction h using Nat.strong_induction_on with
    | h h ih =>
      have step {u v : {x : Fin e → ℕ // weightedDegree g x = h}}
          (huv : (presentationFiberGraph g R h).Adj u v) : C u.val v.val := by
        rcases huv.2 with ⟨i, hu, hv⟩ | hpair | hpair
        · exact congruent_of_shared_coordinate C hg ih (u := u) (v := v) (i := i) hu hv
        · exact of_pair hpair
        · exact C.symm (of_pair hpair)
      intro u v
      obtain ⟨walk⟩ := hconn h u v
      induction walk with
      | nil => exact C.refl _
      | cons edge _ ihwalk => exact C.trans (step edge) ihwalk
  intro x y
  exact ⟨fun hxy ↦ hker hxy, fun hxy ↦ hgen (weightedDegree g x) ⟨x, rfl⟩ ⟨y, hxy.symm⟩⟩

end Bresinsky
