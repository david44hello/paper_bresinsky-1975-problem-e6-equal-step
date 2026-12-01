/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.FiveStatements
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.Order.WellQuasiOrder

/-! # Finite presentations and the minimal presentation size

Dickson's lemma applies to pairs of vectors of natural numbers, ordered
coordinatewise. The minimal unequal pairs of equal weight form a finite
set. Subtracting such a pair from a relation leaves a smaller relation.
-/

@[expose] public section
namespace Bresinsky

private abbrev RelationPair (e : ℕ) := (Fin e → ℕ) × (Fin e → ℕ)

private def degreeHom {e : ℕ} (g : Fin e → ℕ) : (Fin e → ℕ) →+ ℕ where
  toFun := weightedDegree g
  map_zero' := by simp [weightedDegree]
  map_add' := by intro a b; simp [weightedDegree, add_mul, Finset.sum_add_distrib]

theorem exists_finite_presentation {e : ℕ} (g : Fin e → ℕ) :
    ∃ R, IsPresentation (weightedDegree g) R := by
  classical
  let d := degreeHom g
  let rel (p : RelationPair e) := d p.1 = d p.2 ∧ p.1 ≠ p.2
  have hf : {p | Minimal rel p}.Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain rel)
  let R := hf.toFinset
  let C : AddCon (Fin e → ℕ) := addConGen (fun a b ↦ (a,b) ∈ R)
  have hsound : C ≤ AddCon.ker d :=
    AddCon.addConGen_le.mpr fun _ _ h ↦ (hf.mem_toFinset.mp h).1.1
  have hcomplete (p : RelationPair e) : d p.1 = d p.2 → C p.1 p.2 := by
    induction p using (wellFounded_lt : WellFounded ((· < ·) : RelationPair e → RelationPair e → Prop)).induction with
    | h p ih =>
      intro hdeg
      by_cases he : p.1 = p.2
      · rw [he]; exact C.refl _
      obtain ⟨b, hb, hmin⟩ := exists_minimal_le_of_wellFoundedLT rel p ⟨hdeg,he⟩
      let rest : RelationPair e := (p.1-b.1, p.2-b.2)
      have h₁ : rest.1+b.1 = p.1 := funext fun i ↦ Nat.sub_add_cancel (hb.1 i)
      have h₂ : rest.2+b.2 = p.2 := funext fun i ↦ Nat.sub_add_cancel (hb.2 i)
      have hlt : rest < p := by
        refine lt_of_le_of_ne ⟨fun i ↦ Nat.sub_le _ _, fun i ↦ Nat.sub_le _ _⟩ ?_
        intro heq
        rw [heq] at h₁ h₂
        apply hmin.1.2
        funext i
        have hL := congrFun h₁ i
        have hR := congrFun h₂ i
        simp only [Pi.add_apply] at hL hR
        omega
      have hsub : d rest.1 = d rest.2 := by
        have heq : d (rest.1+b.1) = d (rest.2+b.2) := by rw [h₁,h₂,hdeg]
        simpa only [map_add, hmin.1.1, add_left_inj] using heq
      have hpair : C b.1 b.2 := AddConGen.Rel.of _ _ (hf.mem_toFinset.mpr hmin)
      simpa only [h₁,h₂] using C.add (ih rest hlt hsub) hpair
  exact ⟨R, fun x y ↦ ⟨fun h ↦ hsound h, hcomplete (x,y)⟩⟩

theorem exists_presentation_size {e : ℕ} (g : Fin e → ℕ) :
    ∃ n : ℕ, ∃ R, IsPresentation (weightedDegree g) R ∧ R.card = n := by
  obtain ⟨R,hR⟩ := exists_finite_presentation g
  exact ⟨R.card,R,hR,rfl⟩

/-- The minimum number of degree-preserving pairs generating the full
factorization congruence of the given ordered generators. -/
noncomputable def presentationNumber {e : ℕ} (g : Fin e → ℕ) : ℕ := by
  classical exact Nat.find (exists_presentation_size g)

theorem presentationNumber_attained {e : ℕ} (g : Fin e → ℕ) :
    ∃ R, IsPresentation (weightedDegree g) R ∧ R.card = presentationNumber g := by
  classical exact Nat.find_spec (exists_presentation_size g)

theorem presentationNumber_le {e : ℕ} {g : Fin e → ℕ} {R}
    (hR : IsPresentation (weightedDegree g) R) : presentationNumber g ≤ R.card := by
  classical exact Nat.find_min' (exists_presentation_size g) ⟨R,hR,rfl⟩

theorem H8_presentationNumber_lower (m : ℕ) : m-1 ≤ presentationNumber (gen m) := by
  obtain ⟨R,hR,he⟩ := presentationNumber_attained (gen m)
  rw [← he]; exact presentation_card_lower_bound hR

theorem presentationAtMost_iff {e b : ℕ} {g : Fin e → ℕ} :
    PresentationAtMost g b ↔ presentationNumber g ≤ b := by
  constructor
  · rintro ⟨R,hR,hb⟩
    exact (presentationNumber_le hR).trans hb
  · intro hb
    obtain ⟨R,hR,he⟩ := presentationNumber_attained g
    exact ⟨R,hR,he.trans_le hb⟩

end Bresinsky
