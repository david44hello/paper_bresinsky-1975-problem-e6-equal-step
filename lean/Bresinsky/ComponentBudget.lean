/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.BettiSupport
public import Bresinsky.FinitePresentation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Choose

/-! # Counting presentation relations by connected components of degree fibers -/

@[expose] public section

namespace Bresinsky

/-- Every coordinate of a factorization of degree `h` with positive weights
is at most `h`, so the fiber embeds in the finite box with that bound. -/
theorem finite_weightedDegree_fiber {e : ℕ} {g : Fin e → ℕ} (hg : ∀ i, 0 < g i) (h : ℕ) :
    Finite {x : Fin e → ℕ // weightedDegree g x = h} := by
  have bound (x : {a : Fin e → ℕ // weightedDegree g a = h}) (i : Fin e) : x.val i ≤ h := by
    calc
      x.val i ≤ x.val i * g i := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (x.val i) (show 1 ≤ g i from hg i)
      _ ≤ weightedDegree g x.val :=
        Finset.single_le_sum (f := fun j ↦ x.val j * g j) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      _ = h := x.property
  let encode (x : {a : Fin e → ℕ // weightedDegree g a = h}) (i : Fin e) : Fin (h + 1) :=
    ⟨x.val i, Nat.lt_succ_of_le (bound x i)⟩
  apply Finite.of_injective encode
  intro x y hxy
  apply Subtype.ext
  funext i
  exact congrArg Fin.val (congrFun hxy i)

theorem presentationFiberGraph_mono {e : ℕ} (g : Fin e → ℕ) (h : ℕ)
    {R S : Finset ((Fin e → ℕ) × (Fin e → ℕ))} (hrs : R ⊆ S) :
    presentationFiberGraph g R h ≤ presentationFiberGraph g S h := by
  rintro u v ⟨hne, hshare | hf | hr⟩
  · exact ⟨hne, Or.inl hshare⟩
  · exact ⟨hne, Or.inr (Or.inl (hrs hf))⟩
  · exact ⟨hne, Or.inr (Or.inr (hrs hr))⟩

/-- A single fiber is connected by adding at most one pair per component
other than the root component. Both endpoints of every pair have degree `h`. -/
theorem exists_component_relations {e : ℕ} {g : Fin e → ℕ} (hg : ∀ i, 0 < g i) (h : ℕ) :
    ∃ Q : Finset ((Fin e → ℕ) × (Fin e → ℕ)),
      (∀ p ∈ Q, weightedDegree g p.1 = h ∧ weightedDegree g p.2 = h) ∧
      (presentationFiberGraph g Q h).Preconnected ∧
      Q.card ≤ Nat.card (presentationFiberGraph g ∅ h).ConnectedComponent - 1 := by
  classical
  let V := {x : Fin e → ℕ // weightedDegree g x = h}
  let G : SimpleGraph V := presentationFiberGraph g ∅ h
  by_cases hv : Nonempty V
  · letI : Finite V := finite_weightedDegree_fiber hg h
    letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
    let root := G.connectedComponentMk (Classical.choice hv)
    let rep (c : G.ConnectedComponent) : V := c.nonempty_supp.choose
    have hrep (c : G.ConnectedComponent) : G.connectedComponentMk (rep c) = c :=
      c.nonempty_supp.choose_spec
    let pair (c : G.ConnectedComponent) := ((rep c).val, (rep root).val)
    let others : Finset G.ConnectedComponent := Finset.univ.erase root
    let Q := others.image pair
    refine ⟨Q, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨(rep c).property, (rep root).property⟩
    · have hmono : G ≤ presentationFiberGraph g Q h :=
        presentationFiberGraph_mono g h (Finset.empty_subset Q)
      have reach (x : V) : (presentationFiberGraph g Q h).Reachable x (rep root) := by
        let c := G.connectedComponentMk x
        have hx : G.Reachable x (rep c) :=
          SimpleGraph.ConnectedComponent.exact (G := G) (hrep c).symm
        apply (hx.mono hmono).trans
        by_cases he : c = root
        · simpa only [he] using
            (SimpleGraph.Reachable.rfl (G := presentationFiberGraph g Q h) (u := rep root))
        · have hne : rep c ≠ rep root := by
            intro heq
            exact he ((hrep c).symm.trans ((congrArg G.connectedComponentMk heq).trans (hrep root)))
          have hp : pair c ∈ Q := Finset.mem_image.mpr
            ⟨c, Finset.mem_erase.mpr ⟨he, Finset.mem_univ c⟩, rfl⟩
          apply SimpleGraph.Adj.reachable
          exact ⟨hne, Or.inr (Or.inl hp)⟩
      exact fun x y ↦ (reach x).trans (reach y).symm
    · calc
        Q.card ≤ others.card := Finset.card_image_le
        _ = Nat.card G.ConnectedComponent - 1 := by
          simp only [others, Finset.card_erase_of_mem (Finset.mem_univ root), Finset.card_univ,
            Nat.card_eq_fintype_card]
  · exact ⟨∅, by simp, fun x _ ↦ (hv ⟨x⟩).elim, by simp⟩

/-- Sum the component counts over any finite set containing all disconnected
degrees. Degrees outside this set are already preconnected. -/
theorem presentationNumber_le_component_sum {e : ℕ} {g : Fin e → ℕ}
    (hg : ∀ i, 0 < g i) (D : Finset ℕ)
    (hD : ∀ h, ¬ (presentationFiberGraph g ∅ h).Preconnected → h ∈ D) :
    presentationNumber g ≤
      ∑ h ∈ D, (Nat.card (presentationFiberGraph g ∅ h).ConnectedComponent - 1) := by
  classical
  choose Q hdeg hconn hcard using fun h ↦ exists_component_relations hg h
  let R := D.biUnion Q
  have hR : IsPresentation (weightedDegree g) R := by
    apply isPresentation_of_fiberGraph_preconnected hg
    · intro p hp
      obtain ⟨h, _, hp'⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨ha, hb⟩ := hdeg h p hp'
      exact ha.trans hb.symm
    · intro h
      by_cases hm : h ∈ D
      · have hin : Q h ⊆ R := by
          intro p hp
          exact Finset.mem_biUnion.mpr ⟨h, hm, hp⟩
        exact (hconn h).mono (presentationFiberGraph_mono g h hin)
      · have hbase : (presentationFiberGraph g ∅ h).Preconnected := by
          by_contra hd
          exact hm (hD h hd)
        exact hbase.mono (presentationFiberGraph_mono g h (Finset.empty_subset R))
  calc
    presentationNumber g ≤ R.card := presentationNumber_le (g := g) hR
    _ ≤ ∑ h ∈ D, (Q h).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun h _ ↦ hcard h

/-- For a semigroup with a conductor, sum over exactly its disconnected
degrees, using their finiteness from the conductor cutoff. -/
theorem presentationNumber_le_disconnected_component_sum {e : ℕ} {g : Fin e → ℕ}
    (hg : ∀ i, 0 < g i) (hC : HasConductor (AddSubmonoid.closure (Set.range g))) :
    presentationNumber g ≤ ∑ h ∈ (finite_disconnected_degrees g hC).toFinset,
      (Nat.card (presentationFiberGraph g ∅ h).ConnectedComponent - 1) :=
  presentationNumber_le_component_sum hg _ fun _ hh ↦
    (finite_disconnected_degrees g hC).mem_toFinset.mpr hh

end Bresinsky
