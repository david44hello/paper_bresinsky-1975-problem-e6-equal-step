/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.ComponentBudget
import Bresinsky.GluingPresentation
import Bresinsky.MixedSupports
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # The lower component count for presentations of the degree kernel -/

@[expose] public section

namespace Bresinsky

/-- A nonzero common translation puts the two endpoints in the same
sharing component, since the translating vector has a positive coordinate. -/
private theorem same_component_of_shift {e h : ℕ} {g w a b : Fin e → ℕ} (hw : w ≠ 0)
    (ha : weightedDegree g (w + a) = h) (hb : weightedDegree g (w + b) = h) :
    (presentationFiberGraph g ∅ h).connectedComponentMk ⟨w + a, ha⟩ =
      (presentationFiberGraph g ∅ h).connectedComponentMk ⟨w + b, hb⟩ := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
    by_contra hn
    apply hw
    funext i
    change w i = 0
    have : ¬ 0 < w i := fun hi ↦ hn ⟨i, hi⟩
    omega
  apply SimpleGraph.ConnectedComponent.sound
  apply reachable_of_shared_index (i := i)
  · apply (mem_factorSupport _ i).mpr
    change 0 < w i + a i
    omega
  · apply (mem_factorSupport _ i).mpr
    change 0 < w i + b i
    omega

/-- Loops and duplicate labels may be discarded when forming the simple graph. -/
private theorem card_sub_one_le_edge_labels {V : Type*} (E : Finset (Sym2 V))
    (hc : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Connected) :
    Nat.card V - 1 ≤ E.card := by
  let H := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have hsub : H.edgeSet ⊆ (E : Set (Sym2 V)) := by
    intro z hz
    change z ∈ (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeSet at hz
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hz
    exact hz.1
  let incl (z : H.edgeSet) : ↥E := ⟨z.val, hsub z.property⟩
  have hinj : Function.Injective incl := fun _ _ he ↦
    Subtype.ext (congrArg (fun z : ↥E ↦ z.val) he)
  have hedge : Nat.card H.edgeSet ≤ E.card :=
    (Nat.card_le_card_of_injective incl hinj).trans_eq (Nat.card_eq_finsetCard E)
  have hvert : Nat.card V ≤ Nat.card H.edgeSet + 1 := hc.card_vert_le_card_edgeSet_add_one
  omega

/-- At degree `h`, the presentation pairs of that degree must supply
enough edges to connect the components of the sharing graph. -/
theorem component_card_sub_one_le_relations_at_degree {e : ℕ} {g : Fin e → ℕ}
    {R : Finset ((Fin e → ℕ) × (Fin e → ℕ))} (hR : IsPresentation (weightedDegree g) R) (h : ℕ) :
    Nat.card (presentationFiberGraph g ∅ h).ConnectedComponent - 1 ≤
      (R.filter (fun p ↦ weightedDegree g p.1 = h)).card := by
  classical
  let G := presentationFiberGraph g ∅ h
  let Q := R.filter (fun p ↦ weightedDegree g p.1 = h)
  change Nat.card G.ConnectedComponent - 1 ≤ Q.card
  by_cases hv : Nonempty G.ConnectedComponent
  · let root := Classical.choice hv
    -- The default only serves to define the observation outside the fiber.
    let observe (x : Fin e → ℕ) : G.ConnectedComponent :=
      if hx : weightedDegree g x = h then G.connectedComponentMk ⟨x, hx⟩ else root
    have onFiber (x : FactorFiber g h) : observe x.val = G.connectedComponentMk x := by
      simp only [observe, dif_pos x.property]
    let label (p : (Fin e → ℕ) × (Fin e → ℕ)) := s(observe p.1, observe p.2)
    let E := Q.image label
    let H := SimpleGraph.fromEdgeSet (E : Set (Sym2 G.ConnectedComponent))
    have step (a b : Fin e → ℕ) (hab : (a, b) ∈ R) (w : Fin e → ℕ) :
        H.Reachable (observe (w + a)) (observe (w + b)) := by
      have he : weightedDegree g (w + a) = weightedDegree g (w + b) := by
        simp only [weightedDegree_add, hR.degree_eq hab]
      by_cases ha : weightedDegree g (w + a) = h
      · have hb := he.symm.trans ha
        by_cases hw : w = 0
        · subst w
          simp only [zero_add] at ha ⊢
          by_cases heq : observe a = observe b
          · exact heq ▸ SimpleGraph.Reachable.rfl
          · have hq : (a, b) ∈ Q := Finset.mem_filter.mpr ⟨hab, ha⟩
            have hlabel : s(observe a, observe b) ∈ E :=
              Finset.mem_image.mpr ⟨(a, b), hq, rfl⟩
            exact SimpleGraph.Adj.reachable (show H.Adj (observe a) (observe b) from ⟨hlabel, heq⟩)
        · have heq : observe (w + a) = observe (w + b) := by
            simpa only [observe, dif_pos ha, dif_pos hb] using
              (same_component_of_shift (g := g) (w := w) (a := a) (b := b) hw ha hb)
          exact heq ▸ SimpleGraph.Reachable.rfl
      · have hb : weightedDegree g (w + b) ≠ h := fun hy ↦ ha (he.trans hy)
        simpa only [observe, dif_neg ha, dif_neg hb] using
          (SimpleGraph.Reachable.rfl (G := H) (u := root))
    have connected : H.Connected := by
      refine (SimpleGraph.connected_iff H).mpr ⟨?_, hv⟩
      intro c d
      obtain ⟨x, hx⟩ := c.nonempty_supp
      obtain ⟨y, hy⟩ := d.nonempty_supp
      change G.connectedComponentMk x = c at hx
      change G.connectedComponentMk y = d at hy
      have hgen := (hR x.val y.val).mpr (x.property.trans y.property.symm)
      have hr : H.Reachable (observe x.val) (observe y.val) :=
        GluingPresentation.of_translated_rules (R := R) H.reachableSetoid observe step hgen
      simpa only [onFiber x, onFiber y, hx, hy] using hr
    exact (card_sub_one_le_edge_labels E connected).trans Finset.card_image_le
  · letI : IsEmpty G.ConnectedComponent := ⟨fun c ↦ hv ⟨c⟩⟩
    simp only [Nat.card_of_isEmpty, Nat.zero_sub, Nat.zero_le]

/-- Any finite selection of degrees gives a lower bound for every finite
presentation. Each pair is counted in at most one degree. -/
theorem component_sum_le_presentation_card {e : ℕ} {g : Fin e → ℕ}
    {R : Finset ((Fin e → ℕ) × (Fin e → ℕ))} (hR : IsPresentation (weightedDegree g) R)
    (D : Finset ℕ) :
    (∑ h ∈ D, (Nat.card (presentationFiberGraph g ∅ h).ConnectedComponent - 1)) ≤ R.card := by
  calc
    _ ≤ ∑ h ∈ D, (R.filter (fun p ↦ weightedDegree g p.1 = h)).card :=
      Finset.sum_le_sum fun h _ ↦ component_card_sub_one_le_relations_at_degree hR h
    _ = (R.filter (fun p ↦ weightedDegree g p.1 ∈ D)).card :=
      Finset.sum_card_fiberwise_eq_card_filter R D (fun p ↦ weightedDegree g p.1)
    _ ≤ R.card := Finset.card_le_card (Finset.filter_subset ..)

theorem component_sum_le_presentationNumber {e : ℕ} (g : Fin e → ℕ) (D : Finset ℕ) :
    (∑ h ∈ D, (Nat.card (presentationFiberGraph g ∅ h).ConnectedComponent - 1)) ≤
      presentationNumber g := by
  obtain ⟨R, hR, hcard⟩ := presentationNumber_attained g
  exact (component_sum_le_presentation_card hR D).trans_eq hcard

/-- Rosales component formula on any finite set covering the disconnected degrees. -/
theorem presentationNumber_eq_component_sum {e : ℕ} {g : Fin e → ℕ} (hg : ∀ i, 0 < g i)
    (D : Finset ℕ) (hD : ∀ h, ¬ (presentationFiberGraph g ∅ h).Preconnected → h ∈ D) :
    presentationNumber g =
      ∑ h ∈ D, (Nat.card (presentationFiberGraph g ∅ h).ConnectedComponent - 1) :=
  le_antisymm (presentationNumber_le_component_sum hg D hD) (component_sum_le_presentationNumber g D)

/-- For a semigroup with a conductor, take the exact finite support of the sum. -/
theorem presentationNumber_eq_disconnected_component_sum {e : ℕ} {g : Fin e → ℕ}
    (hg : ∀ i, 0 < g i) (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    presentationNumber g = ∑ h ∈ (finite_disconnected_degrees g hc).toFinset,
      (Nat.card (presentationFiberGraph g ∅ h).ConnectedComponent - 1) :=
  presentationNumber_eq_component_sum hg _ fun _ hh ↦
    (finite_disconnected_degrees g hc).mem_toFinset.mpr hh

end Bresinsky
