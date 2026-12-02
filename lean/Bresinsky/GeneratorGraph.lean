/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.DivisorGluing
public import Bresinsky.ComponentSupports
public import Bresinsky.BettiSupport

/-! # Components of the generator graph and the factorization graph -/

public noncomputable section

namespace Bresinsky.GeneratorGraph

variable {e h : ℕ} (g : Fin e → ℕ)

/-- A squarefree divisor is exactly a subset of the support of a factorization. -/
theorem face_iff_support (I : Finset (Fin e)) :
    SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h I ↔
      ∃ x : FactorFiber g h, I ⊆ factorSupport x.val := by
  classical
  let b : Fin e → ℕ := fun i => if i ∈ I then 1 else 0
  have hd : weightedDegree g b = ∑ i ∈ I, g i := by
    simp [weightedDegree, b, ite_mul, Finset.sum_ite_mem]
  have hi : ((weightedDegree g b : ℕ) : ℤ) = ∑ i ∈ I, (g i : ℤ) := by
    rw [hd]
    simp
  constructor
  · rintro ⟨s, hs, he⟩
    obtain ⟨a, ha⟩ := (mem_closure_iff_weightedDegree g).mp hs
    have hf : weightedDegree g (a+b) = h := by
      rw [weightedDegree_add, ha]
      omega
    refine ⟨⟨a+b, hf⟩, ?_⟩
    intro i hii
    exact (mem_factorSupport _ _).mpr (by simp [b, hii])
  · rintro ⟨x, hx⟩
    let a : Fin e → ℕ := fun i => x.val i - b i
    have he : a + b = x.val := by
      funext i
      change x.val i - b i + b i = x.val i
      by_cases hii : i ∈ I
      · have hp := (mem_factorSupport _ _).mp (hx hii)
        simp only [b, if_pos hii]
        omega
      · simp [b, hii]
    have hv := congrArg (weightedDegree g) he
    rw [weightedDegree_add, x.property] at hv
    refine ⟨weightedDegree g a, (mem_closure_iff_weightedDegree g).mpr ⟨a, rfl⟩, ?_⟩
    omega

/-- The vertices are the singleton faces of the actual divisor complex. -/
abbrev Vertex (h : ℕ) :=
  {i : Fin e // SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {i}}

/-- An edge is a two-element divisor face, equivalently a co-occurrence of
its endpoints in a factorization. -/
@[expose] def graph (h : ℕ) : SimpleGraph (Vertex g h) where
  Adj i j := i ≠ j ∧ SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {i.val, j.val}
  symm := ⟨fun i j h => ⟨h.1.symm, Finset.pair_comm i.val j.val ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem hasWitness (i : Vertex g h) : ∃ x : FactorFiber g h, i.val ∈ factorSupport x.val := by
  obtain ⟨x, hx⟩ := (face_iff_support g {i.val}).mp i.property
  exact ⟨x, hx (Finset.mem_singleton_self _)⟩

private def witness (i : Vertex g h) := (hasWitness g i).choose

private theorem inWitness (i : Vertex g h) : i.val ∈ factorSupport (witness g i).val :=
  (hasWitness g i).choose_spec

private def fromSupport (x : FactorFiber g h) (i : Fin e) (hi : i ∈ factorSupport x.val) :
    Vertex g h :=
  ⟨i, (face_iff_support g {i}).mpr ⟨x, Finset.singleton_subset_iff.mpr hi⟩⟩

private theorem cooccur {i j : Vertex g h} (x : FactorFiber g h)
    (hi : i.val ∈ factorSupport x.val) (hj : j.val ∈ factorSupport x.val) :
    (graph g h).Reachable i j := by
  by_cases he : i = j
  · subst j
    exact SimpleGraph.Reachable.rfl
  · apply SimpleGraph.Adj.reachable
    exact ⟨he, (face_iff_support g _).mpr
      ⟨x, Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)⟩⟩

private def pick (hh : 0 < h) (x : FactorFiber g h) : Vertex g h :=
  fromSupport g x _ (factorSupport_nonempty hh x).choose_spec

private theorem pick_mem (hh : 0 < h) (x : FactorFiber g h) :
    (pick g hh x).val ∈ factorSupport x.val := (factorSupport_nonempty hh x).choose_spec

private def descend {V A : Type*} {G : SimpleGraph V} (f : V → A)
    (hedge : ∀ {x y}, G.Adj x y → f x = f y) : G.ConnectedComponent → A :=
  SimpleGraph.ConnectedComponent.lift f (by
    intro x y p
    suffices f x = f y from fun _ => this
    induction p with
    | nil => rfl
    | cons edge _ ih => exact (hedge edge).trans ih)

/-- Components correspond canonically in positive degree. Every support is
a clique, and choosing any one of its vertices gives the same component. -/
def componentEquiv (hh : 0 < h) :
    (presentationFiberGraph g ∅ h).ConnectedComponent ≃ (graph g h).ConnectedComponent := by
  let F := presentationFiberGraph g ∅ h
  let G := graph g h
  let toGen : F.ConnectedComponent → G.ConnectedComponent :=
    descend (fun x => G.connectedComponentMk (pick g hh x)) (by
      intro x y edge
      obtain ⟨i, hxi, hyi⟩ : ∃ i, 0 < x.val i ∧ 0 < y.val i := by
        rcases edge.2 with occ | pair
        · exact occ
        · simp at pair
      have hx := (mem_factorSupport _ _).mpr hxi
      have hy := (mem_factorSupport _ _).mpr hyi
      let v := fromSupport g x i hx
      exact SimpleGraph.ConnectedComponent.sound
        ((cooccur g (j := v) x (pick_mem g hh x) hx).trans
          (cooccur g (i := v) y hy (pick_mem g hh y))))
  let fromGen : G.ConnectedComponent → F.ConnectedComponent :=
    descend (fun i => F.connectedComponentMk (witness g i)) (by
      intro i j edge
      obtain ⟨x, hx⟩ := (face_iff_support g _).mp edge.2
      have hix := hx (Finset.mem_insert_self ..)
      have hjx := hx (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact SimpleGraph.ConnectedComponent.sound
        ((reachable_of_shared_index (inWitness g i) hix).trans
          (reachable_of_shared_index hjx (inWitness g j))))
  refine ⟨toGen, fromGen, ?_, ?_⟩
  · apply SimpleGraph.ConnectedComponent.ind
    intro x
    exact SimpleGraph.ConnectedComponent.sound
      (reachable_of_shared_index (inWitness g (pick g hh x)) (pick_mem g hh x))
  · apply SimpleGraph.ConnectedComponent.ind
    intro i
    exact SimpleGraph.ConnectedComponent.sound
      (cooccur g (witness g i) (pick_mem g hh (witness g i)) (inWitness g i))

end Bresinsky.GeneratorGraph
