/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.PresentationUpper

/-! # Support exclusions for the mixed (2,2) and (2,3) buckets -/

@[expose] public section

namespace Bresinsky

abbrev FactorFiber {e : ℕ} (g : Fin e → ℕ) (h : ℕ) :=
  {x : Fin e → ℕ // weightedDegree g x = h}

def factorSupport {e : ℕ} (x : Fin e → ℕ) : Finset (Fin e) :=
  Finset.univ.filter (fun i => 0 < x i)

@[simp] theorem mem_factorSupport {e : ℕ} (x : Fin e → ℕ) (i : Fin e) :
    i ∈ factorSupport x ↔ 0 < x i := by simp [factorSupport]

def Opposed {e : ℕ} (g : Fin e → ℕ) (h : ℕ) (A B : Finset (Fin e)) : Prop :=
  ∃ x y : FactorFiber g h, factorSupport x.val = A ∧ factorSupport y.val = B ∧
    ¬ (presentationFiberGraph g ∅ h).Reachable x y

def Nonredundant {e : ℕ} (g : Fin e → ℕ) (h : ℕ) (A B : Finset (Fin e)) (o : Fin e) : Prop :=
  Opposed g h A B ∧ ¬ Opposed g h A (insert o B) ∧ ¬ Opposed g h B (insert o A)

def InMixed {e : ℕ} (g : Fin e → ℕ) (h : ℕ) (A B : Finset (Fin e)) (o : Fin e) : Prop :=
  Nonredundant g h A B o ∨ Opposed g h A (insert o B)

theorem reachable_of_shared_index {e h : ℕ} {g : Fin e → ℕ} {x y : FactorFiber g h}
    {i : Fin e} (hx : i ∈ factorSupport x.val) (hy : i ∈ factorSupport y.val) :
    (presentationFiberGraph g ∅ h).Reachable x y := by
  by_cases he : x = y
  · subst y
    exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable
      (show (presentationFiberGraph g ∅ h).Adj x y from
        ⟨he, Or.inl ⟨i, (mem_factorSupport ..).mp hx, (mem_factorSupport ..).mp hy⟩⟩)

private theorem opposed_separates {e h : ℕ} {g : Fin e → ℕ}
    {u v w : FactorFiber g h} (huv : ¬ (presentationFiberGraph g ∅ h).Reachable u v)
    (huw : (presentationFiberGraph g ∅ h).Reachable u w) :
    Disjoint (factorSupport w.val) (factorSupport v.val) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact huv (huw.trans (reachable_of_shared_index hi hj))

/-- In a mixed bucket, every factorization containing both members of
the first block has exactly that support. A full factorization on the
other three indices is required only in the (2,3) case. -/
theorem mixed_first_block_rigid {e h : ℕ} {g : Fin e → ℕ} {A B : Finset (Fin e)}
    {o : Fin e} (hcover : ∀ i, i ∈ A ∨ i ∈ B ∨ i = o) (hA : A.Nonempty)
    (hm : InMixed g h A B o) (w : FactorFiber g h) (hw : A ⊆ factorSupport w.val) :
    factorSupport w.val = A := by
  obtain ⟨a, ha⟩ := hA
  refine Finset.Subset.antisymm ?_ hw
  rcases hm with ⟨⟨u, v, hu, hv, huv⟩, _, hnot⟩ | ⟨u, v, hu, hv, huv⟩
  · have huw := reachable_of_shared_index (x := u) (y := w) (i := a) (by rwa [hu]) (hw ha)
    have hdis := opposed_separates huv huw
    rw [hv] at hdis
    have hsub : factorSupport w.val ⊆ insert o A := by
      intro i hi
      rcases hcover i with h | h | rfl
      · exact Finset.mem_insert_of_mem h
      · exact (Finset.disjoint_left.mp hdis hi h).elim
      · exact Finset.mem_insert_self ..
    have homit : o ∉ factorSupport w.val := by
      intro ho
      have he := Finset.Subset.antisymm hsub (Finset.insert_subset ho hw)
      exact hnot ⟨v, w, hv, he, fun hvw => huv (huw.trans hvw.symm)⟩
    intro i hi
    rcases Finset.mem_insert.mp (hsub hi) with rfl | h
    · exact (homit hi).elim
    · exact h
  · have huw := reachable_of_shared_index (x := u) (y := w) (i := a) (by rwa [hu]) (hw ha)
    have hdis := opposed_separates huv huw
    rw [hv] at hdis
    intro i hi
    rcases hcover i with h | h | rfl
    · exact h
    · exact (Finset.disjoint_left.mp hdis hi (Finset.mem_insert_of_mem h)).elim
    · exact (Finset.disjoint_left.mp hdis hi (Finset.mem_insert_self ..)).elim

end Bresinsky
