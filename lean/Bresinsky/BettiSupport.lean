/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.PresentationUpper
public import Mathlib.Algebra.Group.Submonoid.Finsupp

/-! # Finiteness of the degrees with disconnected factorization graph -/

@[expose] public section

namespace Bresinsky

theorem mem_closure_iff_weightedDegree {e h : ℕ} (g : Fin e → ℕ) :
    h ∈ AddSubmonoid.closure (Set.range g) ↔ ∃ c, weightedDegree g c = h := by
  simpa [weightedDegree, nsmul_eq_mul, eq_comm (a := h)] using
    (AddSubmonoid.mem_closure_range_iff_of_fintype (f := g) (x := h))

/-- When h exceeds the conductor by the sum of all generator weights it
has a factorization meeting every vertex support. -/
theorem full_support_of_large_degree {e C h : ℕ} (g : Fin e → ℕ)
    (hC : ∀ n, C ≤ n → n ∈ AddSubmonoid.closure (Set.range g))
    (hl : C + (∑ i, g i) ≤ h) :
    ∃ c, weightedDegree g c = h ∧ ∀ i, 0 < c i := by
  obtain ⟨a, ha⟩ := (mem_closure_iff_weightedDegree g).mp
    (hC (h - ∑ i, g i) (by omega))
  refine ⟨a + (fun _ => 1), ?_, fun i => Nat.zero_lt_succ (a i)⟩
  rw [weightedDegree_add, ha]
  simp only [weightedDegree, one_mul]
  omega

theorem preconnected_of_full_support {e h : ℕ} (g : Fin e → ℕ) (hh : 0 < h)
    (hc : ∃ c, weightedDegree g c = h ∧ ∀ i, 0 < c i) :
    (presentationFiberGraph g ∅ h).Preconnected := by
  obtain ⟨c, hdeg, hfull⟩ := hc
  let v : {c // weightedDegree g c = h} := ⟨c, hdeg⟩
  have reach (x : {c // weightedDegree g c = h}) : (presentationFiberGraph g ∅ h).Reachable x v := by
    by_cases he : x = v
    · subst x
      exact SimpleGraph.Reachable.rfl
    · apply SimpleGraph.Adj.reachable
      refine ⟨he, Or.inl ?_⟩
      have hex : ∃ i, 0 < x.val i := by
        by_contra! hall
        have hz : x.val = 0 := funext fun i => Nat.le_zero.mp (hall i)
        have hd := x.property
        simp [hz, weightedDegree] at hd
        omega
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, hi, hfull i⟩
  exact fun x y => (reach x).trans (reach y).symm

theorem finite_disconnected_degrees {e : ℕ} (g : Fin e → ℕ)
    (hC : HasConductor (AddSubmonoid.closure (Set.range g))) :
    {h : ℕ | ¬ (presentationFiberGraph g ∅ h).Preconnected}.Finite := by
  obtain ⟨C, hc⟩ := hC
  apply (Finset.range (C + (∑ i, g i) + 1)).finite_toSet.subset
  intro h hgap
  apply Finset.mem_range.mpr
  by_contra! hlarge
  exact hgap (preconnected_of_full_support g (by omega) (full_support_of_large_degree g hc (by omega)))

end Bresinsky
