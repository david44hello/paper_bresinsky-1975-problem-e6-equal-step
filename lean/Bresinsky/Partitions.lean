/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The cyclic matching of support partitions on five generators -/

@[expose] public section

namespace Bresinsky.Partitions

abbrev Vertex := Fin 5
abbrev Block := Finset Vertex
abbrev Split := Finset Block

def pairs : Finset Block := Finset.univ.powersetCard 2

/-- An unordered pair of disjoint two-element blocks. -/
def splits : Finset Split :=
  (pairs.powersetCard 2).filter fun s =>
    ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint a b

def edge (i : Vertex) : Block := {i, i + 1}
def diagonal (i : Vertex) : Block := {i, i + 2}
def edgeMatch (i : Vertex) : Split := {edge i, edge (i + 2)}
def diagonalMatch (i : Vertex) : Split := {diagonal i, diagonal (i + 4)}
def unmatched (i : Vertex) : Split := {edge i, diagonal (i + 2)}

/-- The generator pairs index the (2,3) partitions by their small block.
The first two split families absorb these partitions. -/
theorem partition_counts : pairs.card = 10 ∧ splits.card = 15 := by decide

theorem pairs_decompose :
    Finset.univ.image edge ∪ Finset.univ.image diagonal = pairs ∧
    Disjoint (Finset.univ.image edge) (Finset.univ.image diagonal) ∧
    Function.Injective edge ∧ Function.Injective diagonal := by decide

theorem splits_decompose :
    (Finset.univ.image edgeMatch ∪ Finset.univ.image diagonalMatch) ∪
        Finset.univ.image unmatched = splits ∧
    Disjoint (Finset.univ.image edgeMatch) (Finset.univ.image diagonalMatch) ∧
    Disjoint (Finset.univ.image edgeMatch ∪ Finset.univ.image diagonalMatch)
        (Finset.univ.image unmatched) ∧
    Function.Injective edgeMatch ∧ Function.Injective diagonalMatch ∧
    Function.Injective unmatched := by decide

theorem matching_incidence (i : Vertex) :
    edge i ∈ edgeMatch i ∧ diagonal i ∈ diagonalMatch i := by
  simp [edgeMatch, diagonalMatch]

open scoped BigOperators

/-- Sum bounds on the mixed buckets using their actual support partitions. -/
theorem sum_mixed_buckets (M : Split → ℕ) (N : Block → ℕ) (matched rest : ℕ)
    (he : ∀ i, M (edgeMatch i) + N (edge i) ≤ matched)
    (hd : ∀ i, M (diagonalMatch i) + N (diagonal i) ≤ matched)
    (hr : ∀ i, M (unmatched i) ≤ rest) :
    (∑ p ∈ splits, M p) + (∑ q ∈ pairs, N q) ≤ 10 * matched + 5 * rest := by
  obtain ⟨hp, hpdis, hie, hid⟩ := pairs_decompose
  obtain ⟨hs, hsdis, hudis, hiem, hidm, hiu⟩ := splits_decompose
  rw [← hp, ← hs, Finset.sum_union hudis, Finset.sum_union hsdis, Finset.sum_union hpdis,
      Finset.sum_image hiem.injOn, Finset.sum_image hidm.injOn, Finset.sum_image hiu.injOn,
      Finset.sum_image hie.injOn, Finset.sum_image hid.injOn]
  have he' := Finset.sum_le_sum (s := (Finset.univ : Finset Vertex)) (fun i _ => he i)
  have hd' := Finset.sum_le_sum (s := (Finset.univ : Finset Vertex)) (fun i _ => hd i)
  have hr' := Finset.sum_le_sum (s := (Finset.univ : Finset Vertex)) (fun i _ => hr i)
  simp [Finset.sum_add_distrib] at he' hd' hr'
  omega

end Bresinsky.Partitions
