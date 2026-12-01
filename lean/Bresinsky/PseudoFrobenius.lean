/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.Notation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Nat

/-!
# Pseudo-Frobenius complements of integer gaps

For an additive submonoid of the naturals with a conductor, every integer gap
can be translated by a member to a pseudo-Frobenius gap. The starting gap and
the resulting gap may be negative. All subtractions below take place in ℤ.

For the four cross-pairs of the paper, the single-generator differences must
belong to the monoid and the two-generator differences must be gaps. The
factorization-component argument establishing these inputs is upstream.
The four witnesses may coincide.
-/

@[expose] public section

namespace Bresinsky

/-- Membership in the image of the natural semigroup inside the integers. -/
def IntMem (S : AddSubmonoid ℕ) (z : ℤ) : Prop :=
  ∃ n : ℕ, n ∈ S ∧ (n : ℤ) = z

theorem intMem_add {S : AddSubmonoid ℕ} {x y : ℤ}
    (hx : IntMem S x) (hy : IntMem S y) : IntMem S (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a + b, S.add_mem ha hb, Int.natCast_add a b⟩

/-- Some natural threshold and every natural above it belong to the monoid. -/
def HasConductor (S : AddSubmonoid ℕ) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, c ≤ n → n ∈ S

/-- One more than the supremum of the finite set of natural gaps is a conductor. -/
theorem hasConductor_of_finite_complement {S : AddSubmonoid ℕ}
    (hg : {n : ℕ | n ∉ S}.Finite) : HasConductor S := by
  classical
  refine ⟨hg.toFinset.sup id + 1, ?_⟩
  intro n hn
  by_contra hgap
  have hle : n ≤ hg.toFinset.sup id :=
    Finset.le_sup (f := id) (hg.mem_toFinset.mpr hgap)
  omega

/-- An integer gap whose translate by each positive member lies in the monoid. -/
def IsPseudoFrobenius (S : AddSubmonoid ℕ) (f : ℤ) : Prop :=
  ¬ IntMem S f ∧ ∀ t : ℕ, t ∈ S → 0 < t → IntMem S (f + (t : ℤ))

/-- Every integer gap lies below a pseudo-Frobenius gap in the semigroup order. -/
theorem exists_pseudoFrobenius_above_gap {S : AddSubmonoid ℕ}
    (hC : HasConductor S) {z : ℤ} (hz : ¬ IntMem S z) :
    ∃ f : ℤ, IsPseudoFrobenius S f ∧ ∃ s : ℕ, s ∈ S ∧ f = z + (s : ℤ) := by
  classical
  obtain ⟨c, hc⟩ := hC
  let candidate (s : ℕ) : Prop := s ∈ S ∧ ¬ IntMem S (z + (s : ℤ))
  have bound {s : ℕ} (hs : candidate s) : s ≤ ((c : ℤ) - z).toNat := by
    by_contra h
    have hlarge : (c : ℤ) ≤ z + (s : ℤ) := by omega
    apply hs.2
    exact ⟨(z + (s : ℤ)).toNat, hc _ (by omega), by omega⟩
  let offsets := (Finset.range (((c : ℤ) - z).toNat + 1)).filter candidate
  have mem_offsets {s : ℕ} (hs : candidate s) : s ∈ offsets := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (bound hs)), hs⟩
  have hzero : candidate 0 := ⟨S.zero_mem, by simpa using hz⟩
  have hne : offsets.Nonempty := ⟨0, mem_offsets hzero⟩
  let m := offsets.max' hne
  have hm_mem : m ∈ offsets := offsets.max'_mem hne
  have hm : candidate m := (Finset.mem_filter.mp hm_mem).2
  refine ⟨z + (m : ℤ), ⟨hm.2, ?_⟩, m, hm.1, rfl⟩
  intro t ht hpos
  by_contra hgap
  have hmt : candidate (m + t) :=
    ⟨S.add_mem hm.1 ht, by simpa only [Int.natCast_add, Int.add_assoc] using hgap⟩
  have hle : m + t ≤ m := Finset.le_max' offsets (m + t) (mem_offsets hmt)
  omega

/-- The complement is a member from which neither indicated summand can be removed. -/
structure PFComplement (S : AddSubmonoid ℕ) (h ni nj f : ℤ) : Prop where
  isPF : IsPseudoFrobenius S f
  mem : IntMem S (f - h + ni + nj)
  sub_left_gap : ¬ IntMem S (f - h + ni + nj - ni)
  sub_right_gap : ¬ IntMem S (f - h + ni + nj - nj)

/-- Removing an occurrence of a generator from a factorization leaves a member
of the monoid. Neither indicated generator can occur in this way. -/
theorem PFComplement.excludes_summands {S : AddSubmonoid ℕ} {h ni nj f : ℤ}
    (hc : PFComplement S h ni nj f) {r : ℤ} (hr : IntMem S r) :
    f - h + ni + nj ≠ ni + r ∧ f - h + ni + nj ≠ nj + r := by
  constructor
  · intro he
    apply hc.sub_left_gap
    rwa [show f - h + ni + nj - ni = r by omega]
  · intro he
    apply hc.sub_right_gap
    rwa [show f - h + ni + nj - nj = r by omega]

theorem exists_pfComplement {S : AddSubmonoid ℕ} (hC : HasConductor S)
    {h ni nj : ℤ} (hi : IntMem S (h - ni)) (hj : IntMem S (h - nj))
    (hgap : ¬ IntMem S (h - ni - nj)) :
    ∃ f : ℤ, PFComplement S h ni nj f := by
  obtain ⟨f, hf, s, hs, he⟩ := exists_pseudoFrobenius_above_gap hC hgap
  refine ⟨f, hf, ⟨s, hs, by omega⟩, ?_, ?_⟩
  · intro hsub
    apply hf.1
    have hmem := intMem_add hsub hj
    rwa [show (f - h + ni + nj - ni) + (h - nj) = f by omega] at hmem
  · intro hsub
    apply hf.1
    have hmem := intMem_add hsub hi
    rwa [show (f - h + ni + nj - nj) + (h - ni) = f by omega] at hmem

/-- The four complements in the order u, p, q, v of the mixed-union argument. -/
theorem exists_four_pfComplements {S : AddSubmonoid ℕ} (hC : HasConductor S)
    {h n₁ n₂ n₃ n₄ : ℤ}
    (h₁ : IntMem S (h - n₁)) (h₂ : IntMem S (h - n₂))
    (h₃ : IntMem S (h - n₃)) (h₄ : IntMem S (h - n₄))
    (g₁₃ : ¬ IntMem S (h - n₁ - n₃)) (g₁₄ : ¬ IntMem S (h - n₁ - n₄))
    (g₂₃ : ¬ IntMem S (h - n₂ - n₃)) (g₂₄ : ¬ IntMem S (h - n₂ - n₄)) :
    ∃ fu fp fq fv : ℤ,
      PFComplement S h n₁ n₃ fu ∧ PFComplement S h n₁ n₄ fp ∧
      PFComplement S h n₂ n₃ fq ∧ PFComplement S h n₂ n₄ fv := by
  obtain ⟨fu, hu⟩ := exists_pfComplement hC h₁ h₃ g₁₃
  obtain ⟨fp, hp⟩ := exists_pfComplement hC h₁ h₄ g₁₄
  obtain ⟨fq, hq⟩ := exists_pfComplement hC h₂ h₃ g₂₃
  obtain ⟨fv, hv⟩ := exists_pfComplement hC h₂ h₄ g₂₄
  exact ⟨fu, fp, fq, fv, hu, hp, hq, hv⟩

end Bresinsky
