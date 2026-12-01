/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.PseudoFrobenius
public import Mathlib.Data.Set.Card

/-! # Type and signed symmetry of a numerical semigroup -/

@[expose] public section

namespace Bresinsky

/-- The type counts all pseudo-Frobenius gaps in the integer embedding. -/
noncomputable def semigroupType (S : AddSubmonoid ℕ) : ℕ :=
  {f : ℤ | IsPseudoFrobenius S f}.ncard

def SymmetricAt (S : AddSubmonoid ℕ) (F : ℤ) : Prop :=
  ∀ z : ℤ, IntMem S z ↔ ¬ IntMem S (F - z)

def AlmostSymmetricAt (S : AddSubmonoid ℕ) (F : ℤ) : Prop :=
  ∀ z : ℤ, ¬ IntMem S z →
    IntMem S (F - z) ∨ (IsPseudoFrobenius S z ∧ IsPseudoFrobenius S (F - z))

theorem SymmetricAt.complement_of_gap {S : AddSubmonoid ℕ} {F z : ℤ}
    (hs : SymmetricAt S F) (hz : ¬ IntMem S z) : IntMem S (F - z) := by
  by_contra hn
  exact hz ((hs z).mpr hn)

theorem SymmetricAt.greatest_gap {S : AddSubmonoid ℕ} {F : ℤ}
    (hs : SymmetricAt S F) : IsGreatest {z : ℤ | ¬ IntMem S z} F := by
  have hzero : IntMem S 0 := ⟨0, S.zero_mem, rfl⟩
  refine ⟨by simpa using (hs 0).mp hzero, ?_⟩
  intro z hz
  obtain ⟨k, _, hk⟩ := hs.complement_of_gap hz
  omega

theorem SymmetricAt.pseudoFrobenius_iff {S : AddSubmonoid ℕ} {F f : ℤ}
    (hs : SymmetricAt S F) : IsPseudoFrobenius S f ↔ f = F := by
  have hF : ¬ IntMem S F := hs.greatest_gap.1
  constructor
  · intro hf
    obtain ⟨k, hk, heq⟩ := hs.complement_of_gap hf.1
    by_contra hne
    have hpos : 0 < k := by omega
    have hsum := hf.2 k hk hpos
    exact hF ((show f + (k : ℤ) = F by omega) ▸ hsum)
  · intro heq
    subst f
    refine ⟨hF, ?_⟩
    intro k _ hpos
    by_contra hgap
    have hle := hs.greatest_gap.2 (show F + (k : ℤ) ∈ {z : ℤ | ¬ IntMem S z} from hgap)
    omega

theorem SymmetricAt.type_eq_one {S : AddSubmonoid ℕ} {F : ℤ}
    (hs : SymmetricAt S F) : semigroupType S = 1 := by
  have hset : {f : ℤ | IsPseudoFrobenius S f} = {F} :=
    Set.ext fun _ => hs.pseudoFrobenius_iff
  simp [semigroupType, hset]

theorem SymmetricAt.almostSymmetric {S : AddSubmonoid ℕ} {F : ℤ}
    (hs : SymmetricAt S F) : AlmostSymmetricAt S F :=
  fun _ hz => Or.inl (hs.complement_of_gap hz)

end Bresinsky
