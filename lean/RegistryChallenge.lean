/-
Bresinsky's problem (1975) has an affirmative answer for three equal-step pairs
Self-contained Palomar registry Challenge (Mathlib-only imports; Theorem 1.1 parts 1–3 and
unified main theorem, including all six sharpness/non-vacuity witnesses).
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Group.Submonoid.Finsupp
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Congruence.Defs

@[expose] public section

/-! ## Foundational Definitions (byte-for-byte from `Bresinsky.*`) -/

namespace Bresinsky

/-- The nonzero elements which do not split as a sum of two positive members. -/
def atoms (H : AddSubmonoid ℕ) : Set ℕ :=
  {x | x ∈ H ∧ x ≠ 0 ∧ ∀ y ∈ H, ∀ z ∈ H, x = y + z → y = 0 ∨ z = 0}

/-- Membership in the image of the natural semigroup inside the integers. -/
def IntMem (S : AddSubmonoid ℕ) (z : ℤ) : Prop :=
  ∃ n : ℕ, n ∈ S ∧ (n : ℤ) = z

def SymmetricAt (S : AddSubmonoid ℕ) (F : ℤ) : Prop :=
  ∀ z : ℤ, IntMem S z ↔ ¬ IntMem S (F - z)

/-- The least additive congruence containing the finite relation set `R` is
exactly equality of degrees. -/
def IsPresentation {e : ℕ} (d : (Fin e → ℕ) → ℕ)
    (R : Finset ((Fin e → ℕ) × (Fin e → ℕ))) : Prop :=
  ∀ x y, (addConGen (fun a b ↦ (a, b) ∈ R)) x y ↔ d x = d y

def weightedDegree {e : ℕ} (g x : Fin e → ℕ) : ℕ := ∑ i, x i * g i

theorem exists_presentation_size {e : ℕ} (g : Fin e → ℕ) :
    ∃ n : ℕ, ∃ R, IsPresentation (weightedDegree g) R ∧ R.card = n := by
  sorry

/-- The minimum number of degree-preserving pairs generating the full
factorization congruence of the given ordered generators. -/
noncomputable def presentationNumber {e : ℕ} (g : Fin e → ℕ) : ℕ := by
  classical exact Nat.find (exists_presentation_size g)

def SignedDivisorFace {e : ℕ} (S : AddSubmonoid ℕ) (g : Fin e → ℕ)
    (h : ℤ) (I : Finset (Fin e)) : Prop :=
  IntMem S (h - ∑ i ∈ I, (g i : ℤ))

namespace GeneratorGraph

variable {e : ℕ} (g : Fin e → ℕ)

/-- The vertices are the singleton faces of the actual divisor complex. -/
abbrev Vertex (h : ℕ) :=
  {i : Fin e // SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {i}}

/-- An edge is a two-element divisor face, equivalently a co-occurrence of
its endpoints in a factorization. -/
noncomputable def graph (h : ℕ) : SimpleGraph (Vertex g h) where
  Adj i j := i ≠ j ∧ SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {i.val, j.val}
  symm := ⟨fun i j h => ⟨h.1.symm, Finset.pair_comm i.val j.val ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end GeneratorGraph

end Bresinsky

/-! ## Constant-Step and Walk Definitions (byte-for-byte from `BresinskyB.Defs.{Core,Walks}`) -/

namespace BresinskyB

open Bresinsky

/-- A symmetric `2k`-generated numerical semigroup `H` with minimal generating
tuple `g : Fin (2 * k) → ℕ` (pairwise distinct, no ordering assumed among pairs)
having Frobenius number `F` and constant positive pair step `δ > 0`. -/
structure ConstantStepSystem (k : ℕ) (H : AddSubmonoid ℕ)
    (g : Fin (2 * k) → ℕ) (F : ℤ) (δ : ℕ) : Prop where
  hk : 2 ≤ k
  finite_complement : {n : ℕ | n ∉ H}.Finite
  injective : Function.Injective g
  generates : AddSubmonoid.closure (Set.range g) = H
  minimal : atoms H = Set.range g
  symmetric : SymmetricAt H F
  hδ : 0 < δ
  step : ∀ j : Fin k,
    g ⟨2 * j.val + 1, Nat.mul_le_mul_left 2 j.isLt⟩ =
      g ⟨2 * j.val, Nat.lt_of_succ_lt (Nat.mul_le_mul_left 2 j.isLt)⟩ + δ

/-- A symmetric 6-generated constant-step numerical semigroup
`H = ⟨g₀, g₁, g₂, g₃, g₄, g₅⟩` with `g₁ - g₀ = g₃ - g₂ = g₅ - g₄ = δ > 0`.
No ordering hypothesis is imposed on `{g₀, g₂, g₄}`. -/
abbrev SixConstantStep (H : AddSubmonoid ℕ)
    (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) : Prop :=
  ConstantStepSystem 3 H g F δ

/-- The supremum `S_CS(6)` of minimal presentation cardinalities `ρ(H)` over all
symmetric 6-generated constant-step numerical semigroups, valued in `ℕ∞`. -/
noncomputable def S_CS6 : ℕ∞ :=
  sSup { r : ℕ∞ | ∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ),
    SixConstantStep H g F δ ∧ r = (presentationNumber g : ℕ∞) }

/-- The `i`-th matched pair `{2i, 2i + 1}` in `Fin (2 * k)`. -/
def matchedPairK {k : ℕ} (i : Fin k) : Finset (Fin (2 * k)) :=
  {⟨2 * i.val, Nat.lt_of_succ_lt (Nat.mul_le_mul_left 2 i.isLt)⟩,
   ⟨2 * i.val + 1, Nat.mul_le_mul_left 2 i.isLt⟩}

/-- The `i`-th matched pair `{2i, 2i + 1}` in `Fin 6`. -/
abbrev matchedPair (i : Fin 3) : Finset (Fin 6) := matchedPairK i

/-- The vertex set of a connected component `C` of `G_h`. -/
noncomputable def compVertices {e : ℕ} (g : Fin e → ℕ) (h : ℕ)
    (C : (GeneratorGraph.graph g h).ConnectedComponent) : Finset (Fin e) := by
  classical
  exact Finset.univ.filter (fun i =>
    ∃ hi : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {i},
      (GeneratorGraph.graph g h).connectedComponentMk ⟨i, hi⟩ = C)

/-- The exact connected-component partition of `G_h` as a finset of subsets of `Fin e`. -/
noncomputable def compPartition {e : ℕ} (g : Fin e → ℕ) (h : ℕ) :
    Finset (Finset (Fin e)) := by
  classical
  letI : Fintype (GeneratorGraph.graph g h).ConnectedComponent := Fintype.ofFinite _
  exact Finset.univ.image (compVertices g h)

/-- The two-pair slot `{2i, 2i+1} | {2j, 2j+1}` for distinct `i, j : Fin 3`. -/
def twoPairSlot (g : Fin 6 → ℕ) (i j : Fin 3) : Set ℕ :=
  {h : ℕ | compPartition g h = {matchedPair i, matchedPair j}}

/-- The canonical two-pair slot `B_{01;45}` with partition `{0, 1} | {4, 5}`. -/
abbrev B0145 (g : Fin 6 → ℕ) : Set ℕ := twoPairSlot g 0 2

/-- The set `B_{123}` of three-pair Betti elements with partition
`{0, 1} | {2, 3} | {4, 5}`. -/
def B123 (g : Fin 6 → ℕ) : Set ℕ :=
  {h : ℕ | compPartition g h = {matchedPair 0, matchedPair 1, matchedPair 2}}

/-- The three-pair multiplicity `M₃(H) = |B_{123}|`. -/
noncomputable def M3 (g : Fin 6 → ℕ) : ℕ :=
  (B123 g).ncard

/-- A contiguous step-`δ` walk `h₁, h₁ + δ, ..., h₁ + (K - 1)δ` of length `K ≥ 1`
inside a degree set `S : Set ℕ`. -/
def IsContiguousWalk (S : Set ℕ) (δ h₁ K : ℕ) : Prop :=
  1 ≤ K ∧ ∀ r : ℕ, r < K → h₁ + r * δ ∈ S

/-- A maximal contiguous step-`δ` walk of length `K ≥ 1` in `S`. -/
def IsMaximalWalk (S : Set ℕ) (δ h₁ K : ℕ) : Prop :=
  IsContiguousWalk S δ h₁ K ∧
  (∀ h₀ : ℕ, h₀ + δ = h₁ → h₀ ∉ S) ∧
  h₁ + K * δ ∉ S

/-- The three exhaustive stop types for either endpoint of a maximal two-pair walk. -/
inductive StopType where
  | A
  | B
  | C
  deriving DecidableEq, Repr

/-- The unique absent pair index `k ∈ Fin 3` for distinct occupied pairs `i, j ∈ Fin 3`. -/
def absentPair (i j : Fin 3) : Fin 3 :=
  if h : i = j then ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt⟩
  else ⟨3 - i.val - j.val,
    (Nat.eq_zero_or_pos i.val).elim
      (fun hi0 =>
        Eq.ndrec (motive := fun n => 3 - n - j.val < 3)
          (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt)
            ((Nat.eq_zero_or_pos j.val).elim
              (fun hj0 => False.elim (h (Fin.ext (hi0.trans hj0.symm))))
              id))
          hi0.symm)
      (fun hipos =>
        Nat.lt_of_le_of_lt (Nat.sub_le (3 - i.val) j.val)
          (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt) hipos))⟩

/-- Lower stop predicates at `h₀ = h₁ - δ` for a walk in `twoPairSlot g i j`
with absent pair `k` (`k ≠ i, k ≠ j`). -/
def IsLowerStopA (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (δ h₁ : ℕ) (k : Fin 3) : Prop :=
  IntMem H ((h₁ : ℤ) - (δ : ℤ) - (g ⟨2 * k.val + 1, Nat.mul_le_mul_left 2 k.isLt⟩ : ℤ))

def IsLowerStopC (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (δ h₁ : ℕ) (i j k : Fin 3) : Prop :=
  ¬ IsLowerStopA H g δ h₁ k ∧
  ∃ u ∈ matchedPair i, ∃ v ∈ matchedPair j,
    IntMem H ((h₁ : ℤ) - (δ : ℤ) - (g u : ℤ) - (g v : ℤ))

/-- Upper stop predicates at `h_{K+1} = h₁ + K * δ` for a walk in `twoPairSlot g i j`
with absent pair `k` (`k ≠ i, k ≠ j`). -/
def IsUpperStopA (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (δ h₁ K : ℕ) (k : Fin 3) : Prop :=
  IntMem H (((h₁ + K * δ : ℕ) : ℤ) - (g ⟨2 * k.val, Nat.lt_of_succ_lt (Nat.mul_le_mul_left 2 k.isLt)⟩ : ℤ))

def IsUpperStopC (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (δ h₁ K : ℕ) (i j k : Fin 3) : Prop :=
  ¬ IsUpperStopA H g δ h₁ K k ∧
  ∃ u ∈ matchedPair i, ∃ v ∈ matchedPair j,
    IntMem H (((h₁ + K * δ : ℕ) : ℤ) - (g u : ℤ) - (g v : ℤ))

/-- Functional lower stop type for a maximal walk in `twoPairSlot g i j` (`i ≠ j`). -/
noncomputable def lowerStopType (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (δ h₁ : ℕ)
    (i j : Fin 3) : StopType := by
  classical
  let k := absentPair i j
  exact if IsLowerStopA H g δ h₁ k then StopType.A
    else if IsLowerStopC H g δ h₁ i j k then StopType.C
    else StopType.B

/-- Functional upper stop type for a maximal walk in `twoPairSlot g i j` (`i ≠ j`). -/
noncomputable def upperStopType (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (δ h₁ K : ℕ)
    (i j : Fin 3) : StopType := by
  classical
  let k := absentPair i j
  exact if IsUpperStopA H g δ h₁ K k then StopType.A
    else if IsUpperStopC H g δ h₁ K i j k then StopType.C
    else StopType.B

/-- Maximum length `K_max(H)` of any maximal contiguous two-pair walk across
all three two-pair slots (`0` if no two-pair Betti elements exist). -/
noncomputable def Kmax (g : Fin 6 → ℕ) (δ : ℕ) : ℕ :=
  sSup {K : ℕ | ∃ (i j : Fin 3) (h₁ : ℕ), i ≠ j ∧ IsMaximalWalk (twoPairSlot g i j) δ h₁ K}

end BresinskyB

namespace BresinskyB.Paper

open Bresinsky BresinskyB

theorem theorem_1_1_part1 :
    (∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ},
      SixConstantStep H g F δ → M3 g ≤ 3) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ),
      SixConstantStep H g F δ ∧ M3 g = 3) := by
  sorry

theorem theorem_1_1_part2 :
    (∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ},
      SixConstantStep H g F δ →
      (∀ (i j : Fin 3) (h₁ K : ℕ), i ≠ j → IsMaximalWalk (twoPairSlot g i j) δ h₁ K →
        ((lowerStopType H g δ h₁ i j = StopType.C ∨ upperStopType H g δ h₁ K i j = StopType.C) →
          K ≤ 1) ∧
        (lowerStopType H g δ h₁ i j = StopType.B → upperStopType H g δ h₁ K i j = StopType.B →
          K ≤ 2) ∧
        (((lowerStopType H g δ h₁ i j = StopType.B ∧ upperStopType H g δ h₁ K i j = StopType.A) ∨
          (lowerStopType H g δ h₁ i j = StopType.A ∧ upperStopType H g δ h₁ K i j = StopType.B)) →
          K ≤ 3) ∧
        (lowerStopType H g δ h₁ i j = StopType.A → upperStopType H g δ h₁ K i j = StopType.A →
          K ≤ 3)) ∧
      Kmax g δ ≤ 3) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) (i j : Fin 3) (h₁ : ℕ),
      SixConstantStep H g F δ ∧ i ≠ j ∧ IsMaximalWalk (twoPairSlot g i j) δ h₁ 2 ∧
      lowerStopType H g δ h₁ i j = StopType.B ∧ upperStopType H g δ h₁ 2 i j = StopType.B) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) (i j : Fin 3) (h₁ : ℕ),
      SixConstantStep H g F δ ∧ i ≠ j ∧ IsMaximalWalk (twoPairSlot g i j) δ h₁ 3 ∧
      lowerStopType H g δ h₁ i j = StopType.B ∧ upperStopType H g δ h₁ 3 i j = StopType.A) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) (i j : Fin 3) (h₁ : ℕ),
      SixConstantStep H g F δ ∧ i ≠ j ∧ IsMaximalWalk (twoPairSlot g i j) δ h₁ 3 ∧
      lowerStopType H g δ h₁ i j = StopType.A ∧ upperStopType H g δ h₁ 3 i j = StopType.B) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) (i j : Fin 3) (h₁ : ℕ),
      SixConstantStep H g F δ ∧ i ≠ j ∧ IsMaximalWalk (twoPairSlot g i j) δ h₁ 3 ∧
      lowerStopType H g δ h₁ i j = StopType.A ∧ upperStopType H g δ h₁ 3 i j = StopType.A) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ),
      SixConstantStep H g F δ ∧ Kmax g δ = 3) := by
  sorry

theorem theorem_1_1_part3 :
    (∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ},
      SixConstantStep H g F δ →
      presentationNumber g ≤ 81 + 54 * Kmax g δ + 2 * M3 g ∧
      81 + 54 * Kmax g δ + 2 * M3 g ≤ 249) ∧
    S_CS6 ≤ 249 := by
  sorry

theorem theorem_1_1_main :
    (∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ},
      SixConstantStep H g F δ →
      M3 g ≤ 3 ∧
      (∀ (i j : Fin 3) (h₁ K : ℕ), i ≠ j → IsMaximalWalk (twoPairSlot g i j) δ h₁ K →
        ((lowerStopType H g δ h₁ i j = StopType.C ∨ upperStopType H g δ h₁ K i j = StopType.C) →
          K ≤ 1) ∧
        (lowerStopType H g δ h₁ i j = StopType.B → upperStopType H g δ h₁ K i j = StopType.B →
          K ≤ 2) ∧
        (((lowerStopType H g δ h₁ i j = StopType.B ∧ upperStopType H g δ h₁ K i j = StopType.A) ∨
          (lowerStopType H g δ h₁ i j = StopType.A ∧ upperStopType H g δ h₁ K i j = StopType.B)) →
          K ≤ 3) ∧
        (lowerStopType H g δ h₁ i j = StopType.A → upperStopType H g δ h₁ K i j = StopType.A →
          K ≤ 3)) ∧
      Kmax g δ ≤ 3 ∧
      presentationNumber g ≤ 81 + 54 * Kmax g δ + 2 * M3 g ∧
      presentationNumber g ≤ 249) ∧
    S_CS6 ≤ 249 ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ),
      SixConstantStep H g F δ ∧ M3 g = 3) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) (i j : Fin 3) (h₁ : ℕ),
      SixConstantStep H g F δ ∧ i ≠ j ∧ IsMaximalWalk (twoPairSlot g i j) δ h₁ 2 ∧
      lowerStopType H g δ h₁ i j = StopType.B ∧ upperStopType H g δ h₁ 2 i j = StopType.B) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) (i j : Fin 3) (h₁ : ℕ),
      SixConstantStep H g F δ ∧ i ≠ j ∧ IsMaximalWalk (twoPairSlot g i j) δ h₁ 3 ∧
      lowerStopType H g δ h₁ i j = StopType.B ∧ upperStopType H g δ h₁ 3 i j = StopType.A) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) (i j : Fin 3) (h₁ : ℕ),
      SixConstantStep H g F δ ∧ i ≠ j ∧ IsMaximalWalk (twoPairSlot g i j) δ h₁ 3 ∧
      lowerStopType H g δ h₁ i j = StopType.A ∧ upperStopType H g δ h₁ 3 i j = StopType.B) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) (i j : Fin 3) (h₁ : ℕ),
      SixConstantStep H g F δ ∧ i ≠ j ∧ IsMaximalWalk (twoPairSlot g i j) δ h₁ 3 ∧
      lowerStopType H g δ h₁ i j = StopType.A ∧ upperStopType H g δ h₁ 3 i j = StopType.A) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ),
      SixConstantStep H g F δ ∧ Kmax g δ = 3) := by
  sorry

end BresinskyB.Paper
