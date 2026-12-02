/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.ComponentBudgetLower
public import Bresinsky.GeneratorGraph
public import Bresinsky.Atoms
public import Bresinsky.Type
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.GCD.Basic

/-!
# Core definitions for constant-step symmetric numerical semigroups

This module defines constant-step symmetric numerical semigroups (with no
ordering assumption on the generator pairs), Rosales component partitions,
matched-pair orbits, the three-dimensional upper and lower box-partition
duality sets, and minimal three-generator Herzog relations.
-/

@[expose] public section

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

/-- The binary submonoid `S_{2i, 2i+1} = ⟨g_{2i}, g_{2i+1}⟩`. -/
def pairSubmonoid {k : ℕ} (g : Fin (2 * k) → ℕ) (i : Fin k) : AddSubmonoid ℕ :=
  AddSubmonoid.closure {g ⟨2 * i.val, by omega⟩, g ⟨2 * i.val + 1, by omega⟩}

/-- The pair gcd `Γ_i = gcd(g_{2i}, g_{2i+1})`. -/
def pairGcd {k : ℕ} (g : Fin (2 * k) → ℕ) (i : Fin k) : ℕ :=
  Nat.gcd (g ⟨2 * i.val, by omega⟩) (g ⟨2 * i.val + 1, by omega⟩)

/-- The primitive lower period coefficient `c_{2i, 2i+1} = g_{2i+1} / Γ_i`. -/
def cLo {k : ℕ} (g : Fin (2 * k) → ℕ) (i : Fin k) : ℕ :=
  g ⟨2 * i.val + 1, by omega⟩ / pairGcd g i

/-- The primitive upper period coefficient `c_{2i+1, 2i} = g_{2i} / Γ_i`. -/
def cHi {k : ℕ} (g : Fin (2 * k) → ℕ) (i : Fin k) : ℕ :=
  g ⟨2 * i.val, by omega⟩ / pairGcd g i

/-- A pair representation `a * g_{2i} + b * g_{2i+1} = x` is unwrapped when
`a < c_{2i, 2i+1}` and `b < c_{2i+1, 2i}`. -/
def IsUnwrappedRep {k : ℕ} (g : Fin (2 * k) → ℕ) (i : Fin k) (x a b : ℕ) : Prop :=
  a < cLo g i ∧ b < cHi g i ∧
    a * g ⟨2 * i.val, by omega⟩ + b * g ⟨2 * i.val + 1, by omega⟩ = x

/-- An element `x` is unwrapped in `S_{2i, 2i+1}` if it admits an unwrapped
representation. -/
def IsUnwrapped {k : ℕ} (g : Fin (2 * k) → ℕ) (i : Fin k) (x : ℕ) : Prop :=
  ∃ a b : ℕ, IsUnwrappedRep g i x a b

/-- An element `x` is wrapped in `S_{2i, 2i+1}` if `x = c_{2i, 2i+1} g_{2i} + u`
for some `u ∈ S_{2i, 2i+1}`. -/
def IsWrapped {k : ℕ} (g : Fin (2 * k) → ℕ) (i : Fin k) (x : ℕ) : Prop :=
  ∃ u : ℕ, u ∈ pairSubmonoid g i ∧ x = cLo g i * g ⟨2 * i.val, by omega⟩ + u

/-- Specializations to `k = 3` (`Fin 6`). -/
abbrev pairSubmonoid6 (g : Fin 6 → ℕ) (i : Fin 3) : AddSubmonoid ℕ := pairSubmonoid (k := 3) g i
abbrev pairGcd6 (g : Fin 6 → ℕ) (i : Fin 3) : ℕ := pairGcd (k := 3) g i
abbrev cLo6 (g : Fin 6 → ℕ) (i : Fin 3) : ℕ := cLo (k := 3) g i
abbrev cHi6 (g : Fin 6 → ℕ) (i : Fin 3) : ℕ := cHi (k := 3) g i
abbrev IsUnwrappedRep6 (g : Fin 6 → ℕ) (i : Fin 3) (x a b : ℕ) : Prop := IsUnwrappedRep (k := 3) g i x a b
abbrev IsUnwrapped6 (g : Fin 6 → ℕ) (i : Fin 3) (x : ℕ) : Prop := IsUnwrapped (k := 3) g i x
abbrev IsWrapped6 (g : Fin 6 → ℕ) (i : Fin 3) (x : ℕ) : Prop := IsWrapped (k := 3) g i x

/-- The number of connected components `c(h)` of the Rosales graph `G_h`. -/
noncomputable def compCount {e : ℕ} (g : Fin e → ℕ) (h : ℕ) : ℕ :=
  Nat.card (GeneratorGraph.graph g h).ConnectedComponent

/-- `h` is a Betti element of `⟨g⟩` iff `h > 0` and `G_h` has at least two
connected components. -/
def IsBetti {e : ℕ} (g : Fin e → ℕ) (h : ℕ) : Prop :=
  0 < h ∧ 2 ≤ compCount g h

/-- The vertex set `V_h = {i : h - g_i ∈ H}` of the Rosales graph `G_h`. -/
noncomputable def rosalesVerts {e : ℕ} (g : Fin e → ℕ) (h : ℕ) : Finset (Fin e) := by
  classical
  exact Finset.univ.filter (fun i =>
    SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {i})

/-- Presence of an edge `i ~ j` in `G_h` (`i ≠ j` and `h - g_i - g_j ∈ H`). -/
def hasRosalesEdge {e : ℕ} (g : Fin e → ℕ) (h : ℕ) (i j : Fin e) : Prop :=
  i ≠ j ∧ SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {i, j}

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

/-- `G_h` has at least one isolated vertex (singleton component). -/
def IsSingletonContaining {e : ℕ} (g : Fin e → ℕ) (h : ℕ) : Prop :=
  ∃ A ∈ compPartition g h, A.card = 1

/-- Every connected component of `G_h` has size at least 2. -/
def IsSingletonFree {e : ℕ} (g : Fin e → ℕ) (h : ℕ) : Prop :=
  ∀ A ∈ compPartition g h, 2 ≤ A.card

/-- The at most three special four-sum degrees `{g₀ + g₃, g₀ + g₅, g₂ + g₅}`. -/
def IsSpecialFourSum (g : Fin 6 → ℕ) (h : ℕ) : Prop :=
  h = g 0 + g 3 ∨ h = g 0 + g 5 ∨ h = g 2 + g 5

/-- The two-pair slot `{2i, 2i+1} | {2j, 2j+1}` for distinct `i, j : Fin 3`. -/
def twoPairSlot (g : Fin 6 → ℕ) (i j : Fin 3) : Set ℕ :=
  {h : ℕ | compPartition g h = {matchedPair i, matchedPair j}}

/-- The canonical two-pair slot `B_{01;45}` with partition `{0, 1} | {4, 5}`. -/
abbrev B0145 (g : Fin 6 → ℕ) : Set ℕ := twoPairSlot g 0 2

/-- `h` is a two-pair Betti element in one of the three two-pair slots. -/
def IsTwoPair (g : Fin 6 → ℕ) (h : ℕ) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ h ∈ twoPairSlot g i j

/-- The pair-quadruple slot `{2i, 2i+1} | (univ \ {2i, 2i+1})`. -/
def pairQuadSlot (g : Fin 6 → ℕ) (i : Fin 3) : Set ℕ :=
  {h : ℕ | compPartition g h = {matchedPair i, Finset.univ \ matchedPair i}}

/-- `h` is a pair-quadruple Betti element in one of the three pair-quadruple slots. -/
def IsPairQuad (g : Fin 6 → ℕ) (h : ℕ) : Prop :=
  ∃ i : Fin 3, h ∈ pairQuadSlot g i

/-- The set `B_{123}` of three-pair Betti elements with partition
`{0, 1} | {2, 3} | {4, 5}`. -/
def B123 (g : Fin 6 → ℕ) : Set ℕ :=
  {h : ℕ | compPartition g h = {matchedPair 0, matchedPair 1, matchedPair 2}}

/-- The three-pair multiplicity `M₃(H) = |B_{123}|`. -/
noncomputable def M3 (g : Fin 6 → ℕ) : ℕ :=
  (B123 g).ncard

/-- A Betti element is pure-matched (outside the special four-sums) if it is
two-pair, pair-quadruple (not a special four-sum), or three-pair. -/
def IsPureMatchedBetti (g : Fin 6 → ℕ) (h : ℕ) : Prop :=
  IsTwoPair g h ∨ (IsPairQuad g h ∧ ¬ IsSpecialFourSum g h) ∨ h ∈ B123 g

/-- The finite set of all Betti elements of `⟨g⟩` given a conductor. -/
noncomputable def bettiFinset {e : ℕ} (g : Fin e → ℕ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) : Finset ℕ :=
  (finite_disconnected_degrees g hc).toFinset

/-- Contribution to `ρ(H)` from a predicate `P : ℕ → Prop` on Betti elements. -/
noncomputable def rhoContrib {e : ℕ} (g : Fin e → ℕ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g)))
    (P : ℕ → Prop) : ℕ := by
  classical
  exact ∑ h ∈ (bettiFinset g hc).filter P, (compCount g h - 1)

/-! ### Three-dimensional upper and lower submonoids and box-partition duality -/

/-- Upper generator triple `(g₁, g₃, g₅)`. -/
def gUp (g : Fin 6 → ℕ) : Fin 3 → ℕ := ![g 1, g 3, g 5]

/-- Lower generator triple `(g₀, g₂, g₄)`. -/
def gDn (g : Fin 6 → ℕ) : Fin 3 → ℕ := ![g 0, g 2, g 4]

/-- Upper 3-generated submonoid `S_UP = ⟨g₁, g₃, g₅⟩`. -/
def S_UP (g : Fin 6 → ℕ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure (Set.range (gUp g))

/-- Lower 3-generated submonoid `S_DN = ⟨g₀, g₂, g₄⟩`. -/
def S_DN (g : Fin 6 → ℕ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure (Set.range (gDn g))

/-- Dot product `x · v` for `x, v : Fin 3 → ℕ`. -/
def dot3 (x v : Fin 3 → ℕ) : ℕ :=
  x 0 * v 0 + x 1 * v 1 + x 2 * v 2

/-- Upper shifted weight `W_UP(x) = x · g_up + δ`. -/
def W_UP (g : Fin 6 → ℕ) (δ : ℕ) (x : Fin 3 → ℕ) : ℤ :=
  (dot3 x (gUp g) : ℤ) + (δ : ℤ)

/-- Lower shifted weight `W_DN(x) = x · g_dn - δ`. -/
def W_DN (g : Fin 6 → ℕ) (δ : ℕ) (x : Fin 3 → ℕ) : ℤ :=
  (dot3 x (gDn g) : ℤ) - (δ : ℤ)

/-- Upper fiber `Z_UP(n) = {x ∈ ℕ³ : x · g_up = n}` for `n : ℤ`. -/
def Z_UP (g : Fin 6 → ℕ) (n : ℤ) : Set (Fin 3 → ℕ) :=
  {x : Fin 3 → ℕ | (dot3 x (gUp g) : ℤ) = n}

/-- Lower fiber `Z_DN(n) = {x ∈ ℕ³ : x · g_dn = n}` for `n : ℤ`. -/
def Z_DN (g : Fin 6 → ℕ) (n : ℤ) : Set (Fin 3 → ℕ) :=
  {x : Fin 3 → ℕ | (dot3 x (gDn g) : ℤ) = n}

/-- Upper interior `I_UP = {x ∈ ℕ³ : W_UP(x) ∈ H}`. -/
def I_UP (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (δ : ℕ) : Set (Fin 3 → ℕ) :=
  {x : Fin 3 → ℕ | IntMem H (W_UP g δ x)}

/-- Upper box union `D_UP = ⋃_{P ∈ Z_UP(F - δ)} [0, P]`. -/
def D_UP (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) : Set (Fin 3 → ℕ) :=
  {x : Fin 3 → ℕ | ∃ P ∈ Z_UP g (F - δ), ∀ i : Fin 3, x i ≤ P i}

/-- Lower interior `I_DN = {x ∈ ℕ³ : W_DN(x) ∈ H}`. -/
def I_DN (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (δ : ℕ) : Set (Fin 3 → ℕ) :=
  {x : Fin 3 → ℕ | IntMem H (W_DN g δ x)}

/-- Lower box union `D_DN = ⋃_{Q ∈ Z_DN(F + δ)} [0, Q]`. -/
def D_DN (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) : Set (Fin 3 → ℕ) :=
  {x : Fin 3 → ℕ | ∃ Q ∈ Z_DN g (F + δ), ∀ i : Fin 3, x i ≤ Q i}

/-! ### Minimal three-generator Herzog multiples and relations -/

/-- The minimal positive multiple `m_i` of `v i` expressible as a nonnegative
integer combination of the other two entries of `v : Fin 3 → ℕ`. -/
noncomputable def minMult3 (v : Fin 3 → ℕ) (i : Fin 3) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ∃ r : Fin 3 → ℕ, r i = 0 ∧ m * v i = dot3 r v}

/-- `r : Fin 3 → ℕ` realizes a minimal Herzog relation for coordinate `i` of `v`. -/
def IsHerzogRel3 (v : Fin 3 → ℕ) (i : Fin 3) (r : Fin 3 → ℕ) : Prop :=
  r i = 0 ∧ minMult3 v i * v i = dot3 r v

/-- The integer Herzog relation vector `v_i` with `-minMult3 v i` at coordinate `i`
and `r j` at coordinates `j ≠ i`. -/
noncomputable def herzogVec3 (v : Fin 3 → ℕ) (i : Fin 3) (r : Fin 3 → ℕ) : Fin 3 → ℤ :=
  fun j => if j = i then -(minMult3 v i : ℤ) else (r j : ℤ)

/-- `⟨v₀, v₁, v₂⟩` is a complete intersection (CI) iff some pair satisfies a pure
2-generator minimal relation `m_i v_i = m_j v_j`. -/
def IsCI3 (v : Fin 3 → ℕ) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ minMult3 v i * v i = minMult3 v j * v j

/-- Minimal positive multiple `m*_i` of generator `g i` in `⟨g j : j ≠ i⟩` inside
a 6-generated semigroup. -/
noncomputable def minMult6 (g : Fin 6 → ℕ) (i : Fin 6) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ∃ x : Fin 6 → ℕ, x i = 0 ∧ m * g i = weightedDegree g x}

end BresinskyB
