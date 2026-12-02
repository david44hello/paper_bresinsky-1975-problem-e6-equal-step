/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import BresinskyB.Defs.Core
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Walks, stop types, symmetry orbits, dual maps, and sharp witnesses

Defines the `S₃ × ℤ₂` pair/parity symmetry action on `Fin 6`, the 13 singleton-free
four-sum-admissible orbits, contiguous and maximal step-`δ` two-pair walks, stop
types `A`, `B`, `C`, `K_max(H)`, dual complements, pair-quadruple signatures, and
the four explicit sharp witness semigroups.
-/

@[expose] public section

namespace BresinskyB

open Bresinsky

/-! ### Symmetry action of `S₃ × ℤ₂` on `{0, ..., 5}` and component partitions -/

/-- Action of `(σ, flip) ∈ S₃ × Bool` on `Fin 6`: permute the three matched pairs
by `σ` and, when `flip = true`, swap `2j ↔ 2j + 1`. -/
def symPerm (σ : Equiv.Perm (Fin 3)) (flip : Bool) : Equiv.Perm (Fin 6) where
  toFun i :=
    ⟨2 * (σ ⟨i.val / 2, by omega⟩).val + (if flip then 1 - i.val % 2 else i.val % 2), by
      have hp := (σ ⟨i.val / 2, by omega⟩).isLt
      cases flip <;> simp <;> omega⟩
  invFun i :=
    ⟨2 * (σ.symm ⟨i.val / 2, by omega⟩).val + (if flip then 1 - i.val % 2 else i.val % 2), by
      have hp := (σ.symm ⟨i.val / 2, by omega⟩).isLt
      cases flip <;> simp <;> omega⟩
  left_inv i := by
    ext
    cases flip
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hdiv : (2 * (σ ⟨i.val / 2, by omega⟩).val + i.val % 2) / 2 =
          (σ ⟨i.val / 2, by omega⟩).val := by omega
      have hmod : (2 * (σ ⟨i.val / 2, by omega⟩).val + i.val % 2) % 2 = i.val % 2 := by omega
      have hfin : (⟨(2 * (σ ⟨i.val / 2, by omega⟩).val + i.val % 2) / 2, by omega⟩ : Fin 3) =
          σ ⟨i.val / 2, by omega⟩ := Fin.ext hdiv
      rw [hfin, Equiv.symm_apply_apply, hmod]
      dsimp only
      omega
    · simp only [↓reduceIte]
      have hdiv : (2 * (σ ⟨i.val / 2, by omega⟩).val + (1 - i.val % 2)) / 2 =
          (σ ⟨i.val / 2, by omega⟩).val := by omega
      have hmod : (2 * (σ ⟨i.val / 2, by omega⟩).val + (1 - i.val % 2)) % 2 =
          1 - i.val % 2 := by omega
      have hfin : (⟨(2 * (σ ⟨i.val / 2, by omega⟩).val + (1 - i.val % 2)) / 2, by omega⟩ : Fin 3) =
          σ ⟨i.val / 2, by omega⟩ := Fin.ext hdiv
      rw [hfin, Equiv.symm_apply_apply, hmod]
      dsimp only
      omega
  right_inv i := by
    ext
    cases flip
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hdiv : (2 * (σ.symm ⟨i.val / 2, by omega⟩).val + i.val % 2) / 2 =
          (σ.symm ⟨i.val / 2, by omega⟩).val := by omega
      have hmod : (2 * (σ.symm ⟨i.val / 2, by omega⟩).val + i.val % 2) % 2 = i.val % 2 := by omega
      have hfin : (⟨(2 * (σ.symm ⟨i.val / 2, by omega⟩).val + i.val % 2) / 2, by omega⟩ : Fin 3) =
          σ.symm ⟨i.val / 2, by omega⟩ := Fin.ext hdiv
      rw [hfin, Equiv.apply_symm_apply, hmod]
      dsimp only
      omega
    · simp only [↓reduceIte]
      have hdiv : (2 * (σ.symm ⟨i.val / 2, by omega⟩).val + (1 - i.val % 2)) / 2 =
          (σ.symm ⟨i.val / 2, by omega⟩).val := by omega
      have hmod : (2 * (σ.symm ⟨i.val / 2, by omega⟩).val + (1 - i.val % 2)) % 2 =
          1 - i.val % 2 := by omega
      have hfin : (⟨(2 * (σ.symm ⟨i.val / 2, by omega⟩).val + (1 - i.val % 2)) / 2, by omega⟩ : Fin 3) =
          σ.symm ⟨i.val / 2, by omega⟩ := Fin.ext hdiv
      rw [hfin, Equiv.apply_symm_apply, hmod]
      dsimp only
      omega

/-- Induced action of `(σ, flip) ∈ S₃ × Bool` on a component partition. -/
def actPartition (σ : Equiv.Perm (Fin 3)) (flip : Bool)
    (P : Finset (Finset (Fin 6))) : Finset (Finset (Fin 6)) :=
  P.image (fun A => A.image (symPerm σ flip))

/-- `P` lies in the `S₃ × ℤ₂` orbit of `R`. -/
def InOrbit (R P : Finset (Finset (Fin 6))) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (flip : Bool), actPartition σ flip R = P

/-- The 3 pure-matched orbit representatives. -/
def pureMatchedReps : List (Finset (Finset (Fin 6))) :=
  [ {{0, 1}, {2, 3}, {4, 5}},
    {{0, 1}, {2, 3}},
    {{0, 1}, {2, 3, 4, 5}} ]

/-- The 7 four-sum-witness non-matched orbit representatives. -/
def witnessOrbitReps : List (Finset (Finset (Fin 6))) :=
  [ {{0, 2}, {1, 3}},
    {{0, 2, 4}, {1, 3, 5}},
    {{0, 1}, {2, 4}, {3, 5}},
    {{0, 1, 2}, {3, 4, 5}},
    {{0, 2}, {1, 4, 5}},
    {{0, 2}, {1, 3, 5}},
    {{0, 2}, {1, 3, 4, 5}} ]

/-- The 3 remaining non-matched orbit representatives. -/
def remainingOrbitReps : List (Finset (Finset (Fin 6))) :=
  [ {{0, 2}, {1, 5}},
    {{0, 1}, {2, 4}},
    {{0, 1}, {2, 3, 4}} ]

/-- All 13 singleton-free four-sum-admissible orbit representatives. -/
def all13OrbitReps : List (Finset (Finset (Fin 6))) :=
  pureMatchedReps ++ witnessOrbitReps ++ remainingOrbitReps

/-- `h` lies in one of the 7 four-sum-witness orbits. -/
def InWitnessOrbits (g : Fin 6 → ℕ) (h : ℕ) : Prop :=
  ∃ R ∈ witnessOrbitReps, InOrbit R (compPartition g h)

/-! ### Step-`δ` lines, two-pair walks, stop types, and `K_max(H)` -/

/-- A step-`δ` line (coset of `δℤ` in `ℕ`) determined by residue `r`. -/
def stepLine (δ r : ℕ) : Set ℕ :=
  {h : ℕ | h % δ = r % δ}

/-- A contiguous step-`δ` walk `h₁, h₁ + δ, ..., h₁ + (K - 1)δ` of length `K ≥ 1`
inside a degree set `S : Set ℕ`. -/
def IsContiguousWalk (S : Set ℕ) (δ h₁ K : ℕ) : Prop :=
  1 ≤ K ∧ ∀ r : ℕ, r < K → h₁ + r * δ ∈ S

/-- A maximal contiguous step-`δ` walk of length `K ≥ 1` in `S`. -/
def IsMaximalWalk (S : Set ℕ) (δ h₁ K : ℕ) : Prop :=
  IsContiguousWalk S δ h₁ K ∧
  (∀ h₀ : ℕ, h₀ + δ = h₁ → h₀ ∉ S) ∧
  h₁ + K * δ ∉ S

/-- Two elements `h₁, h₂` in `twoPairSlot g i j` have the same antichain orientation
on pairs `i` and `j` (either equal, or strictly ordered in the same direction on both pairs). -/
def SameOrient (g : Fin 6 → ℕ) (i j : Fin 3) (h₁ h₂ : ℕ) : Prop :=
  h₁ = h₂ ∨
  ∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ,
    IsUnwrappedRep6 g i h₁ a₁ b₁ → IsUnwrappedRep6 g j h₁ c₁ d₁ →
    IsUnwrappedRep6 g i h₂ a₂ b₂ → IsUnwrappedRep6 g j h₂ c₂ d₂ →
    (a₁ < a₂ ∧ c₁ < c₂) ∨ (a₂ < a₁ ∧ c₂ < c₁)

/-- A same-orientation chain `C ⊆ twoPairSlot g i j` of whole maximal contiguous
step-`δ` walks: every pair of elements in `C` has the same antichain orientation on
pairs `i, j`, and whenever `C` meets a maximal contiguous walk of `twoPairSlot g i j`,
it contains that entire walk. -/
def IsSameOrientChain (g : Fin 6 → ℕ) (δ : ℕ) (i j : Fin 3) (C : Set ℕ) : Prop :=
  C ⊆ twoPairSlot g i j ∧
  (∀ h₁ ∈ C, ∀ h₂ ∈ C, SameOrient g i j h₁ h₂) ∧
  (∀ h₁ K : ℕ, IsMaximalWalk (twoPairSlot g i j) δ h₁ K →
    (∃ r < K, h₁ + r * δ ∈ C) → ∀ r < K, h₁ + r * δ ∈ C)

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

def IsLowerStopB (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (δ h₁ : ℕ) (i j k : Fin 3) : Prop :=
  ¬ IsLowerStopA H g δ h₁ k ∧ ¬ IsLowerStopC H g δ h₁ i j k

/-- Upper stop predicates at `h_{K+1} = h₁ + K * δ` for a walk in `twoPairSlot g i j`
with absent pair `k` (`k ≠ i, k ≠ j`). -/
def IsUpperStopA (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (δ h₁ K : ℕ) (k : Fin 3) : Prop :=
  IntMem H (((h₁ + K * δ : ℕ) : ℤ) - (g ⟨2 * k.val, Nat.lt_of_succ_lt (Nat.mul_le_mul_left 2 k.isLt)⟩ : ℤ))

def IsUpperStopC (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (δ h₁ K : ℕ) (i j k : Fin 3) : Prop :=
  ¬ IsUpperStopA H g δ h₁ K k ∧
  ∃ u ∈ matchedPair i, ∃ v ∈ matchedPair j,
    IntMem H (((h₁ + K * δ : ℕ) : ℤ) - (g u : ℤ) - (g v : ℤ))

def IsUpperStopB (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (δ h₁ K : ℕ) (i j k : Fin 3) : Prop :=
  ¬ IsUpperStopA H g δ h₁ K k ∧ ¬ IsUpperStopC H g δ h₁ K i j k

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

/-! ### Dual complements, `X`-jumps, and pair-quadruple dual maps -/

/-- Exterior dual `X(h) = F - h + g₀ + g₅` on `B_{01;45}` (also `W₀₅(h)`). -/
def W05 (g : Fin 6 → ℕ) (F : ℤ) (h : ℕ) : ℤ :=
  F - (h : ℤ) + (g 0 : ℤ) + (g 5 : ℤ)

/-- Complement `W₀₃(h) = F - h + g₀ + g₃`. -/
def W03 (g : Fin 6 → ℕ) (F : ℤ) (h : ℕ) : ℤ :=
  F - (h : ℤ) + (g 0 : ℤ) + (g 3 : ℤ)

/-- Complement `W₂₅(h) = F - h + g₂ + g₅`. -/
def W25 (g : Fin 6 → ℕ) (F : ℤ) (h : ℕ) : ℤ :=
  F - (h : ℤ) + (g 2 : ℤ) + (g 5 : ℤ)

/-- Dual involution `ψ*(h) = F - h + g₀ + g₂ + g₅` (also `W₀₃(h) + g₄ = W₀₅(h) + g₂`). -/
def Hstar (g : Fin 6 → ℕ) (F : ℤ) (h : ℕ) : ℤ :=
  F - (h : ℤ) + (g 0 : ℤ) + (g 2 : ℤ) + (g 5 : ℤ)

/-- Shifted dual map `ψ_*(h) = ψ*(h) + δ`. -/
def Hsub (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) (h : ℕ) : ℤ :=
  Hstar g F h + (δ : ℤ)

/-- A walk `h₁, ..., h_K` in `B_{01;45}` has an `X`-jump at step `r₀` (`1 ≤ r₀ < K`,
corresponding to 1-based `r₀ + 1 ∈ {2, ..., K}`) when
`W05(h_{r₀-1}) = (c₂₃ - 1) g₂` and `W05(h_{r₀}) = (c₃₂ - 1) g₃`. -/
def HasXJumpAt (g : Fin 6 → ℕ) (F : ℤ) (δ h₁ K r₀ : ℕ) : Prop :=
  1 ≤ r₀ ∧ r₀ < K ∧
  W05 g F (h₁ + (r₀ - 1) * δ) = ((cLo6 g 1 - 1) * g 2 : ℕ) ∧
  W05 g F (h₁ + r₀ * δ) = ((cHi6 g 1 - 1) * g 3 : ℕ)

/-- A walk `h₁, ..., h_K` in `B_{01;45}` has an `X`-jump at some interior step. -/
def HasXJump (g : Fin 6 → ℕ) (F : ℤ) (δ h₁ K : ℕ) : Prop :=
  ∃ r₀, HasXJumpAt g F δ h₁ K r₀

/-- A walk `h₁, ..., h_K` in `B_{01;45}` is `X`-jump-free. -/
def IsJumpFree (g : Fin 6 → ℕ) (F : ℤ) (δ h₁ K : ℕ) : Prop :=
  ¬ HasXJump g F δ h₁ K

/-! ### Pair-quadruple cross-edge signature and `S_pure` / `S_main` -/

/-- Pair-quadruple cross-edge signature `(e_{2j, 2k}, e_{2j, 2k+1}, e_{2j+1, 2k+1})`
for an isolated pair `i` with complementary pair indices `j < k`. -/
noncomputable def pqSig01 (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (h : ℕ) :
    Bool × Bool × Bool := by
  classical
  exact (decide (IntMem H ((h : ℤ) - g 2 - g 4)),
         decide (IntMem H ((h : ℤ) - g 2 - g 5)),
         decide (IntMem H ((h : ℤ) - g 3 - g 5)))

/-- `h` in `pairQuadSlot g 0` has non-boundary representation `a ≥ 2, b ≥ 2` on `{0, 1}`. -/
def IsNonBoundaryPQ01 (g : Fin 6 → ℕ) (h : ℕ) : Prop :=
  h ∈ pairQuadSlot g 0 ∧ ¬ IsSpecialFourSum g h ∧
  ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ IsUnwrappedRep6 g 0 h a b

/-- `x : ℤ` is a positive pure multiple of generator `g idx`. -/
def IsPureGenMultiple (g : Fin 6 → ℕ) (idx : Fin 6) (x : ℤ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ x = (k * g idx : ℕ)

/-- Pure-hit subset `S_pure` in slot `{0, 1} | {2, 3, 4, 5}`: signature `(1, 0, *)` or
`(0, 0, 1)`, or hitting a pure generator multiple via `ψ*` (on `(1, 1, 1)` or `(1, 1, 0)`)
or via `ψ_*` (on `(1, 1, 1)` or `(0, 1, 1)`). -/
def InSpure01 (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ h : ℕ) : Prop :=
  IsNonBoundaryPQ01 g h ∧
  let sig := pqSig01 H g h
  (sig.1 = true ∧ sig.2.1 = false) ∨
  (sig = (false, false, true)) ∨
  ((sig = (true, true, true) ∨ sig = (true, true, false)) ∧
    (IsPureGenMultiple g 2 (Hstar g F h) ∨ IsPureGenMultiple g 4 (Hstar g F h))) ∨
  ((sig = (true, true, true) ∨ sig = (false, true, true)) ∧
    (IsPureGenMultiple g 3 (Hsub g F δ h) ∨ IsPureGenMultiple g 5 (Hsub g F δ h)))

/-- Remaining main pair-quadruple elements `S_main` in slot `{0, 1} | {2, 3, 4, 5}`. -/
def InSmain01 (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ h : ℕ) : Prop :=
  IsNonBoundaryPQ01 g h ∧ ¬ InSpure01 H g F δ h

/-- Image of `h ∈ S_main` under the three-way dual injection into `B_{23;45}`:
`ψ*(h)` on `(1,1,1)` and `(1,1,0)`, and `ψ_*(h)` on `(0,1,1)`. -/
noncomputable def pqDualImg01 (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ h : ℕ) : ℤ :=
  if pqSig01 H g h = (false, true, true) then Hsub g F δ h else Hstar g F h

/-- Pair-symmetric generalization of `IsNonBoundaryPQ01` and `InSpure01` to any isolated
pair `i : Fin 3` via a pair permutation sending `0 ↦ i`. -/
def swapPair0 (i : Fin 3) : Equiv.Perm (Fin 3) := Equiv.swap 0 i

def InSpureSlot (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ)
    (i : Fin 3) (h : ℕ) : Prop :=
  InSpure01 H (g ∘ symPerm (swapPair0 i) false) F δ h

/-- Union `S_pure` across all three pair-quadruple slots combined. -/
def InSpureAll (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ h : ℕ) : Prop :=
  ∃ i : Fin 3, InSpureSlot H g F δ i h

/-! ### Explicit sharp witness semigroups -/

/-- Witness attaining `M₃(H) = 0`: `⟨7, 8, 9, 10, 11, 12⟩` (`δ = 1, F = 13`). -/
def gWitnessM3Zero : Fin 6 → ℕ := ![7, 8, 9, 10, 11, 12]

/-- Witness attaining `M₃(H) = 3`: `⟨112, 143, 80, 111, 140, 171⟩` (`δ = 31, F = 881`). -/
def gWitnessM3 : Fin 6 → ℕ := ![112, 143, 80, 111, 140, 171]

/-- Witness attaining a length-2 `BB` walk: `⟨40, 79, 114, 153, 24, 63⟩` (`δ = 39, F = 323`). -/
def gWitnessBB : Fin 6 → ℕ := ![40, 79, 114, 153, 24, 63]

/-- Witness attaining a length-3 `BA` walk: `⟨112, 125, 132, 145, 64, 77⟩` (`δ = 13, F = 707`). -/
def gWitnessBA : Fin 6 → ℕ := ![112, 125, 132, 145, 64, 77]

/-- Witness attaining a length-3 `AB` walk (and `ρ(H) = 20`):
`⟨57, 64, 77, 84, 73, 80⟩` (`δ = 7, F = 407`). -/
def gWitnessAB : Fin 6 → ℕ := ![57, 64, 77, 84, 73, 80]

/-- Witness attaining a length-3 `AA` walk (and `ρ(H) = 22`):
`⟨80, 91, 88, 99, 100, 111⟩` (`δ = 11, F = 605`). -/
def gWitnessAA : Fin 6 → ℕ := ![80, 91, 88, 99, 100, 111]

/-- A packaged double-stopped (`AA`) two-pair walk in `B_{01;45}` with minimal
`q < m₃` and `q' < m'₂` factorizations `(p, q, s) ∈ Z_UP(h₀ - g₃)` and
`(p', q', s') ∈ Z_DN(h_{K+1} - g₂)`. -/
structure AAWalkData (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ h₁ K : ℕ) : Type where
  hK : 2 ≤ K
  hwalk : IsMaximalWalk (B0145 g) δ h₁ K
  hloA : IsLowerStopA H g δ h₁ 1
  hhiA : IsUpperStopA H g δ h₁ K 1
  p : ℕ
  q : ℕ
  s : ℕ
  hpqs : ![p, q, s] ∈ Z_UP g ((h₁ : ℤ) - (δ : ℤ) - (g 3 : ℤ))
  hq_min : ∀ x ∈ Z_UP g ((h₁ : ℤ) - (δ : ℤ) - (g 3 : ℤ)), q ≤ x 1
  p' : ℕ
  q' : ℕ
  s' : ℕ
  hpqs' : ![p', q', s'] ∈ Z_DN g (((h₁ + K * δ : ℕ) : ℤ) - (g 2 : ℤ))
  hq'_min : ∀ x ∈ Z_DN g (((h₁ + K * δ : ℕ) : ℤ) - (g 2 : ℤ)), q' ≤ x 1

end BresinskyB
