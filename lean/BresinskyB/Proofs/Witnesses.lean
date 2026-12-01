/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import BresinskyB.Proofs.Foundations
import all Bresinsky.GeneratorGraph
import Mathlib.Tactic.Linarith

/-!
# Kernel-checked explicit sharp witness semigroups

Certifies all six explicit constant-step symmetric 6-generated witness
semigroups in the Lean kernel (with zero custom axioms) via compressed
binary-tree membership tables and a verified 6-vertex Rosales graph
reachability checker:
1. `⟨7, 8, 9, 10, 11, 12⟩` (`δ = 1, F = 13, B_{123} = ∅, M₃ = 0`);
2. `⟨112, 143, 80, 111, 140, 171⟩` (`δ = 31, F = 881, B_{123} = {591, 622, 653}, M₃ = 3`);
3. `⟨112, 125, 132, 145, 64, 77⟩` (`δ = 13, F = 707`, length-3 `BA` walk `{461, 474, 487}`);
4. `⟨57, 64, 77, 84, 73, 80⟩` (`δ = 7, F = 407, ρ = 20`, length-3 `AB` walk `{299, 306, 313}`);
5. `⟨40, 79, 114, 153, 24, 63⟩` (`δ = 39, F = 323`, length-2 `BB` walk `{159, 198}`);
6. `⟨80, 91, 88, 99, 100, 111⟩` (`δ = 11, F = 605, ρ = 22`, length-3 `AA` walk `{411, 422, 433}`).
-/

@[expose] public section

namespace BresinskyB.Proofs

open Bresinsky BresinskyB

/-! ### Compressed binary tree membership oracle and divide-and-conquer checkers -/

/-- Compressed binary tree encoding a boolean table on `[0, 2 * half)`. -/
inductive BTree where
  | f
  | t
  | n (l r : BTree)

/-- Lookup in a compressed MSB-first binary tree. -/
def BTree.get : BTree → ℕ → ℕ → Bool
  | .f, _, _ => false
  | .t, _, _ => true
  | .n l r, half, k => if k < half then l.get (half / 2) k else r.get (half / 2) (k - half)

/-- Membership predicate backed by a binary tree below conductor `c` and `true` for `k ≥ c`. -/
def memOfTree (c half : ℕ) (bt : BTree) (k : ℕ) : Bool :=
  if k < c then bt.get half k else true

/-- Divide-and-conquer bounded universal check on `[lo, min hi (lo + 2^d))` (recursion depth `≤ d`). -/
def allPow2 : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, hi, p => if lo < hi then p lo else true
  | d + 1, lo, hi, p =>
    if hi ≤ lo then true
    else allPow2 d lo hi p && allPow2 d (lo + 2 ^ d) hi p

theorem allPow2_iff (d lo hi : ℕ) (p : ℕ → Bool) :
    allPow2 d lo hi p = true ↔ ∀ k, lo ≤ k → k < lo + 2 ^ d → k < hi → p k = true := by
  induction d generalizing lo with
  | zero =>
    simp only [allPow2, Nat.pow_zero]
    split_ifs with hlt
    · constructor
      · intro hp k hlo hk _; have : k = lo := by omega
        subst this; exact hp
      · intro h; exact h lo le_rfl (by omega) hlt
    · simp only [true_iff]
      intro k hlo hk hlt'; omega
  | succ m ih =>
    simp only [allPow2]
    split_ifs with hle
    · simp only [true_iff]
      intro k hlo _ hlt; omega
    · simp only [Bool.and_eq_true, ih]
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      constructor
      · rintro ⟨hL, hR⟩ k hlo hk hlt
        by_cases hmid : k < lo + 2 ^ m
        · exact hL k hlo hmid hlt
        · exact hR k (by omega) (by omega) hlt
      · intro h
        exact ⟨fun k hlo hk hlt => h k hlo (by omega) hlt,
               fun k hlo hk hlt => h k (by omega) (by omega) hlt⟩

/-- Bounded universal check on `0, ..., n - 1` (for `n ≤ 2048`, recursion depth `≤ 11`). -/
def allBelow (n : ℕ) (p : ℕ → Bool) : Bool :=
  allPow2 11 0 n p

theorem allBelow_iff {n : ℕ} (hn : n ≤ 2048) (p : ℕ → Bool) :
    allBelow n p = true ↔ ∀ k < n, p k = true := by
  unfold allBelow
  rw [allPow2_iff]
  constructor
  · intro h k hk; exact h k (Nat.zero_le k) (by omega) hk
  · intro h k _ _ hk; exact h k hk

/-- Divide-and-conquer finite sum on `[lo, min hi (lo + 2^d))` (recursion depth `≤ d`). -/
def sumPow2 : ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, lo, hi, f => if lo < hi then f lo else 0
  | d + 1, lo, hi, f =>
    if hi ≤ lo then 0
    else sumPow2 d lo hi f + sumPow2 d (lo + 2 ^ d) hi f

theorem sumPow2_eq_sum (d lo hi : ℕ) (f : ℕ → ℕ) :
    sumPow2 d lo hi f = ∑ k ∈ Finset.Ico lo (min hi (lo + 2 ^ d)), f k := by
  induction d generalizing lo with
  | zero =>
    simp only [sumPow2, Nat.pow_zero]
    split_ifs with hlt
    · have hmin : min hi (lo + 1) = lo + 1 := Nat.min_eq_right (by omega)
      rw [hmin, Nat.Ico_succ_singleton, Finset.sum_singleton]
    · have hmin : min hi (lo + 1) ≤ lo := by omega
      rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
  | succ m ih =>
    simp only [sumPow2]
    split_ifs with hle
    · have hmin : min hi (lo + 2 ^ (m + 1)) ≤ lo := by omega
      rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    · rw [ih lo, ih (lo + 2 ^ m)]
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      by_cases hmid : hi ≤ lo + 2 ^ m
      · have h1 : min hi (lo + 2 ^ m) = hi := Nat.min_eq_left hmid
        have h2 : min hi (lo + 2 ^ m + 2 ^ m) = hi := Nat.min_eq_left (by omega)
        have h3 : min hi (lo + 2 ^ (m + 1)) = hi := Nat.min_eq_left (by omega)
        have hzero : ∑ k ∈ Finset.Ico (lo + 2 ^ m) hi, f k = 0 := by
          rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
        rw [h1, h2, h3, hzero, Nat.add_zero]
      · have h1 : min hi (lo + 2 ^ m) = lo + 2 ^ m := Nat.min_eq_right (by omega)
        have h2 : min hi (lo + 2 ^ m + 2 ^ m) = min hi (lo + 2 ^ (m + 1)) := by omega
        rw [h1, h2]
        have hle1 : lo ≤ lo + 2 ^ m := Nat.le_add_right _ _
        have hle2 : lo + 2 ^ m ≤ min hi (lo + 2 ^ (m + 1)) := by omega
        exact Finset.sum_Ico_consecutive f hle1 hle2

/-- Unrolled universal quantifier on `Fin 6`. -/
def allFin6 (p : Fin 6 → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5

/-- Unrolled existential quantifier on `Fin 6`. -/
def anyFin6 (p : Fin 6 → Bool) : Bool :=
  p 0 || p 1 || p 2 || p 3 || p 4 || p 5

/-- Unrolled cardinality counter on `Fin 6`. -/
def countFin6 (p : Fin 6 → Bool) : ℕ :=
  (if p 0 then 1 else 0) + (if p 1 then 1 else 0) + (if p 2 then 1 else 0) +
  (if p 3 then 1 else 0) + (if p 4 then 1 else 0) + (if p 5 then 1 else 0)

theorem allFin6_iff (p : Fin 6 → Bool) :
    allFin6 p = true ↔ ∀ i : Fin 6, p i = true := by
  constructor
  · intro h i
    simp only [allFin6, Bool.and_eq_true] at h
    fin_cases i <;> simp_all
  · intro h
    simp only [allFin6, Bool.and_eq_true, h 0, h 1, h 2, h 3, h 4, h 5, and_self]

theorem anyFin6_iff (p : Fin 6 → Bool) :
    anyFin6 p = true ↔ ∃ i : Fin 6, p i = true := by
  constructor
  · intro h
    simp only [anyFin6, Bool.or_eq_true] at h
    rcases h with (((((h | h) | h) | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
  · rintro ⟨i, hi⟩
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i <;> simp
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [anyFin6, hi]

theorem countFin6_eq_card (p : Fin 6 → Bool) :
    countFin6 p = (Finset.univ.filter (fun i : Fin 6 => p i = true)).card := by
  rw [Finset.card_filter, Fin.sum_univ_six]
  simp [countFin6]

/-- Complete decidable certificate checker for a `SixConstantStep` semigroup
with Frobenius number `F`, constant step `δ`, conductor `c = F + 1`, positive
generator `g i₀`, and membership oracle `mem`. -/
def checkSixCS (g : Fin 6 → ℕ) (F δ : ℕ) (i₀ : Fin 6) (mem : ℕ → Bool) : Bool :=
  let c := F + 1
  decide (0 < δ) &&
  allFin6 (fun i => decide (0 < g i)) &&
  (g 1 == g 0 + δ) && (g 3 == g 2 + δ) && (g 5 == g 4 + δ) &&
  allFin6 (fun i => allFin6 (fun j => (i == j) || (g i != g j))) &&
  mem 0 &&
  allBelow (c + g i₀) (fun n => (n == 0) || !mem n || anyFin6 (fun i => decide (g i ≤ n) && mem (n - g i))) &&
  allBelow c (fun n => !mem n || allFin6 (fun i => !decide (n + g i < c) || mem (n + g i))) &&
  allFin6 (fun i => allFin6 (fun j => !decide (g j < g i) || !mem (g i - g j))) &&
  allBelow (F + 1) (fun n => mem n != mem (F - n))

/-! ### Soundness and completeness of the membership oracle -/

private theorem exists_gen_le_of_mem {g : Fin 6 → ℕ} {n : ℕ}
    (hn : n ∈ AddSubmonoid.closure (Set.range g)) (hne : n ≠ 0) :
    ∃ i : Fin 6, g i ≤ n ∧ n - g i ∈ AddSubmonoid.closure (Set.range g) := by
  induction hn using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨i, le_rfl, by simp⟩
  | zero => exact absurd rfl hne
  | add x y _ hy ihx ihy =>
    by_cases hx0 : x = 0
    · subst hx0
      simpa using ihy (by simpa using hne)
    · obtain ⟨i, hle, hsub⟩ := ihx hx0
      refine ⟨i, le_trans hle (Nat.le_add_right x y), ?_⟩
      have heq : x + y - g i = (x - g i) + y := Nat.sub_add_comm hle
      rw [heq]
      exact (AddSubmonoid.closure (Set.range g)).add_mem hsub hy

theorem memOfTree_iff_mem {g : Fin 6 → ℕ} {F δ half : ℕ} {i₀ : Fin 6} {bt : BTree}
    (hbnd : F + 1 + g i₀ ≤ 2048)
    (hchk : checkSixCS g F δ i₀ (memOfTree (F + 1) half bt) = true) (n : ℕ) :
    n ∈ AddSubmonoid.closure (Set.range g) ↔ memOfTree (F + 1) half bt n = true := by
  set mem := memOfTree (F + 1) half bt
  set H := AddSubmonoid.closure (Set.range g)
  simp only [checkSixCS, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hpos⟩, _⟩, _⟩, _⟩, _⟩, hmem0⟩, hsound⟩, hcomp⟩, _⟩, _⟩
  rw [allFin6_iff] at hpos
  rw [allBelow_iff hbnd] at hsound
  rw [allBelow_iff (by omega : F + 1 ≤ 2048)] at hcomp
  have hgen_pos : ∀ i : Fin 6, 0 < g i := fun i => decide_eq_true_eq.mp (hpos i)
  have hge : ∀ k, F + 1 ≤ k → mem k = true := fun k hk => by
    simp only [mem, memOfTree, ite_eq_right_iff]; intro hlt; omega
  constructor
  · intro hn
    have hshift : ∀ y ∈ H, ∀ x, mem x = true → mem (x + y) = true := by
      intro y hy
      induction hy using AddSubmonoid.closure_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        intro x hx
        by_cases hlt : x + g i < F + 1
        · have hxlt : x < F + 1 := by omega
          have hc := hcomp x hxlt
          simp only [Bool.or_eq_true, Bool.not_eq_true', hx] at hc
          have hc' : (allFin6 fun i => !decide (x + g i < F + 1) || mem (x + g i)) = true :=
            hc.resolve_left (by decide)
          have hci := (allFin6_iff _).mp hc' i
          simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hci
          exact hci.resolve_left (by omega)
        · exact hge (x + g i) (by omega)
      | zero => intro x hx; simpa using hx
      | add y₁ y₂ _ _ ih₁ ih₂ =>
        intro x hx
        rw [← Nat.add_assoc]
        exact ih₂ (x + y₁) (ih₁ x hx)
    simpa using hshift n hn 0 hmem0
  · intro hmn
    induction n using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm0 : m = 0
      · subst hm0; exact H.zero_mem
      · by_cases hlt : m < F + 1 + g i₀
        · have hs := hsound m hlt
          simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', hm0, false_or, hmn] at hs
          have hex := hs.resolve_left (by decide)
          obtain ⟨i, hi⟩ := (anyFin6_iff _).mp hex
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
          have hgi : 0 < g i := hgen_pos i
          have hprev : m - g i ∈ H := ih (m - g i) (by omega) hi.2
          have heq : m = (m - g i) + g i := by omega
          rw [heq]
          exact H.add_mem hprev (AddSubmonoid.subset_closure ⟨i, rfl⟩)
        · have hgi0 : 0 < g i₀ := hgen_pos i₀
          have hge' : F + 1 ≤ m - g i₀ := by omega
          have hprev : m - g i₀ ∈ H := ih (m - g i₀) (by omega) (hge _ hge')
          have heq : m = (m - g i₀) + g i₀ := by omega
          rw [heq]
          exact H.add_mem hprev (AddSubmonoid.subset_closure ⟨i₀, rfl⟩)

theorem intMem_iff_memOfTree {g : Fin 6 → ℕ} {F δ half : ℕ} {i₀ : Fin 6} {bt : BTree}
    (hbnd : F + 1 + g i₀ ≤ 2048)
    (hchk : checkSixCS g F δ i₀ (memOfTree (F + 1) half bt) = true) (z : ℤ) :
    IntMem (AddSubmonoid.closure (Set.range g)) z ↔
      0 ≤ z ∧ memOfTree (F + 1) half bt z.toNat = true := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨Int.natCast_nonneg n, (memOfTree_iff_mem hbnd hchk n).mp hn⟩
  · rintro ⟨hz, hm⟩
    exact ⟨z.toNat, (memOfTree_iff_mem hbnd hchk z.toNat).mpr hm, Int.toNat_of_nonneg hz⟩

theorem sixConstantStep_of_check {g : Fin 6 → ℕ} {F δ half : ℕ} {i₀ : Fin 6} {bt : BTree}
    (hbnd : F + 1 + g i₀ ≤ 2048)
    (hchk : checkSixCS g F δ i₀ (memOfTree (F + 1) half bt) = true) :
    SixConstantStep (AddSubmonoid.closure (Set.range g)) g (F : ℤ) δ := by
  have hmem := memOfTree_iff_mem hbnd hchk
  have hint := intMem_iff_memOfTree hbnd hchk
  set mem := memOfTree (F + 1) half bt
  set H := AddSubmonoid.closure (Set.range g)
  have hchk' := hchk
  simp only [checkSixCS, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk'
  rcases hchk' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hδ, hpos⟩, hs1⟩, hs3⟩, hs5⟩, hinj⟩, _⟩, _⟩, _⟩, hatom⟩, hsym⟩
  rw [allFin6_iff] at hpos hinj hatom
  rw [allBelow_iff (by omega : F + 1 ≤ 2048)] at hsym
  have hgen_pos : ∀ i : Fin 6, 0 < g i := fun i => decide_eq_true_eq.mp (hpos i)
  have hge_mem : ∀ k, F + 1 ≤ k → mem k = true := fun k hk => by
    simp only [mem, memOfTree, ite_eq_right_iff]; intro hlt; omega
  have hge : ∀ k, F + 1 ≤ k → k ∈ H := fun k hk => (hmem k).mpr (hge_mem k hk)
  refine ⟨by omega, ?_, ?_, rfl, ?_, ?_, hδ, ?_⟩
  · exact (Set.finite_lt_nat (F + 1)).subset fun n hn =>
      Nat.lt_of_not_ge fun hge' => hn (hge n hge')
  · intro i j hij
    have h := (allFin6_iff _).mp (hinj i) j
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
    exact h.resolve_right (fun hne => hne hij)
  · ext n
    constructor
    · intro hn
      obtain ⟨i, hle, hsub⟩ := exists_gen_le_of_mem hn.1 hn.2.1
      have hsplit := hn.2.2 (g i) (AddSubmonoid.subset_closure ⟨i, rfl⟩) (n - g i) hsub (by omega)
      rcases hsplit with h0 | hsub0
      · exact absurd h0 (Nat.ne_of_gt (hgen_pos i))
      · exact ⟨i, by omega⟩
    · rintro ⟨i, rfl⟩
      refine ⟨AddSubmonoid.subset_closure ⟨i, rfl⟩, Nat.ne_of_gt (hgen_pos i), ?_⟩
      intro y hy z hz hsum
      by_contra hne
      push Not at hne
      obtain ⟨j, hle, hsub⟩ := exists_gen_le_of_mem hy hne.1
      have hlt : g j < g i := by omega
      have hdiff : g i - g j ∈ H := by
        have heq : g i - g j = (y - g j) + z := by omega
        rw [heq]
        exact H.add_mem hsub hz
      have ha := (allFin6_iff _).mp (hatom i) j
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at ha
      rcases ha with hge' | hf
      · omega
      · have ht := (hmem (g i - g j)).mp hdiff
        rw [ht] at hf
        exact absurd hf (by decide)
  · intro z
    rw [hint z, hint ((F : ℤ) - z)]
    by_cases hz0 : z < 0
    · have h4 : mem ((F : ℤ) - z).toNat = true := hge_mem _ (by omega)
      constructor
      · intro h; omega
      · intro hnot; exact absurd ⟨by omega, h4⟩ hnot
    · by_cases hzF : (F : ℤ) < z
      · have h2 : mem z.toNat = true := hge_mem _ (by omega)
        constructor
        · intro _ h; omega
        · intro _; exact ⟨by omega, h2⟩
      · have h1 : 0 ≤ z := by omega
        have h2 : 0 ≤ (F : ℤ) - z := by omega
        have hnlt : z.toNat < F + 1 := by omega
        have hsub : ((F : ℤ) - z).toNat = F - z.toNat := by omega
        have hs := hsym z.toNat hnlt
        simp only [bne_iff_ne] at hs
        rw [hsub]
        simp only [h1, h2, true_and]
        cases hm : mem z.toNat <;> cases hm' : mem (F - z.toNat) <;> simp_all
  · intro j
    fin_cases j <;> assumption

/-! ### Computable 6-vertex Rosales graph, `B123`, `B0145`, and `compCount` -/

def hasVert (mem : ℕ → Bool) (g : Fin 6 → ℕ) (h : ℕ) (i : Fin 6) : Bool :=
  decide (g i ≤ h) && mem (h - g i)

def hasEdge (mem : ℕ → Bool) (g : Fin 6 → ℕ) (h : ℕ) (i j : Fin 6) : Bool :=
  (i != j) && decide (g i + g j ≤ h) && mem (h - g i - g j)

private theorem hasEdge_symm (mem : ℕ → Bool) (g : Fin 6 → ℕ) (h : ℕ) (x y : Fin 6) :
    hasEdge mem g h x y = hasEdge mem g h y x := by
  unfold hasEdge
  by_cases hxy : x = y
  · subst hxy; simp
  · have h1 : (x != y) = true := bne_iff_ne.mpr hxy
    have h2 : (y != x) = true := bne_iff_ne.mpr (Ne.symm hxy)
    rw [h1, h2, Nat.add_comm (g x) (g y), Nat.sub_sub, Nat.sub_sub, Nat.add_comm (g x) (g y)]

theorem wit_signedDivisorFace_singleton_iff {g : Fin 6 → ℕ} {mem : ℕ → Bool}
    (hmem : ∀ n, n ∈ AddSubmonoid.closure (Set.range g) ↔ mem n = true)
    (h : ℕ) (i : Fin 6) :
    SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {i} ↔
      hasVert mem g h i = true := by
  simp only [SignedDivisorFace, Finset.sum_singleton, hasVert, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨m, hm, heq⟩
    have hle : g i ≤ h := by omega
    have hm' : m = h - g i := by omega
    exact ⟨hle, (hmem (h - g i)).mp (hm' ▸ hm)⟩
  · rintro ⟨hle, hm⟩
    exact ⟨h - g i, (hmem (h - g i)).mpr hm, by omega⟩

theorem wit_signedDivisorFace_pair_iff {g : Fin 6 → ℕ} {mem : ℕ → Bool}
    (hmem : ∀ n, n ∈ AddSubmonoid.closure (Set.range g) ↔ mem n = true)
    (h : ℕ) {i j : Fin 6} (hij : i ≠ j) :
    SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {i, j} ↔
      hasEdge mem g h i j = true := by
  simp only [SignedDivisorFace, Finset.sum_pair hij, hasEdge, Bool.and_eq_true,
    bne_iff_ne, decide_eq_true_eq]
  constructor
  · rintro ⟨m, hm, heq⟩
    have hle : g i + g j ≤ h := by omega
    have hm' : m = h - g i - g j := by omega
    exact ⟨⟨hij, hle⟩, (hmem (h - g i - g j)).mp (hm' ▸ hm)⟩
  · rintro ⟨⟨_, hle⟩, hm⟩
    exact ⟨h - g i - g j, (hmem (h - g i - g j)).mpr hm, by omega⟩

def isB123B (mem : ℕ → Bool) (g : Fin 6 → ℕ) (h : ℕ) : Bool :=
  allFin6 (hasVert mem g h) &&
  hasEdge mem g h 0 1 && hasEdge mem g h 2 3 && hasEdge mem g h 4 5 &&
  allFin6 (fun i => allFin6 (fun j => (i.val / 2 == j.val / 2) || !hasEdge mem g h i j))

def isB0145B (mem : ℕ → Bool) (g : Fin 6 → ℕ) (h : ℕ) : Bool :=
  hasVert mem g h 0 && hasVert mem g h 1 &&
  !hasVert mem g h 2 && !hasVert mem g h 3 &&
  hasVert mem g h 4 && hasVert mem g h 5 &&
  hasEdge mem g h 0 1 && hasEdge mem g h 4 5 &&
  !hasEdge mem g h 0 4 && !hasEdge mem g h 0 5 &&
  !hasEdge mem g h 1 4 && !hasEdge mem g h 1 5

private theorem compVertices_mem_compPartition (g : Fin 6 → ℕ) (h : ℕ)
    (C : (GeneratorGraph.graph g h).ConnectedComponent) :
    compVertices g h C ∈ compPartition g h := by
  classical
  unfold compPartition
  let _ : Fintype (GeneratorGraph.graph g h).ConnectedComponent := Fintype.ofFinite _
  exact Finset.mem_image_of_mem _ (Finset.mem_univ C)

private theorem adj_of_two_comp {g : Fin 6 → ℕ} {h : ℕ}
    {C : (GeneratorGraph.graph g h).ConnectedComponent} {u v : Fin 6}
    (huv : u ≠ v) (hC : compVertices g h C = {u, v}) :
    SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {u, v} := by
  have hu : u ∈ compVertices g h C := by rw [hC]; simp
  have hv : v ∈ compVertices g h C := by rw [hC]; simp
  classical
  simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  obtain ⟨huf, humk⟩ := hu
  obtain ⟨hvf, hvmk⟩ := hv
  have hreach : (GeneratorGraph.graph g h).Reachable ⟨u, huf⟩ ⟨v, hvf⟩ :=
    SimpleGraph.ConnectedComponent.exact (humk.trans hvmk.symm)
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj _ =>
    have hwC : w.val ∈ compVertices g h C := by
      classical
      simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨w.property, (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans humk⟩
    rw [hC, Finset.mem_insert, Finset.mem_singleton] at hwC
    have hwu : w.val ≠ u := fun heq => hadj.1 (Subtype.ext heq.symm)
    have hwv : w.val = v := hwC.resolve_left hwu
    simpa [hwv] using hadj.2

private theorem same_div2_pair {j v : Fin 6} (hdiv : j.val / 2 = v.val / 2) (hne : j ≠ v) :
    (j = 0 ∧ v = 1) ∨ (j = 1 ∧ v = 0) ∨
    (j = 2 ∧ v = 3) ∨ (j = 3 ∧ v = 2) ∨
    (j = 4 ∧ v = 5) ∨ (j = 5 ∧ v = 4) := by
  have hne' : j.val ≠ v.val := fun h => hne (Fin.ext h)
  fin_cases v <;> fin_cases j <;> simp_all

private theorem mem_matchedPair_iff_div2 (j : Fin 6) (p : Fin 3) :
    j ∈ matchedPair p ↔ j.val / 2 = p.val := by
  fin_cases p <;> fin_cases j <;> decide

theorem mem_B123_iff {g : Fin 6 → ℕ} {mem : ℕ → Bool}
    (hmem : ∀ n, n ∈ AddSubmonoid.closure (Set.range g) ↔ mem n = true) (h : ℕ) :
    h ∈ B123 g ↔ isB123B mem g h = true := by
  have hv_iff := wit_signedDivisorFace_singleton_iff hmem h
  have he_iff := @wit_signedDivisorFace_pair_iff g mem hmem h
  constructor
  · intro hb
    change compPartition g h = {matchedPair 0, matchedPair 1, matchedPair 2} at hb
    have hcomp_of : ∀ p : Fin 3, ∃ C, compVertices g h C = matchedPair p := by
      intro p
      have hmemP : matchedPair p ∈ compPartition g h := by
        rw [hb]; fin_cases p <;> simp
      classical
      unfold compPartition at hmemP
      obtain ⟨C, _, hC⟩ := Finset.mem_image.mp hmemP
      exact ⟨C, hC⟩
    have hv_all : ∀ i : Fin 6, hasVert mem g h i = true := by
      intro i
      obtain ⟨C, hC⟩ := hcomp_of ⟨i.val / 2, by omega⟩
      have hiC : i ∈ compVertices g h C := by
        rw [hC, mem_matchedPair_iff_div2]
      classical
      simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hiC
      exact (hv_iff i).mp hiC.1
    have he01 : hasEdge mem g h 0 1 = true := by
      obtain ⟨C, hC⟩ := hcomp_of 0
      exact (he_iff (by decide)).mp (adj_of_two_comp (by decide) hC)
    have he23 : hasEdge mem g h 2 3 = true := by
      obtain ⟨C, hC⟩ := hcomp_of 1
      exact (he_iff (by decide)).mp (adj_of_two_comp (by decide) hC)
    have he45 : hasEdge mem g h 4 5 = true := by
      obtain ⟨C, hC⟩ := hcomp_of 2
      exact (he_iff (by decide)).mp (adj_of_two_comp (by decide) hC)
    have hnocross : ∀ i j : Fin 6, i.val / 2 ≠ j.val / 2 → hasEdge mem g h i j = false := by
      intro i j hdiv
      by_contra hne
      have ht : hasEdge mem g h i j = true := by cases hm : hasEdge mem g h i j <;> simp_all
      have hij : i ≠ j := fun hEq => hdiv (congrArg (fun x : Fin 6 => x.val / 2) hEq)
      have hfi := (hv_iff i).mpr (hv_all i)
      have hfj := (hv_iff j).mpr (hv_all j)
      have hadj : (GeneratorGraph.graph g h).Adj ⟨i, hfi⟩ ⟨j, hfj⟩ :=
        ⟨fun heq => hij (congrArg Subtype.val heq), (he_iff hij).mpr ht⟩
      set C := (GeneratorGraph.graph g h).connectedComponentMk ⟨i, hfi⟩
      have hCmem := compVertices_mem_compPartition g h C
      have hiC : i ∈ compVertices g h C := by
        classical
        simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hfi, rfl⟩
      have hjC : j ∈ compVertices g h C := by
        classical
        simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hfj, (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm⟩
      rw [hb] at hCmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hCmem
      rcases hCmem with hC | hC | hC <;>
        rw [hC, mem_matchedPair_iff_div2] at hiC hjC <;> omega
    simp only [isB123B, Bool.and_eq_true, allFin6_iff, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
    refine ⟨⟨⟨⟨hv_all, he01⟩, he23⟩, he45⟩, fun i j => ?_⟩
    by_cases hdiv : i.val / 2 = j.val / 2
    · exact Or.inl hdiv
    · exact Or.inr (hnocross i j hdiv)
  · intro hchk
    simp only [isB123B, Bool.and_eq_true, allFin6_iff, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk
    rcases hchk with ⟨⟨⟨⟨hv_all, he01⟩, he23⟩, he45⟩, hnocross⟩
    have hwalk_div : ∀ (a b : GeneratorGraph.Vertex g h),
        (GeneratorGraph.graph g h).Walk a b → a.val.val / 2 = b.val.val / 2 := by
      intro a b p
      induction p with
      | nil => rfl
      | @cons u w _ hadj _ ih =>
        have huw : u.val ≠ w.val := fun heq => hadj.1 (Subtype.ext heq)
        have he := (he_iff huw).mp hadj.2
        rcases hnocross u.val w.val with hEq | hF
        · exact hEq.trans ih
        · rw [he] at hF; exact absurd hF (by decide)
    have hcomp_eq : ∀ (v : GeneratorGraph.Vertex g h),
        compVertices g h ((GeneratorGraph.graph g h).connectedComponentMk v) =
          matchedPair ⟨v.val.val / 2, by omega⟩ := by
      intro v
      ext j
      classical
      rw [mem_matchedPair_iff_div2]
      simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hjf, hmk⟩
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hmk
        exact hwalk_div ⟨j, hjf⟩ v p
      · intro hdiv
        have hjf : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {j} :=
          (hv_iff j).mpr (hv_all j)
        refine ⟨hjf, SimpleGraph.ConnectedComponent.sound ?_⟩
        by_cases hjv : j = v.val
        · have : (⟨j, hjf⟩ : GeneratorGraph.Vertex g h) = v := Subtype.ext hjv
          rw [this]
        · apply SimpleGraph.Adj.reachable
          refine ⟨fun heq => hjv (congrArg Subtype.val heq), ?_⟩
          dsimp only
          rcases same_div2_pair hdiv hjv with
            ⟨rfl, hv1⟩ | ⟨rfl, hv0⟩ | ⟨rfl, hv3⟩ | ⟨rfl, hv2⟩ | ⟨rfl, hv5⟩ | ⟨rfl, hv4⟩
          · rw [hv1]; exact (he_iff (i := 0) (j := 1) (by decide)).mpr he01
          · rw [hv0, Finset.pair_comm]; exact (he_iff (i := 0) (j := 1) (by decide)).mpr he01
          · rw [hv3]; exact (he_iff (i := 2) (j := 3) (by decide)).mpr he23
          · rw [hv2, Finset.pair_comm]; exact (he_iff (i := 2) (j := 3) (by decide)).mpr he23
          · rw [hv5]; exact (he_iff (i := 4) (j := 5) (by decide)).mpr he45
          · rw [hv4, Finset.pair_comm]; exact (he_iff (i := 4) (j := 5) (by decide)).mpr he45
    change compPartition g h = {matchedPair 0, matchedPair 1, matchedPair 2}
    classical
    ext A
    simp only [compPartition, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨C, rfl⟩
      obtain ⟨v, hv⟩ := C.exists_rep
      have hC : C = (GeneratorGraph.graph g h).connectedComponentMk v := hv.symm
      rw [hC, hcomp_eq v]
      have hp : (⟨v.val.val / 2, by omega⟩ : Fin 3) = 0 ∨
          (⟨v.val.val / 2, by omega⟩ : Fin 3) = 1 ∨
          (⟨v.val.val / 2, by omega⟩ : Fin 3) = 2 :=
        (by decide : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2) _
      rcases hp with h0 | h1 | h2 <;> [exact Or.inl (congrArg matchedPair h0);
        exact Or.inr (Or.inl (congrArg matchedPair h1));
        exact Or.inr (Or.inr (congrArg matchedPair h2))]
    · rintro (rfl | rfl | rfl)
      · exact ⟨(GeneratorGraph.graph g h).connectedComponentMk ⟨0, (hv_iff 0).mpr (hv_all 0)⟩,
          by simpa using hcomp_eq ⟨0, (hv_iff 0).mpr (hv_all 0)⟩⟩
      · exact ⟨(GeneratorGraph.graph g h).connectedComponentMk ⟨2, (hv_iff 2).mpr (hv_all 2)⟩,
          by simpa using hcomp_eq ⟨2, (hv_iff 2).mpr (hv_all 2)⟩⟩
      · exact ⟨(GeneratorGraph.graph g h).connectedComponentMk ⟨4, (hv_iff 4).mpr (hv_all 4)⟩,
          by simpa using hcomp_eq ⟨4, (hv_iff 4).mpr (hv_all 4)⟩⟩

theorem mem_B0145_iff {g : Fin 6 → ℕ} {mem : ℕ → Bool}
    (hmem : ∀ n, n ∈ AddSubmonoid.closure (Set.range g) ↔ mem n = true) (h : ℕ) :
    h ∈ B0145 g ↔ isB0145B mem g h = true := by
  have hv_iff := wit_signedDivisorFace_singleton_iff hmem h
  have he_iff := @wit_signedDivisorFace_pair_iff g mem hmem h
  constructor
  · intro hb
    change compPartition g h = {matchedPair 0, matchedPair 2} at hb
    have hcomp_of : ∀ p ∈ ({0, 2} : Finset (Fin 3)), ∃ C, compVertices g h C = matchedPair p := by
      intro p hp
      have hmemP : matchedPair p ∈ compPartition g h := by
        rw [hb]; simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
        exact hp.imp (congrArg _) (congrArg _)
      classical
      unfold compPartition at hmemP
      obtain ⟨C, _, hC⟩ := Finset.mem_image.mp hmemP
      exact ⟨C, hC⟩
    have hv_in : ∀ i : Fin 6, i ∈ ({0, 1, 4, 5} : Finset (Fin 6)) → hasVert mem g h i = true := by
      intro i hi
      have hp : (⟨i.val / 2, by omega⟩ : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := by
        fin_cases i <;> simp_all
      obtain ⟨C, hC⟩ := hcomp_of _ hp
      have hiC : i ∈ compVertices g h C := by rw [hC, mem_matchedPair_iff_div2]
      classical
      simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hiC
      exact (hv_iff i).mp hiC.1
    have hv_out : ∀ i : Fin 6, i = 2 ∨ i = 3 → hasVert mem g h i = false := by
      intro i hi
      by_contra hne
      have ht : hasVert mem g h i = true := by cases hm : hasVert mem g h i <;> simp_all
      have hfi := (hv_iff i).mpr ht
      set C := (GeneratorGraph.graph g h).connectedComponentMk ⟨i, hfi⟩
      have hCmem := compVertices_mem_compPartition g h C
      have hiC : i ∈ compVertices g h C := by
        classical
        simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hfi, rfl⟩
      rw [hb, Finset.mem_insert, Finset.mem_singleton] at hCmem
      rcases hCmem with hC | hC <;> rw [hC, mem_matchedPair_iff_div2] at hiC <;>
        rcases hi with rfl | rfl <;> omega
    have he01 : hasEdge mem g h 0 1 = true := by
      obtain ⟨C, hC⟩ := hcomp_of 0 (by simp)
      exact (he_iff (by decide)).mp (adj_of_two_comp (by decide) hC)
    have he45 : hasEdge mem g h 4 5 = true := by
      obtain ⟨C, hC⟩ := hcomp_of 2 (by simp)
      exact (he_iff (by decide)).mp (adj_of_two_comp (by decide) hC)
    have hno : ∀ i j : Fin 6, i ∈ ({0, 1} : Finset (Fin 6)) → j ∈ ({4, 5} : Finset (Fin 6)) →
        hasEdge mem g h i j = false := by
      intro i j hi hj
      by_contra hne
      have ht : hasEdge mem g h i j = true := by cases hm : hasEdge mem g h i j <;> simp_all
      have hij : i ≠ j := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
      have hfi := (hv_iff i).mpr (hv_in i (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢; rcases hi with rfl | rfl <;> simp))
      have hfj := (hv_iff j).mpr (hv_in j (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; rcases hj with rfl | rfl <;> simp))
      have hadj : (GeneratorGraph.graph g h).Adj ⟨i, hfi⟩ ⟨j, hfj⟩ :=
        ⟨fun heq => hij (congrArg Subtype.val heq), (he_iff hij).mpr ht⟩
      set C := (GeneratorGraph.graph g h).connectedComponentMk ⟨i, hfi⟩
      have hCmem := compVertices_mem_compPartition g h C
      have hiC : i ∈ compVertices g h C := by
        classical
        simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hfi, rfl⟩
      have hjC : j ∈ compVertices g h C := by
        classical
        simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hfj, (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm⟩
      have hi0 : i.val / 2 = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> decide
      have hj2 : j.val / 2 = 2 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> decide
      rw [hb, Finset.mem_insert, Finset.mem_singleton] at hCmem
      rcases hCmem with hC | hC <;> rw [hC, mem_matchedPair_iff_div2] at hiC hjC <;> omega
    simp only [isB0145B, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv_in 0 (by simp), hv_in 1 (by simp)⟩, hv_out 2 (Or.inl rfl)⟩,
      hv_out 3 (Or.inr rfl)⟩, hv_in 4 (by simp)⟩, hv_in 5 (by simp)⟩, he01⟩, he45⟩,
      hno 0 4 (by simp) (by simp)⟩, hno 0 5 (by simp) (by simp)⟩,
      hno 1 4 (by simp) (by simp)⟩, hno 1 5 (by simp) (by simp)⟩
  · intro hchk
    simp only [isB0145B, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, hv3⟩, hv4⟩, hv5⟩, he01⟩, he45⟩, h04⟩, h05⟩, h14⟩, h15⟩
    have hvert_cases : ∀ v : GeneratorGraph.Vertex g h, v.val = 0 ∨ v.val = 1 ∨ v.val = 4 ∨ v.val = 5 := by
      intro v
      have ht := (hv_iff v.val).mp v.property
      rcases v with ⟨vv, _⟩
      fin_cases vv <;> simp_all
    have hwalk_div : ∀ (a b : GeneratorGraph.Vertex g h),
        (GeneratorGraph.graph g h).Walk a b → a.val.val / 2 = b.val.val / 2 := by
      intro a b p
      induction p with
      | nil => rfl
      | @cons u w _ hadj _ ih =>
        have huw : u.val ≠ w.val := fun heq => hadj.1 (Subtype.ext heq)
        have he := (he_iff huw).mp hadj.2
        have hu := hvert_cases u
        have hw := hvert_cases w
        have hstep : u.val.val / 2 = w.val.val / 2 := by
          rcases hu with hu | hu | hu | hu <;> rcases hw with hw | hw | hw | hw <;>
            rw [hu, hw] at he ⊢ <;>
            first
            | rfl
            | (rw [h04] at he; exact absurd he (by decide))
            | (rw [h05] at he; exact absurd he (by decide))
            | (rw [h14] at he; exact absurd he (by decide))
            | (rw [h15] at he; exact absurd he (by decide))
            | (rw [hasEdge_symm, h04] at he; exact absurd he (by decide))
            | (rw [hasEdge_symm, h05] at he; exact absurd he (by decide))
            | (rw [hasEdge_symm, h14] at he; exact absurd he (by decide))
            | (rw [hasEdge_symm, h15] at he; exact absurd he (by decide))
        exact hstep.trans ih
    have hcomp_eq : ∀ v : GeneratorGraph.Vertex g h,
        compVertices g h ((GeneratorGraph.graph g h).connectedComponentMk v) =
          if v.val.val / 2 = 0 then matchedPair 0 else matchedPair 2 := by
      intro v
      ext j
      classical
      simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
      have hvc := hvert_cases v
      have hv_div : v.val.val / 2 = 0 ∨ v.val.val / 2 = 2 := by
        rcases hvc with h0 | h0 | h0 | h0 <;> simp [h0]
      constructor
      · rintro ⟨hjf, hmk⟩
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hmk
        have hdiv : j.val / 2 = v.val.val / 2 := hwalk_div ⟨j, hjf⟩ v p
        split_ifs with h0 <;> rw [mem_matchedPair_iff_div2] <;> omega
      · intro hj
        have hdiv : j.val / 2 = v.val.val / 2 := by
          split_ifs at hj with h0 <;> rw [mem_matchedPair_iff_div2] at hj <;> omega
        have hjf : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {j} := by
          have : j = 0 ∨ j = 1 ∨ j = 4 ∨ j = 5 := by fin_cases j <;> simp_all <;> omega
          rcases this with rfl | rfl | rfl | rfl <;> exact (hv_iff _).mpr (by assumption)
        refine ⟨hjf, SimpleGraph.ConnectedComponent.sound ?_⟩
        by_cases hjv : j = v.val
        · have : (⟨j, hjf⟩ : GeneratorGraph.Vertex g h) = v := Subtype.ext hjv
          rw [this]
        · apply SimpleGraph.Adj.reachable
          refine ⟨fun heq => hjv (congrArg Subtype.val heq), ?_⟩
          dsimp only
          rcases same_div2_pair hdiv hjv with
            ⟨rfl, hv1⟩ | ⟨rfl, hv0⟩ | ⟨rfl, hv3⟩ | ⟨rfl, hv2⟩ | ⟨rfl, hv5⟩ | ⟨rfl, hv4⟩
          · rw [hv1]; exact (he_iff (i := 0) (j := 1) (by decide)).mpr he01
          · rw [hv0, Finset.pair_comm]; exact (he_iff (i := 0) (j := 1) (by decide)).mpr he01
          · simp [hv3] at hvc
          · simp [hv2] at hvc
          · rw [hv5]; exact (he_iff (i := 4) (j := 5) (by decide)).mpr he45
          · rw [hv4, Finset.pair_comm]; exact (he_iff (i := 4) (j := 5) (by decide)).mpr he45
    change compPartition g h = {matchedPair 0, matchedPair 2}
    classical
    ext A
    simp only [compPartition, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨C, rfl⟩
      obtain ⟨v, hv⟩ := C.exists_rep
      have hC : C = (GeneratorGraph.graph g h).connectedComponentMk v := hv.symm
      rw [hC, hcomp_eq v]
      split_ifs <;> simp
    · rintro (rfl | rfl)
      · exact ⟨(GeneratorGraph.graph g h).connectedComponentMk ⟨0, (hv_iff 0).mpr hv0⟩, by simp [hcomp_eq]⟩
      · exact ⟨(GeneratorGraph.graph g h).connectedComponentMk ⟨4, (hv_iff 4).mpr hv4⟩, by simp [hcomp_eq]⟩

/-! ### Computable 6-vertex BFS and exact component count `compCountB` -/

def step6 (adj : Fin 6 → Fin 6 → Bool) (m : Fin 6 → Bool) : Fin 6 → Bool :=
  fun j => m j || anyFin6 (fun k => m k && adj k j)

def iterStep6 (adj : Fin 6 → Fin 6 → Bool) : ℕ → (Fin 6 → Bool) → (Fin 6 → Bool)
  | 0, m => m
  | n + 1, m => iterStep6 adj n (step6 adj m)

def compMask (mem : ℕ → Bool) (g : Fin 6 → ℕ) (h : ℕ) (i : Fin 6) : Fin 6 → Bool :=
  iterStep6 (hasEdge mem g h) 5 (fun j => j == i)

def isMinRep (mem : ℕ → Bool) (g : Fin 6 → ℕ) (h : ℕ) (i : Fin 6) : Bool :=
  hasVert mem g h i && allFin6 (fun j => !decide (j < i) || !compMask mem g h i j)

def compCountB (mem : ℕ → Bool) (g : Fin 6 → ℕ) (h : ℕ) : ℕ :=
  countFin6 (isMinRep mem g h)

def sumRho (mem : ℕ → Bool) (g : Fin 6 → ℕ) (n : ℕ) : ℕ :=
  sumPow2 10 0 n (fun h => compCountB mem g h - 1)

private def maskSet (m : Fin 6 → Bool) : Finset (Fin 6) :=
  Finset.univ.filter (fun j => m j = true)

private theorem maskSet_subset_step6 (adj : Fin 6 → Fin 6 → Bool) (m : Fin 6 → Bool) :
    maskSet m ⊆ maskSet (step6 adj m) := by
  intro j hj
  simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and, step6, Bool.or_eq_true] at hj ⊢
  exact Or.inl hj

private theorem step6_eq_of_maskSet_eq (adj : Fin 6 → Fin 6 → Bool) (m : Fin 6 → Bool)
    (heq : maskSet (step6 adj m) = maskSet m) : step6 adj m = m := by
  funext j
  have hiff : (step6 adj m) j = true ↔ m j = true := by
    have := Finset.ext_iff.mp heq j
    simpa [maskSet] using this
  cases h1 : (step6 adj m) j <;> cases h2 : m j <;> simp_all

private theorem iterStep6_const (adj : Fin 6 → Fin 6 → Bool) (m : Fin 6 → Bool)
    (hfix : step6 adj m = m) (n : ℕ) : iterStep6 adj n m = m := by
  induction n with
  | zero => rfl
  | succ k ih => simp [iterStep6, hfix, ih]

private theorem iterStep6_closed_or_grow (adj : Fin 6 → Fin 6 → Bool) :
    ∀ n m,
      (∀ j k, (iterStep6 adj n m) j = true → adj j k = true → (iterStep6 adj n m) k = true) ∨
      (maskSet m).card + n ≤ (maskSet (iterStep6 adj n m)).card
  | 0, m => Or.inr (by simp [iterStep6])
  | n + 1, m => by
    by_cases heq : maskSet (step6 adj m) = maskSet m
    · left
      have hfix := step6_eq_of_maskSet_eq adj m heq
      rw [iterStep6, hfix, iterStep6_const adj m hfix n]
      intro j k hj hadj
      have hstep : (step6 adj m) k = true := by
        simp only [step6, Bool.or_eq_true, anyFin6_iff, Bool.and_eq_true]
        exact Or.inr ⟨j, hj, hadj⟩
      rwa [hfix] at hstep
    · have hss : maskSet m ⊂ maskSet (step6 adj m) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨maskSet_subset_step6 adj m, Ne.symm heq⟩
      have hlt : (maskSet m).card + 1 ≤ (maskSet (step6 adj m)).card :=
        Finset.card_lt_card hss
      rcases iterStep6_closed_or_grow adj n (step6 adj m) with hcl | hgr
      · exact Or.inl hcl
      · exact Or.inr (by simp only [iterStep6]; omega)

private theorem compMask_closed (mem : ℕ → Bool) (g : Fin 6 → ℕ) (h : ℕ) (i j k : Fin 6)
    (hj : compMask mem g h i j = true) (hadj : hasEdge mem g h j k = true) :
    compMask mem g h i k = true := by
  rcases iterStep6_closed_or_grow (hasEdge mem g h) 5 (fun x => x == i) with hcl | hgr
  · exact hcl j k hj hadj
  · have h1 : 1 ≤ (maskSet (fun x : Fin 6 => x == i)).card :=
      Finset.card_pos.mpr ⟨i, by simp [maskSet]⟩
    have hle := Finset.card_le_univ (maskSet (compMask mem g h i))
    simp only [Fintype.card_fin] at hle
    have h6 : (maskSet (compMask mem g h i)).card = 6 := by
      unfold compMask at hle ⊢
      omega
    have huniv : maskSet (compMask mem g h i) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using h6)
    have hk : k ∈ maskSet (compMask mem g h i) := by rw [huniv]; exact Finset.mem_univ k
    simpa [maskSet] using hk

private theorem compMask_self (mem : ℕ → Bool) (g : Fin 6 → ℕ) (h : ℕ) (i : Fin 6) :
    compMask mem g h i i = true := by
  have hmono : ∀ n m, m i = true → (iterStep6 (hasEdge mem g h) n m) i = true := by
    intro n
    induction n with
    | zero => intro m hm; exact hm
    | succ k ih =>
      intro m hm
      exact ih (step6 (hasEdge mem g h) m) (by simp [step6, hm])
  exact hmono 5 (fun x => x == i) (by simp)

private theorem vert_of_edge {g : Fin 6 → ℕ} {mem : ℕ → Bool}
    (hmem : ∀ n, n ∈ AddSubmonoid.closure (Set.range g) ↔ mem n = true)
    {h : ℕ} {j k : Fin 6} (he : hasEdge mem g h j k = true) :
    SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {k} := by
  simp only [hasEdge, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at he
  have hsub : h - g j - g k ∈ AddSubmonoid.closure (Set.range g) := (hmem _).mpr he.2
  have hk : h - g k ∈ AddSubmonoid.closure (Set.range g) := by
    have heq : h - g k = (h - g j - g k) + g j := by omega
    rw [heq]
    exact (AddSubmonoid.closure (Set.range g)).add_mem hsub (AddSubmonoid.subset_closure ⟨j, rfl⟩)
  exact (wit_signedDivisorFace_singleton_iff hmem h k).mpr
    (by simp [hasVert, show g k ≤ h by omega, (hmem _).mp hk])

theorem compMask_iff_reachable {g : Fin 6 → ℕ} {mem : ℕ → Bool}
    (hmem : ∀ n, n ∈ AddSubmonoid.closure (Set.range g) ↔ mem n = true)
    {h : ℕ} {i j : Fin 6}
    (hi : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {i})
    (hj : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {j}) :
    compMask mem g h i j = true ↔
      (GeneratorGraph.graph g h).Reachable ⟨i, hi⟩ ⟨j, hj⟩ := by
  constructor
  · intro hcm
    have hsound : ∀ n (m : Fin 6 → Bool),
        (∀ x, m x = true → ∃ hx, (GeneratorGraph.graph g h).Reachable ⟨i, hi⟩ ⟨x, hx⟩) →
        ∀ x, (iterStep6 (hasEdge mem g h) n m) x = true →
          ∃ hx, (GeneratorGraph.graph g h).Reachable ⟨i, hi⟩ ⟨x, hx⟩ := by
      intro n
      induction n with
      | zero => intro m hm x hx; exact hm x hx
      | succ k ih =>
        intro m hm
        apply ih (step6 (hasEdge mem g h) m)
        intro x hx
        simp only [step6, Bool.or_eq_true, anyFin6_iff, Bool.and_eq_true] at hx
        rcases hx with hmx | ⟨y, hmy, he⟩
        · exact hm x hmx
        · obtain ⟨hy, hry⟩ := hm y hmy
          have hxf := vert_of_edge hmem he
          have hyx : y ≠ x := by
            simp only [hasEdge, Bool.and_eq_true, bne_iff_ne] at he
            exact he.1.1
          have hadj : (GeneratorGraph.graph g h).Adj ⟨y, hy⟩ ⟨x, hxf⟩ :=
            ⟨fun hEq => hyx (congrArg Subtype.val hEq),
              (wit_signedDivisorFace_pair_iff hmem h hyx).mpr he⟩
          exact ⟨hxf, hry.trans hadj.reachable⟩
    obtain ⟨_, hr⟩ := hsound 5 (fun x => x == i)
      (fun x hx => by
        have : x = i := beq_iff_eq.mp hx
        subst this; exact ⟨hi, SimpleGraph.Reachable.rfl⟩) j hcm
    exact hr
  · intro hreach
    obtain ⟨p⟩ := hreach
    suffices ∀ (a b : GeneratorGraph.Vertex g h),
        (GeneratorGraph.graph g h).Walk a b → compMask mem g h i a.val = true →
        compMask mem g h i b.val = true from
      this ⟨i, hi⟩ ⟨j, hj⟩ p (compMask_self mem g h i)
    intro a b q
    induction q with
    | nil => exact id
    | @cons u v _ hadj _ ih =>
      intro hu
      have huv : u.val ≠ v.val := fun heq => hadj.1 (Subtype.ext heq)
      have he := (wit_signedDivisorFace_pair_iff hmem h huv).mp hadj.2
      exact ih (compMask_closed mem g h i u.val v.val hu he)

theorem compCount_eq_compCountB {g : Fin 6 → ℕ} {mem : ℕ → Bool}
    (hmem : ∀ n, n ∈ AddSubmonoid.closure (Set.range g) ↔ mem n = true) (h : ℕ) :
    compCount g h = compCountB mem g h := by
  classical
  unfold compCount compCountB
  rw [countFin6_eq_card]
  set S : Finset (Fin 6) := Finset.univ.filter (fun i => isMinRep mem g h i = true)
  have hcomp_ne : ∀ C : (GeneratorGraph.graph g h).ConnectedComponent, (compVertices g h C).Nonempty := by
    intro C
    obtain ⟨v, hv⟩ := C.exists_rep
    exact ⟨v.val, by simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨v.property, hv⟩⟩
  let toFun : (GeneratorGraph.graph g h).ConnectedComponent → S := fun C =>
    let m := (compVertices g h C).min' (hcomp_ne C)
    have hm : m ∈ compVertices g h C := Finset.min'_mem _ _
    ⟨m, by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, isMinRep, Bool.and_eq_true,
        allFin6_iff, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
      simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      obtain ⟨hmf, hmmk⟩ := hm
      refine ⟨(wit_signedDivisorFace_singleton_iff hmem h m).mp hmf, fun j => ?_⟩
      by_cases hjm : j < m
      · right
        by_contra hne
        have hcm : compMask mem g h m j = true := by cases hc : compMask mem g h m j <;> simp_all
        have hjf : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {j} := by
          have hsound : ∀ n (mask : Fin 6 → Bool),
              (∀ x, mask x = true → SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {x}) →
              ∀ x, (iterStep6 (hasEdge mem g h) n mask) x = true →
                SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {x} := by
            intro n
            induction n with
            | zero => intro mask hm' x hx; exact hm' x hx
            | succ k ih =>
              intro mask hm'
              apply ih (step6 (hasEdge mem g h) mask)
              intro x hx
              simp only [step6, Bool.or_eq_true, anyFin6_iff, Bool.and_eq_true] at hx
              rcases hx with hx1 | ⟨_, _, he⟩
              · exact hm' x hx1
              · exact vert_of_edge hmem he
          exact hsound 5 (fun x => x == m) (fun x hx => by
            have : x = m := beq_iff_eq.mp hx; subst this; exact hmf) j hcm
        have hr := (compMask_iff_reachable hmem hmf hjf).mp hcm
        have hjC : j ∈ compVertices g h C := by
          simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hjf, (SimpleGraph.ConnectedComponent.sound hr).symm.trans hmmk⟩
        have hle := Finset.min'_le (compVertices g h C) j hjC
        exact absurd hjm (not_lt.mpr hle)
      · exact Or.inl (not_lt.mp hjm)⟩
  let invFun : S → (GeneratorGraph.graph g h).ConnectedComponent := fun s =>
    have hsf : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {s.val} := by
      have hs := s.property
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, isMinRep, Bool.and_eq_true] at hs
      exact (wit_signedDivisorFace_singleton_iff hmem h s.val).mpr hs.1
    (GeneratorGraph.graph g h).connectedComponentMk ⟨s.val, hsf⟩
  have e : (GeneratorGraph.graph g h).ConnectedComponent ≃ S :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun C => by
        dsimp only [toFun, invFun]
        have hm := Finset.min'_mem (compVertices g h C) (hcomp_ne C)
        simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        obtain ⟨hmf, hmmk⟩ := hm
        exact hmmk
      right_inv := fun s => by
        apply Subtype.ext
        dsimp only [toFun, invFun]
        set C := invFun s
        have hsf : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {s.val} := by
          have hs := s.property
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, isMinRep, Bool.and_eq_true] at hs
          exact (wit_signedDivisorFace_singleton_iff hmem h s.val).mpr hs.1
        have hsC : s.val ∈ compVertices g h C := by
          simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hsf, rfl⟩
        apply le_antisymm
        · exact Finset.min'_le _ _ hsC
        · apply Finset.le_min'
          intro j hj
          simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          obtain ⟨hjf, hjmk⟩ := hj
          have hr : (GeneratorGraph.graph g h).Reachable ⟨s.val, hsf⟩ ⟨j, hjf⟩ :=
            SimpleGraph.ConnectedComponent.exact hjmk.symm
          have hcm := (compMask_iff_reachable hmem hsf hjf).mpr hr
          have hs := s.property
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, isMinRep, Bool.and_eq_true,
            allFin6_iff, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hs
          rcases hs.2 j with hge | hf
          · exact hge
          · rw [hcm] at hf; exact absurd hf (by decide) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem compCount_eq_one_of_large {g : Fin 6 → ℕ} {F δ half : ℕ} {i₀ : Fin 6} {bt : BTree}
    (hbnd : F + 1 + g i₀ ≤ 2048)
    (hchk : checkSixCS g F δ i₀ (memOfTree (F + 1) half bt) = true)
    {Gmax h : ℕ} (hGmax : ∀ i : Fin 6, g i ≤ Gmax) (hh : F + 1 + 2 * Gmax ≤ h) :
    compCount g h = 1 := by
  have hmem := memOfTree_iff_mem hbnd hchk
  have hge_mem : ∀ k, F + 1 ≤ k → memOfTree (F + 1) half bt k = true := fun k hk => by
    simp only [memOfTree, ite_eq_right_iff]; intro hlt; omega
  have hv : ∀ i : Fin 6, SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {i} := fun i => by
    have := hGmax i
    exact (wit_signedDivisorFace_singleton_iff hmem h i).mpr
      (by simp [hasVert, show g i ≤ h by omega, hge_mem (h - g i) (by omega)])
  have he : ∀ i j : Fin 6, i ≠ j →
      SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {i, j} := fun i j hij => by
    have := hGmax i; have := hGmax j
    exact (wit_signedDivisorFace_pair_iff hmem h hij).mpr
      (by simp [hasEdge, hij, show g i + g j ≤ h by omega, hge_mem (h - g i - g j) (by omega)])
  have hsub : Subsingleton (GeneratorGraph.graph g h).ConnectedComponent := by
    refine ⟨fun C₁ C₂ => ?_⟩
    obtain ⟨u, rfl⟩ := C₁.exists_rep
    obtain ⟨v, rfl⟩ := C₂.exists_rep
    apply SimpleGraph.ConnectedComponent.sound
    by_cases huv : u.val = v.val
    · have : u = v := Subtype.ext huv
      rw [this]
    · exact SimpleGraph.Adj.reachable ⟨fun hEq => huv (congrArg Subtype.val hEq), he u.val v.val huv⟩
  have hne : Nonempty (GeneratorGraph.graph g h).ConnectedComponent :=
    ⟨(GeneratorGraph.graph g h).connectedComponentMk ⟨0, hv 0⟩⟩
  exact Nat.card_unique

theorem sumRho_eq_sum (mem : ℕ → Bool) (g : Fin 6 → ℕ) {N : ℕ} (hN : N ≤ 1024) :
    sumRho mem g N = ∑ h ∈ Finset.range N, (compCountB mem g h - 1) := by
  unfold sumRho
  rw [sumPow2_eq_sum]
  have hmin : min N (0 + 2 ^ 10) = N := Nat.min_eq_left (by omega)
  rw [hmin, Nat.Ico_zero_eq_range]

theorem presentationNumber_eq_sumRho {g : Fin 6 → ℕ} {F δ half : ℕ} {i₀ : Fin 6} {bt : BTree}
    (hbnd : F + 1 + g i₀ ≤ 2048)
    (hchk : checkSixCS g F δ i₀ (memOfTree (F + 1) half bt) = true)
    {Gmax : ℕ} (hGmax : ∀ i : Fin 6, g i ≤ Gmax) (hN : F + 1 + 2 * Gmax ≤ 1024) :
    presentationNumber g = sumRho (memOfTree (F + 1) half bt) g (F + 1 + 2 * Gmax) := by
  have hS := sixConstantStep_of_check hbnd hchk
  have hmem := memOfTree_iff_mem hbnd hchk
  have hg := hS.gen_pos
  have hc := hS.hasConductor
  rw [rosales_presentation_formula_proved hg hc, sumRho_eq_sum _ _ hN]
  set N := F + 1 + 2 * Gmax
  have hsub : bettiFinset g hc ⊆ Finset.range N := by
    intro h hh
    rw [Finset.mem_range]
    by_contra hge
    have h1 := compCount_eq_one_of_large hbnd hchk hGmax (h := h) (by omega)
    have hb := (mem_bettiFinset_iff hg hc).mp hh
    have := hb.2
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [compCount_eq_compCountB hmem h]
  · intro h _ hnot
    have hnb : ¬ IsBetti g h := mt (mem_bettiFinset_iff hg hc).mpr hnot
    by_cases hh0 : h = 0
    · subst hh0
      rw [← compCount_eq_compCountB hmem 0]
      have h0 : compCount g 0 = 0 := by
        rw [compCount_eq_compCountB hmem 0]
        unfold compCountB countFin6 isMinRep hasVert
        have hpos := hg
        simp [show ¬ g 0 ≤ 0 by have := hpos 0; omega,
              show ¬ g 1 ≤ 0 by have := hpos 1; omega,
              show ¬ g 2 ≤ 0 by have := hpos 2; omega,
              show ¬ g 3 ≤ 0 by have := hpos 3; omega,
              show ¬ g 4 ≤ 0 by have := hpos 4; omega,
              show ¬ g 5 ≤ 0 by have := hpos 5; omega]
      omega
    · rw [← compCount_eq_compCountB hmem h]
      have hlt : compCount g h < 2 := by
        by_contra hge2
        exact hnb ⟨by omega, by omega⟩
      omega

/-! ### Compressed binary tree certificates for the four explicit witnesses -/

private def treeM3 : BTree := (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n .t .f) .f) .f) .f) .f) .f) (.n (.n .f (.n (.n (.n (.n .t .f) .f) .f) .f)) (.n (.n .f (.n .f (.n .f (.n .f .t)))) (.n (.n (.n (.n .t .f) .f) .f) .f)))) (.n (.n (.n (.n .f (.n .f (.n (.n .t .f) (.n .f .t)))) .f) (.n (.n (.n (.n (.n .t .f) .f) .f) (.n (.n .f (.n .f .t)) .f)) (.n .f (.n .f (.n .f (.n .f .t)))))) (.n (.n (.n (.n (.n (.n .t .f) .f) .f) .f) (.n .f (.n .f (.n (.n .t .f) .t)))) (.n (.n (.n (.n (.n .t .f) .f) .f) .f) (.n (.n (.n (.n .t .f) .f) .f) (.n (.n .f (.n .f .t)) (.n (.n .t .f) .t))))))) (.n (.n (.n (.n (.n .f (.n .f (.n .f (.n .f .t)))) (.n (.n (.n (.n .t .f) .f) .f) (.n (.n (.n .t .f) .t) (.n .f (.n .t .f))))) (.n (.n .f (.n .f (.n (.n .t .f) .t))) (.n (.n (.n (.n .t .f) .f) (.n .f (.n .f .t))) (.n (.n .f (.n .t .f)) .f)))) (.n (.n (.n (.n (.n (.n .t .f) .f) .f) (.n (.n .f (.n .f .t)) .t)) (.n (.n (.n (.n .t .f) .f) (.n .f (.n .t .f))) (.n .f (.n .f (.n .f .t))))) (.n (.n (.n (.n (.n .t .f) .f) .f) (.n (.n (.n .t .f) .t) .t)) (.n .f (.n .f (.n (.n .t .f) .t)))))) (.n (.n (.n (.n (.n (.n (.n .t .f) .f) (.n .f (.n .f .t))) (.n .t (.n (.n .f .t) (.n .t .f)))) (.n (.n (.n (.n .t .f) .f) .f) (.n (.n .f (.n .f .t)) .t))) (.n (.n (.n (.n (.n .t .f) .f) (.n (.n .t .f) .t)) (.n (.n (.n .f .t) (.n .t .f)) (.n (.n .f .t) (.n .f .t)))) (.n (.n (.n (.n .t .f) .f) .f) (.n (.n (.n .t .f) .t) .t)))) (.n (.n (.n (.n (.n (.n .t .f) (.n .f .t)) (.n (.n .f .t) (.n .t .f))) (.n (.n (.n .f .t) .f) (.n (.n .t .f) .t))) (.n (.n (.n (.n .t .f) .f) (.n .f (.n .f .t))) .t)) (.n (.n (.n (.n (.n .t .f) (.n .t .f)) (.n (.n .f .t) .f)) (.n (.n .f (.n .f .t)) .t)) (.n (.n (.n (.n .t .f) .f) (.n (.n .t .f) .t)) .t)))))) (.n (.n (.n (.n (.n (.n (.n (.n .t .f) .f) (.n (.n (.n .t .f) .t) .t)) (.n (.n (.n (.n .t .f) (.n .f .t)) .t) (.n (.n .t (.n .t .f)) .t))) (.n (.n (.n (.n (.n .t .f) .f) (.n .f (.n .f .t))) .t) (.n (.n (.n (.n .t .f) .t) (.n .t (.n .t .f))) (.n (.n .t (.n .f .t)) .t)))) (.n (.n (.n (.n (.n (.n .t .f) .f) (.n (.n .t .f) .t)) .t) (.n (.n (.n .t (.n .t .f)) (.n .t .f)) (.n (.n (.n .t .f) .t) .t))) (.n (.n (.n (.n (.n .t .f) (.n .f .t)) .t) .t) (.n (.n (.n .t .f) (.n (.n .t .f) (.n .f .t))) .t)))) (.n (.n (.n (.n (.n (.n (.n .t .f) .t) .t) .t) (.n (.n (.n (.n .t .f) .f) (.n (.n .t .f) .t)) .t)) (.n .t (.n (.n (.n (.n .t .f) (.n .f .t)) .t) .t))) (.n (.n (.n (.n .t (.n .t (.n .f .t))) .t) (.n (.n (.n (.n .t .f) .t) .t) .t)) (.n (.n (.n (.n .t (.n .f .t)) (.n (.n .t .f) .t)) .t) .t)))) (.n (.n (.n (.n (.n (.n (.n (.n .t .f) (.n .f .t)) .t) .t) .t) (.n (.n (.n (.n (.n .t .f) .t) .t) .t) .t)) (.n .t (.n .t (.n (.n (.n (.n .t .f) .t) .t) .t)))) .t)))

private def treeBA : BTree := (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n .t .f) .f) .f) .f) .f) .f) (.n (.n (.n (.n (.n (.n .t .f) .f) .f) (.n .f (.n (.n .f .t) .f))) .f) (.n .f (.n (.n (.n (.n .t .f) .f) .f) (.n .f (.n (.n .f .t) .f)))))) (.n (.n (.n (.n (.n (.n (.n .t .f) .f) (.n (.n .t .f) .f)) (.n .f (.n (.n .f .t) .f))) (.n (.n (.n (.n .f .t) .f) .f) (.n (.n .f (.n .t .f)) .f))) (.n .f (.n (.n (.n (.n .t .f) .f) .f) (.n .f (.n (.n .f .t) .f))))) (.n (.n (.n (.n (.n (.n .t .f) .f) (.n (.n .t .f) .f)) (.n (.n .f (.n .t .f)) (.n (.n .f .t) .f))) (.n (.n (.n (.n .f .t) .f) .f) (.n (.n .f (.n .t .f)) (.n .f (.n .t .f))))) (.n (.n (.n (.n (.n .t .f) .f) (.n .f (.n .f .t))) (.n .f (.n (.n .f .t) .f))) (.n (.n (.n (.n .t .f) .f) (.n (.n .t .f) .f)) (.n (.n .f (.n .t .f)) (.n (.n .f .t) .f))))))) (.n (.n (.n (.n (.n (.n (.n .t .f) (.n (.n .t .f) .f)) (.n (.n (.n .t .f) (.n .t .f)) (.n (.n .f .t) (.n .t .f)))) (.n (.n (.n (.n .f .t) .f) (.n (.n .f .t) (.n .f .t))) (.n (.n .f (.n .t .f)) (.n .f (.n .t .f))))) (.n (.n (.n (.n (.n .t .f) (.n .t .f)) (.n .f (.n .f .t))) (.n (.n .f (.n .f .t)) (.n (.n .f .t) .f))) (.n (.n (.n (.n .t .f) .f) (.n (.n .t .f) .f)) (.n (.n .f (.n .t .f)) (.n (.n .f .t) .f))))) (.n (.n (.n (.n (.n .t .f) (.n (.n .t .f) (.n .f .t))) (.n (.n (.n .t .f) (.n .t .f)) (.n (.n .f .t) (.n .t .f)))) (.n (.n (.n .t .f) (.n (.n .f .t) (.n .f .t))) (.n (.n .f .t) (.n (.n .f .t) (.n .t .f))))) (.n (.n (.n (.n (.n .t .f) (.n .t .f)) (.n (.n .t .f) (.n .f .t))) (.n (.n .f .t) (.n (.n .f .t) (.n .f .t)))) (.n (.n (.n .t .f) (.n (.n .t .f) (.n .f .t))) (.n (.n (.n .t .f) (.n .t .f)) (.n (.n .f .t) (.n .t .f))))))) (.n (.n (.n (.n (.n (.n .t .f) (.n .t (.n .f .t))) (.n (.n (.n .t .f) .t) (.n .t (.n .t .f)))) (.n (.n (.n .t (.n .t .f)) (.n .t (.n .f .t))) (.n (.n (.n .f .t) .t) (.n (.n .f .t) .t)))) (.n (.n (.n (.n (.n .t .f) (.n .t .f)) (.n (.n .t .f) .t)) (.n (.n (.n .t .f) .t) (.n (.n .f .t) (.n .f .t)))) (.n (.n (.n .t (.n .f .t)) (.n (.n .t .f) (.n .f .t))) (.n (.n (.n .t .f) (.n .t .f)) (.n .t (.n .t .f)))))) (.n (.n (.n (.n (.n .t .f) (.n .t (.n .f .t))) (.n (.n (.n .t .f) .t) (.n .t (.n .t .f)))) (.n (.n (.n .t (.n .t .f)) (.n .t (.n .f .t))) (.n .t (.n (.n .f .t) .t)))) (.n (.n (.n (.n .t (.n .t .f)) (.n (.n .t .f) .t)) (.n (.n (.n .t .f) .t) .t)) (.n (.n (.n .t (.n .f .t)) (.n .t (.n .f .t))) (.n (.n (.n .t .f) .t) (.n .t (.n .t .f))))))))) (.n (.n (.n (.n (.n (.n (.n (.n .t (.n .t .f)) (.n .t (.n .f .t))) .t) (.n (.n (.n .t (.n .t .f)) .t) .t)) (.n (.n .t (.n (.n (.n .t .f) .t) .t)) (.n (.n (.n .t (.n .f .t)) (.n .t (.n .f .t))) (.n .t (.n .t (.n .t .f)))))) (.n (.n (.n (.n (.n .t (.n .t .f)) (.n .t (.n .f .t))) .t) (.n (.n (.n .t (.n .t .f)) .t) .t)) (.n .t (.n (.n .t (.n .t (.n .f .t))) .t)))) (.n (.n (.n (.n (.n (.n .t (.n .t .f)) .t) .t) .t) .t) (.n (.n (.n (.n (.n .t (.n .t .f)) .t) .t) .t) .t))) .t))

private def treeBB : BTree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .t .f) .f) .f) .f) (.n .f (.n (.n (.n .t .f) .f) .f))) (.n (.n .f (.n (.n (.n .t .f) .f) .f)) (.n (.n (.n (.n .t .f) .f) .f) (.n .f (.n .f (.n .f .t)))))) (.n (.n (.n (.n (.n (.n .t .f) .f) .f) (.n (.n (.n .t .f) .f) (.n .f (.n .f .t)))) (.n (.n (.n (.n .t .f) .f) (.n .f (.n .f .t))) (.n (.n (.n .t .f) .f) .f))) (.n (.n (.n (.n (.n .t .f) .f) (.n .f (.n .f .t))) (.n (.n (.n .t .f) .f) (.n .f (.n .f .t)))) (.n (.n (.n (.n .t .f) (.n .t .f)) (.n .f (.n .f .t))) (.n (.n (.n .t .f) .f) (.n .f .t)))))) (.n (.n (.n (.n (.n (.n (.n .t .f) .f) (.n .f (.n .f .t))) (.n (.n (.n .t .f) (.n .t .f)) (.n .f .t))) (.n (.n (.n (.n .t .f) .f) (.n .f .t)) (.n (.n .t (.n .t .f)) (.n .f .t)))) (.n (.n (.n (.n (.n .t .f) (.n .t .f)) (.n .f .t)) (.n (.n (.n .t .f) .f) (.n .f .t))) (.n (.n (.n .t (.n .t .f)) (.n .f .t)) (.n (.n (.n .t .f) (.n .t .f)) (.n (.n .f .t) .t))))) (.n (.n (.n (.n (.n .t (.n .t .f)) (.n .f .t)) (.n (.n .t (.n .t .f)) (.n (.n .f .t) .t))) (.n (.n (.n (.n .t .f) (.n .t .f)) (.n (.n .f .t) .t)) (.n (.n .t (.n .t .f)) (.n (.n .f .t) .t)))) (.n (.n (.n (.n .t (.n .t .f)) .t) (.n (.n .t (.n .t .f)) (.n (.n .f .t) .t))) (.n (.n (.n .t (.n .t .f)) (.n (.n .f .t) .t)) (.n (.n .t (.n .t .f)) .t)))))) (.n (.n (.n (.n (.n (.n (.n .t (.n .t .f)) (.n (.n .f .t) .t)) .t) (.n (.n (.n .t (.n .t .f)) .t) (.n (.n .t (.n .t .f)) .t))) (.n (.n .t (.n (.n .t (.n .t .f)) .t)) .t)) (.n (.n (.n (.n (.n .t (.n .t .f)) .t) .t) .t) .t)) .t))

private def treeAA : BTree := (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n .t .f) .f) .f) .f) .f) .f) (.n (.n .f (.n (.n (.n (.n .t .f) .f) .f) (.n (.n (.n .t .f) (.n .f .t)) .f))) (.n (.n (.n (.n .f (.n .f .t)) (.n (.n .t .f) .f)) (.n .f (.n .f (.n .f .t)))) .f))) (.n (.n .f (.n (.n (.n (.n (.n .t .f) .f) .f) (.n (.n (.n .t .f) (.n .f .t)) .f)) (.n (.n (.n (.n .t .f) (.n .f .t)) (.n (.n .t .f) (.n .t .f))) (.n (.n .f (.n .f .t)) (.n (.n .t .f) .t))))) (.n (.n (.n (.n .f (.n .f .t)) (.n (.n (.n .t .f) (.n .t .f)) .f)) (.n (.n (.n .f .t) .f) (.n .f (.n .f (.n .t .f))))) (.n .f (.n (.n (.n (.n .t .f) .f) .f) (.n (.n (.n .t .f) (.n .f .t)) .f)))))) (.n (.n (.n (.n (.n (.n (.n (.n .t .f) (.n .f .t)) (.n (.n .t .f) (.n .t .f))) (.n (.n (.n .t .f) (.n .f .t)) (.n (.n .t .f) .t))) (.n (.n (.n (.n .f .t) (.n .f .t)) (.n (.n .t .f) .t)) (.n (.n .t (.n .t .f)) (.n .f .t)))) (.n (.n (.n .t (.n (.n .f .t) .f)) (.n (.n (.n .f .t) .t) (.n .t (.n .t .f)))) (.n (.n .f (.n (.n .f .t) .t)) (.n (.n (.n .f .t) .f) .f)))) (.n (.n (.n (.n (.n .t (.n .t .f)) .f) (.n (.n (.n .t .f) (.n .f .t)) (.n (.n .f .t) .f))) (.n (.n (.n (.n .t .f) (.n .f .t)) (.n (.n .t .f) (.n .t .f))) (.n (.n (.n .t .f) (.n .f .t)) (.n (.n .t .f) .t)))) (.n (.n (.n (.n .t (.n .f .t)) (.n (.n .t .f) .t)) (.n .t (.n (.n .t .f) .t))) (.n .t (.n .t (.n .t (.n .t .f))))))) (.n (.n (.n (.n .t (.n (.n .t .f) .t)) (.n (.n (.n .t (.n .t .f)) (.n (.n .t .f) .f)) (.n .t (.n .t .f)))) (.n (.n (.n (.n (.n .t .f) (.n .f .t)) (.n .t (.n .t .f))) (.n (.n (.n .t .f) (.n .f .t)) (.n (.n .t .f) .t))) (.n (.n (.n .t (.n .f .t)) (.n (.n .t .f) .t)) (.n .t (.n (.n .t .f) .t))))) (.n .t (.n (.n .t (.n .t (.n .t (.n .f .t)))) (.n .t (.n (.n (.n .t .f) (.n .f .t)) .t))))))) (.n (.n (.n (.n (.n (.n (.n (.n .t (.n .f .t)) (.n (.n .t .f) .t)) (.n .t (.n (.n .t .f) .t))) .t) .t) (.n (.n .t (.n .t (.n .t (.n (.n .t .f) .t)))) .t)) .t) .t))

private def treeM3Zero : BTree := (.n (.n (.n (.n .t .f) .f) (.n .f (.n .f .t))) (.n .t (.n (.n .t .f) .t)))

private def treeAB : BTree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .t .f) .f) .f) .f) .f) (.n .f (.n .f (.n (.n (.n .f .t) .f) .f)))) (.n (.n (.n (.n (.n (.n .t .f) .f) .f) (.n (.n (.n .f .t) .f) (.n (.n .f .t) .f))) (.n (.n (.n (.n .t .f) .f) (.n (.n .t .f) .f)) .f)) (.n .f (.n (.n (.n .f (.n .t .f)) .f) (.n (.n (.n .f .t) .f) .f))))) (.n (.n (.n (.n (.n (.n (.n .t .f) (.n .t .f)) (.n .f (.n .t .f))) (.n (.n (.n .f .t) .f) (.n (.n .f .t) .f))) (.n (.n (.n (.n .t .f) (.n .t .f)) (.n (.n .t .f) (.n .t .f))) (.n (.n (.n .f .t) (.n .t .f)) (.n (.n .f .t) .f)))) (.n (.n (.n (.n .t .f) (.n (.n .t .f) .f)) (.n (.n (.n .t .f) (.n .f .t)) .f)) (.n (.n (.n .f (.n .t .f)) .f) (.n (.n (.n .f .t) (.n .f .t)) (.n .f (.n .f .t)))))) (.n (.n (.n (.n (.n (.n .t .f) (.n .t .f)) (.n .f (.n .t .f))) (.n (.n (.n .f .t) (.n .f .t)) (.n (.n .f .t) (.n .f .t)))) (.n (.n (.n (.n .t .f) .t) (.n (.n .t .f) (.n .t .f))) (.n (.n (.n .f .t) .t) (.n (.n .f .t) (.n .f .t))))) (.n (.n (.n .t (.n (.n .t .f) .t)) (.n .t (.n (.n .f .t) (.n .t .f)))) (.n (.n (.n .t (.n .t .f)) (.n .t .f)) (.n (.n .t (.n .f .t)) (.n (.n .t .f) (.n .f .t)))))))) (.n (.n (.n (.n (.n (.n (.n (.n .t .f) (.n .t .f)) (.n (.n .t .f) (.n .t .f))) (.n (.n .t (.n .f .t)) (.n .t (.n .f .t)))) (.n (.n (.n (.n .t .f) .t) (.n (.n .t .f) (.n .t .f))) (.n .t (.n .t (.n .f .t))))) (.n (.n (.n .t (.n (.n .t .f) .t)) .t) .t)) (.n (.n (.n (.n (.n .t (.n .t .f)) (.n .t (.n .t .f))) (.n (.n .t (.n .f .t)) (.n .t (.n .f .t)))) (.n (.n .t (.n .t (.n .t .f))) (.n .t (.n .t (.n .f .t))))) .t)) (.n (.n (.n .t (.n (.n .t (.n .t (.n .t .f))) .t)) .t) .t)))

private def memM3Zero : ℕ → Bool := memOfTree 14 8 treeM3Zero
private def memM3 : ℕ → Bool := memOfTree 882 512 treeM3
private def memBA : ℕ → Bool := memOfTree 708 512 treeBA
private def memAB : ℕ → Bool := memOfTree 408 256 treeAB
private def memBB : ℕ → Bool := memOfTree 324 256 treeBB
private def memAA : ℕ → Bool := memOfTree 606 512 treeAA

private theorem checkM3Zero : checkSixCS gWitnessM3Zero 13 1 0 memM3Zero = true := by decide
private theorem checkM3 : checkSixCS gWitnessM3 881 31 2 memM3 = true := by decide
private theorem checkBA : checkSixCS gWitnessBA 707 13 4 memBA = true := by decide
private theorem checkAB : checkSixCS gWitnessAB 407 7 0 memAB = true := by decide
private theorem checkBB : checkSixCS gWitnessBB 323 39 4 memBB = true := by decide
private theorem checkAA : checkSixCS gWitnessAA 605 11 0 memAA = true := by decide

/-! ### Witness 0: `M₃(H) = 0` (`⟨7, 8, 9, 10, 11, 12⟩`, `δ = 1, F = 13`) -/

private theorem checkB123_M3Zero :
    allBelow 39 (fun h => !isB123B memM3Zero gWitnessM3Zero h) = true := by
  decide

theorem witness_5_2_m3_eq_0_proved :
    SixConstantStep (AddSubmonoid.closure (Set.range gWitnessM3Zero)) gWitnessM3Zero 13 1 ∧
    B123 gWitnessM3Zero = ∅ ∧
    M3 gWitnessM3Zero = 0 := by
  have hbnd : 13 + 1 + gWitnessM3Zero 0 ≤ 2048 := by decide
  have hS := sixConstantStep_of_check hbnd checkM3Zero
  have hmem := memOfTree_iff_mem hbnd checkM3Zero
  have hB123 : B123 gWitnessM3Zero = ∅ := by
    ext h
    rw [mem_B123_iff hmem h]
    simp only [Set.mem_empty_iff_false, iff_false]
    by_cases hlt : h < 39
    · have hc := (allBelow_iff (by omega : 39 ≤ 2048) _).mp checkB123_M3Zero h hlt
      simpa [memM3Zero] using hc
    · intro hm
      have h1 := compCount_eq_one_of_large hbnd checkM3Zero (Gmax := 12) (h := h)
        (by intro i; fin_cases i <;> decide) (by omega)
      have hb : h ∈ B123 gWitnessM3Zero := (mem_B123_iff hmem h).mpr hm
      have hc3 : compCount gWitnessM3Zero h = 3 := by
        rw [← compPartition_card_eq_compCount, hb]; decide
      omega
  refine ⟨hS, hB123, ?_⟩
  unfold M3
  rw [hB123, Set.ncard_empty]

/-! ### Witness 1: `M₃(H) = 3` (`⟨112, 143, 80, 111, 140, 171⟩`, `δ = 31, F = 881`) -/

private theorem checkB123_M3 :
    allBelow 1224 (fun h => isB123B memM3 gWitnessM3 h == (h == 591 || h == 622 || h == 653)) = true := by
  decide

theorem witness_5_2_m3_eq_3_proved :
    SixConstantStep (AddSubmonoid.closure (Set.range gWitnessM3)) gWitnessM3 881 31 ∧
    B123 gWitnessM3 = ({591, 622, 653} : Set ℕ) ∧
    M3 gWitnessM3 = 3 := by
  have hbnd : 881 + 1 + gWitnessM3 2 ≤ 2048 := by decide
  have hS := sixConstantStep_of_check hbnd checkM3
  have hmem := memOfTree_iff_mem hbnd checkM3
  have hB123 : B123 gWitnessM3 = ({591, 622, 653} : Set ℕ) := by
    ext h
    rw [mem_B123_iff hmem h]
    change isB123B memM3 gWitnessM3 h = true ↔ h ∈ ({591, 622, 653} : Set ℕ)
    by_cases hlt : h < 1224
    · have hc := (allBelow_iff (by omega : 1224 ≤ 2048) _).mp checkB123_M3 h hlt
      simp only [beq_iff_eq] at hc
      rw [hc]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Bool.or_eq_true, beq_iff_eq]
      tauto
    · have h1 := compCount_eq_one_of_large hbnd checkM3 (Gmax := 171) (h := h)
        (by intro i; fin_cases i <;> decide) (by omega)
      have hnot : h ∉ B123 gWitnessM3 := by
        intro hb
        have hc3 : compCount gWitnessM3 h = 3 := by
          rw [← compPartition_card_eq_compCount, hb]
          decide
        omega
      have hf : isB123B memM3 gWitnessM3 h = false := by
        cases hm : isB123B memM3 gWitnessM3 h
        · rfl
        · exact absurd ((mem_B123_iff hmem h).mpr hm) hnot
      simp only [hf, Bool.false_eq_true, Set.mem_insert_iff, Set.mem_singleton_iff, false_iff]
      omega
  refine ⟨hS, hB123, ?_⟩
  unfold M3
  rw [hB123]
  have hfin : ({591, 622, 653} : Set ℕ) = ↑({591, 622, 653} : Finset ℕ) := by simp
  rw [hfin, Set.ncard_coe_finset]
  decide

/-! ### Witness 2: length-3 `BA` walk (`⟨112, 125, 132, 145, 64, 77⟩`, `δ = 13, F = 707`) -/

theorem witness_6_4_ba_len_3_proved :
    SixConstantStep (AddSubmonoid.closure (Set.range gWitnessBA)) gWitnessBA 707 13 ∧
    IsMaximalWalk (B0145 gWitnessBA) 13 461 3 ∧
    lowerStopType (AddSubmonoid.closure (Set.range gWitnessBA)) gWitnessBA 13 461 0 2 = StopType.B ∧
    upperStopType (AddSubmonoid.closure (Set.range gWitnessBA)) gWitnessBA 13 461 3 0 2 = StopType.A := by
  have hbnd : 707 + 1 + gWitnessBA 4 ≤ 2048 := by decide
  have hS := sixConstantStep_of_check hbnd checkBA
  have hmem := memOfTree_iff_mem hbnd checkBA
  have hint := intMem_iff_memOfTree hbnd checkBA
  have hwalk : IsMaximalWalk (B0145 gWitnessBA) 13 461 3 := by
    refine ⟨⟨by omega, fun r hr => ?_⟩, ?_, ?_⟩
    · rw [mem_B0145_iff hmem]
      rcases r with _ | _ | _ | _ <;> first | decide | omega
    · intro h₀ hh₀
      have : h₀ = 448 := by omega
      subst this
      rw [mem_B0145_iff hmem]
      decide
    · rw [mem_B0145_iff hmem]
      decide
  have hloA : ¬ IsLowerStopA (AddSubmonoid.closure (Set.range gWitnessBA)) gWitnessBA 13 461 1 := by
    unfold IsLowerStopA
    rw [hint]
    decide
  have hloC : ¬ IsLowerStopC (AddSubmonoid.closure (Set.range gWitnessBA)) gWitnessBA 13 461 0 2 1 := by
    rintro ⟨_, u, hu, v, hv, hm⟩
    rw [hint] at hm
    fin_cases u <;> fin_cases v <;> simp_all [matchedPair, matchedPairK] <;>
      exact absurd hm (by decide)
  have hhiA : IsUpperStopA (AddSubmonoid.closure (Set.range gWitnessBA)) gWitnessBA 13 461 3 1 := by
    unfold IsUpperStopA
    rw [hint]
    decide
  refine ⟨hS, hwalk, ?_, ?_⟩
  · unfold lowerStopType
    have habs : absentPair 0 2 = 1 := by decide
    rw [habs]; simp [hloA, hloC]
  · unfold upperStopType
    have habs : absentPair 0 2 = 1 := by decide
    rw [habs]; simp [hhiA]

/-! ### Witness 2b: length-3 `AB` walk and `ρ(H) = 20` (`⟨57, 64, 77, 84, 73, 80⟩`, `δ = 7, F = 407`) -/

private theorem checkRho_AB : sumRho memAB gWitnessAB 577 = 20 := by decide

theorem witness_6_4_ab_len_3_proved :
    SixConstantStep (AddSubmonoid.closure (Set.range gWitnessAB)) gWitnessAB 407 7 ∧
    presentationNumber gWitnessAB = 20 ∧
    IsMaximalWalk (B0145 gWitnessAB) 7 299 3 ∧
    lowerStopType (AddSubmonoid.closure (Set.range gWitnessAB)) gWitnessAB 7 299 0 2 = StopType.A ∧
    upperStopType (AddSubmonoid.closure (Set.range gWitnessAB)) gWitnessAB 7 299 3 0 2 = StopType.B := by
  have hbnd : 407 + 1 + gWitnessAB 0 ≤ 2048 := by decide
  have hS := sixConstantStep_of_check hbnd checkAB
  have hmem := memOfTree_iff_mem hbnd checkAB
  have hint := intMem_iff_memOfTree hbnd checkAB
  have hrho : presentationNumber gWitnessAB = 20 := by
    have hEq := presentationNumber_eq_sumRho hbnd checkAB (Gmax := 84)
      (by intro i; fin_cases i <;> decide) (by omega)
    exact hEq.trans checkRho_AB
  have hwalk : IsMaximalWalk (B0145 gWitnessAB) 7 299 3 := by
    refine ⟨⟨by omega, fun r hr => ?_⟩, ?_, ?_⟩
    · rw [mem_B0145_iff hmem]
      rcases r with _ | _ | _ | _ <;> first | decide | omega
    · intro h₀ hh₀
      have : h₀ = 292 := by omega
      subst this
      rw [mem_B0145_iff hmem]
      decide
    · rw [mem_B0145_iff hmem]
      decide
  have hloA : IsLowerStopA (AddSubmonoid.closure (Set.range gWitnessAB)) gWitnessAB 7 299 1 := by
    unfold IsLowerStopA
    rw [hint]
    decide
  have hhiA : ¬ IsUpperStopA (AddSubmonoid.closure (Set.range gWitnessAB)) gWitnessAB 7 299 3 1 := by
    unfold IsUpperStopA
    rw [hint]
    decide
  have hhiC : ¬ IsUpperStopC (AddSubmonoid.closure (Set.range gWitnessAB)) gWitnessAB 7 299 3 0 2 1 := by
    rintro ⟨_, u, hu, v, hv, hm⟩
    rw [hint] at hm
    fin_cases u <;> fin_cases v <;> simp_all [matchedPair, matchedPairK] <;>
      exact absurd hm (by decide)
  refine ⟨hS, hrho, hwalk, ?_, ?_⟩
  · unfold lowerStopType
    have habs : absentPair 0 2 = 1 := by decide
    rw [habs]; simp [hloA]
  · unfold upperStopType
    have habs : absentPair 0 2 = 1 := by decide
    rw [habs]; simp [hhiA, hhiC]

/-! ### Witness 3: length-2 `BB` walk (`⟨40, 79, 114, 153, 24, 63⟩`, `δ = 39, F = 323`) -/

theorem witness_6_5_bb_len_2_proved :
    SixConstantStep (AddSubmonoid.closure (Set.range gWitnessBB)) gWitnessBB 323 39 ∧
    IsMaximalWalk (B0145 gWitnessBB) 39 159 2 ∧
    lowerStopType (AddSubmonoid.closure (Set.range gWitnessBB)) gWitnessBB 39 159 0 2 = StopType.B ∧
    upperStopType (AddSubmonoid.closure (Set.range gWitnessBB)) gWitnessBB 39 159 2 0 2 = StopType.B := by
  have hbnd : 323 + 1 + gWitnessBB 4 ≤ 2048 := by decide
  have hS := sixConstantStep_of_check hbnd checkBB
  have hmem := memOfTree_iff_mem hbnd checkBB
  have hint := intMem_iff_memOfTree hbnd checkBB
  have hwalk : IsMaximalWalk (B0145 gWitnessBB) 39 159 2 := by
    refine ⟨⟨by omega, fun r hr => ?_⟩, ?_, ?_⟩
    · rw [mem_B0145_iff hmem]
      rcases r with _ | _ | _ <;> first | decide | omega
    · intro h₀ hh₀
      have : h₀ = 120 := by omega
      subst this
      rw [mem_B0145_iff hmem]
      decide
    · rw [mem_B0145_iff hmem]
      decide
  have hloA : ¬ IsLowerStopA (AddSubmonoid.closure (Set.range gWitnessBB)) gWitnessBB 39 159 1 := by
    unfold IsLowerStopA; rw [hint]; decide
  have hloC : ¬ IsLowerStopC (AddSubmonoid.closure (Set.range gWitnessBB)) gWitnessBB 39 159 0 2 1 := by
    rintro ⟨_, u, hu, v, hv, hm⟩
    rw [hint] at hm
    fin_cases u <;> fin_cases v <;> simp_all [matchedPair, matchedPairK] <;>
      exact absurd hm (by decide)
  have hhiA : ¬ IsUpperStopA (AddSubmonoid.closure (Set.range gWitnessBB)) gWitnessBB 39 159 2 1 := by
    unfold IsUpperStopA; rw [hint]; decide
  have hhiC : ¬ IsUpperStopC (AddSubmonoid.closure (Set.range gWitnessBB)) gWitnessBB 39 159 2 0 2 1 := by
    rintro ⟨_, u, hu, v, hv, hm⟩
    rw [hint] at hm
    fin_cases u <;> fin_cases v <;> simp_all [matchedPair, matchedPairK] <;>
      exact absurd hm (by decide)
  refine ⟨hS, hwalk, ?_, ?_⟩
  · unfold lowerStopType
    have habs : absentPair 0 2 = 1 := by decide
    rw [habs]; simp [hloA, hloC]
  · unfold upperStopType
    have habs : absentPair 0 2 = 1 := by decide
    rw [habs]; simp [hhiA, hhiC]

/-! ### Witness 4: length-3 `AA` walk and `ρ(H) = 22` (`⟨80, 91, 88, 99, 100, 111⟩`, `δ = 11, F = 605`) -/

private theorem checkRho_AA : sumRho memAA gWitnessAA 828 = 22 := by decide

theorem witness_7_7_aa_len_3_rho_22_proved :
    SixConstantStep (AddSubmonoid.closure (Set.range gWitnessAA)) gWitnessAA 605 11 ∧
    presentationNumber gWitnessAA = 22 ∧
    IsMaximalWalk (B0145 gWitnessAA) 11 411 3 ∧
    lowerStopType (AddSubmonoid.closure (Set.range gWitnessAA)) gWitnessAA 11 411 0 2 = StopType.A ∧
    upperStopType (AddSubmonoid.closure (Set.range gWitnessAA)) gWitnessAA 11 411 3 0 2 = StopType.A := by
  have hbnd : 605 + 1 + gWitnessAA 0 ≤ 2048 := by decide
  have hS := sixConstantStep_of_check hbnd checkAA
  have hmem := memOfTree_iff_mem hbnd checkAA
  have hint := intMem_iff_memOfTree hbnd checkAA
  have hrho : presentationNumber gWitnessAA = 22 := by
    have hEq := presentationNumber_eq_sumRho hbnd checkAA (Gmax := 111)
      (by intro i; fin_cases i <;> decide) (by omega)
    exact hEq.trans checkRho_AA
  have hwalk : IsMaximalWalk (B0145 gWitnessAA) 11 411 3 := by
    refine ⟨⟨by omega, fun r hr => ?_⟩, ?_, ?_⟩
    · rw [mem_B0145_iff hmem]
      rcases r with _ | _ | _ | _ <;> first | decide | omega
    · intro h₀ hh₀
      have : h₀ = 400 := by omega
      subst this
      rw [mem_B0145_iff hmem]
      decide
    · rw [mem_B0145_iff hmem]
      decide
  have hloA : IsLowerStopA (AddSubmonoid.closure (Set.range gWitnessAA)) gWitnessAA 11 411 1 := by
    unfold IsLowerStopA; rw [hint]; decide
  have hhiA : IsUpperStopA (AddSubmonoid.closure (Set.range gWitnessAA)) gWitnessAA 11 411 3 1 := by
    unfold IsUpperStopA; rw [hint]; decide
  refine ⟨hS, hrho, hwalk, ?_, ?_⟩
  · unfold lowerStopType
    have habs : absentPair 0 2 = 1 := by decide
    rw [habs]; simp [hloA]
  · unfold upperStopType
    have habs : absentPair 0 2 = 1 := by decide
    rw [habs]; simp [hhiA]

end BresinskyB.Proofs
