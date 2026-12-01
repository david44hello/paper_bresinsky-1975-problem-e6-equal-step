/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import BresinskyB.Proofs.Sec7_AA_Setup
import all Bresinsky.GeneratorGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Section 7 (Part 2): Pair-Swap Symmetry and Boundary Saturation (Lemma 7.6)
-/

@[expose] public section

namespace BresinskyB.Proofs.Sec7

open Bresinsky BresinskyB BresinskyB.Proofs BresinskyB.Proofs.Sec6

/-- Mirror of Lemma 7.1(3) for DN `u'`-exceeding corners `Qstar ∈ Z_DN(F + δ)` with `β₁ + D.p' < Qstar 0`,
and `{0,1} ↔ {4,5}` symmetry helper for `AAWalkData`. -/
abbrev gSwap02 (g : Fin 6 → ℕ) : Fin 6 → ℕ :=
  g ∘ symPerm (Equiv.swap (0 : Fin 3) 2) false

theorem gSwap02_0 (g : Fin 6 → ℕ) : gSwap02 g 0 = g 4 := by simp [gSwap02, symPerm, Equiv.swap_apply_def]
theorem gSwap02_1 (g : Fin 6 → ℕ) : gSwap02 g 1 = g 5 := by simp [gSwap02, symPerm, Equiv.swap_apply_def]
theorem gSwap02_2 (g : Fin 6 → ℕ) : gSwap02 g 2 = g 2 := by simp [gSwap02, symPerm, Equiv.swap_apply_def]
theorem gSwap02_3 (g : Fin 6 → ℕ) : gSwap02 g 3 = g 3 := by simp [gSwap02, symPerm, Equiv.swap_apply_def]
theorem gSwap02_4 (g : Fin 6 → ℕ) : gSwap02 g 4 = g 0 := by simp [gSwap02, symPerm, Equiv.swap_apply_def]
theorem gSwap02_5 (g : Fin 6 → ℕ) : gSwap02 g 5 = g 1 := by simp [gSwap02, symPerm, Equiv.swap_apply_def]

theorem gSwap02_invol (g : Fin 6 → ℕ) : gSwap02 (gSwap02 g) = g := by
  funext i; fin_cases i <;> simp [gSwap02, symPerm, Equiv.swap_apply_def]

theorem sixConstantStep_swap02 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) : SixConstantStep H (gSwap02 g) F δ := by
  let τ := symPerm (Equiv.swap (0 : Fin 3) 2) false
  have hrange : Set.range (g ∘ τ) = Set.range g := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact ⟨τ i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨τ.symm i, by simp [τ]⟩
  refine
    { hk := hS.hk, finite_complement := hS.finite_complement
      injective := hS.injective.comp τ.injective
      generates := by rw [hrange]; exact hS.generates
      minimal := by rw [hrange]; exact hS.minimal
      symmetric := hS.symmetric, hδ := hS.hδ
      step := fun j => ?_ }
  fin_cases j
  · simpa [τ, symPerm, Equiv.swap_apply_def] using hS.step 2
  · simpa [τ, symPerm, Equiv.swap_apply_def] using hS.step 1
  · simpa [τ, symPerm, Equiv.swap_apply_def] using hS.step 0

theorem matchedPair_zero' : matchedPair 0 = ({0, 1} : Finset (Fin 6)) := by decide
theorem matchedPair_two' : matchedPair 2 = ({4, 5} : Finset (Fin 6)) := by decide

theorem mem_B0145_of_edges' {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ}
    (hv0 : IntMem H ((h : ℤ) - g 0)) (hv1 : IntMem H ((h : ℤ) - g 1))
    (hv4 : IntMem H ((h : ℤ) - g 4)) (hv5 : IntMem H ((h : ℤ) - g 5))
    (hno2 : ¬ IntMem H ((h : ℤ) - g 2)) (hno3 : ¬ IntMem H ((h : ℤ) - g 3))
    (he01 : IntMem H ((h : ℤ) - g 0 - g 1)) (he45 : IntMem H ((h : ℤ) - g 4 - g 5))
    (hnc : ∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair 2, ¬ IntMem H ((h : ℤ) - g u - g v)) :
    h ∈ B0145 g := by
  have hface (u : Fin 6) : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {u} ↔ IntMem H ((h : ℤ) - g u) := by
    rw [signedDivisorFace_singleton_iff, hS.generates]
  have hf0 : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {0} := (hface 0).mpr hv0
  have hf1 : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {1} := (hface 1).mpr hv1
  have hf4 : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {4} := (hface 4).mpr hv4
  have hf5 : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {5} := (hface 5).mpr hv5
  have hnf2 : ¬ SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {2} := fun hm => hno2 ((hface 2).mp hm)
  have hnf3 : ¬ SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {3} := fun hm => hno3 ((hface 3).mp hm)
  have hfin6 (u : Fin 6) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by fin_cases u <;> simp
  have hv_all_fn : ∀ (v : GeneratorGraph.Vertex g h), v.val = 0 ∨ v.val = 1 ∨ v.val = 4 ∨ v.val = 5 := by
    intro v
    rcases hfin6 v.val with hv | hv | hv | hv | hv | hv
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
    · exact (hnf2 (hv ▸ v.property)).elim
    · exact (hnf3 (hv ▸ v.property)).elim
    · exact Or.inr (Or.inr (Or.inl hv))
    · exact Or.inr (Or.inr (Or.inr hv))
  have hadj01 : (GeneratorGraph.graph g h).Adj ⟨0, hf0⟩ ⟨1, hf1⟩ := by
    refine ⟨by simp, ?_⟩
    rw [signedDivisorFace_pair_iff _ g h (show (0 : Fin 6) ≠ 1 by decide), hS.generates]; exact he01
  have hadj45 : (GeneratorGraph.graph g h).Adj ⟨4, hf4⟩ ⟨5, hf5⟩ := by
    refine ⟨by simp, ?_⟩
    rw [signedDivisorFace_pair_iff _ g h (show (4 : Fin 6) ≠ 5 by decide), hS.generates]; exact he45
  have hno_adj_02 : ∀ (x y : GeneratorGraph.Vertex g h),
      x.val ∈ matchedPair 0 → y.val ∈ matchedPair 2 → ¬ (GeneratorGraph.graph g h).Adj x y := by
    intro x y hx hy hadj
    have hne : x.val ≠ y.val := fun heq => hadj.1 (Subtype.ext heq)
    have hpair := (signedDivisorFace_pair_iff _ g h hne).mp hadj.2
    have key : ∀ m : ℤ, IntMem (AddSubmonoid.closure (Set.range g)) m → IntMem H m :=
      fun m hm => by rwa [hS.generates] at hm
    exact hnc x.val hx y.val hy (key _ hpair)
  have hreach_stay0 : ∀ (x y : GeneratorGraph.Vertex g h),
      (GeneratorGraph.graph g h).Reachable x y → x.val ∈ matchedPair 0 → y.val ∈ matchedPair 0 := by
    intro x y hr hx; obtain ⟨w⟩ := hr
    induction w with
    | nil => exact hx
    | @cons u v z hadj _ ih =>
      apply ih
      rcases hv_all_fn v with hv | hv | hv | hv
      · rw [hv]; decide
      · rw [hv]; decide
      · exact (hno_adj_02 u v hx (by rw [hv]; decide) hadj).elim
      · exact (hno_adj_02 u v hx (by rw [hv]; decide) hadj).elim
  have hreach_stay2 : ∀ (x y : GeneratorGraph.Vertex g h),
      (GeneratorGraph.graph g h).Reachable x y → x.val ∈ matchedPair 2 → y.val ∈ matchedPair 2 := by
    intro x y hr hx; obtain ⟨w⟩ := hr
    induction w with
    | nil => exact hx
    | @cons u v z hadj _ ih =>
      apply ih
      rcases hv_all_fn v with hv | hv | hv | hv
      · exact (hno_adj_02 v u (by rw [hv]; decide) hx hadj.symm).elim
      · exact (hno_adj_02 v u (by rw [hv]; decide) hx hadj.symm).elim
      · rw [hv]; decide
      · rw [hv]; decide
  let C0 := (GeneratorGraph.graph g h).connectedComponentMk ⟨0, hf0⟩
  let C2 := (GeneratorGraph.graph g h).connectedComponentMk ⟨4, hf4⟩
  have hC0 : compVertices g h C0 = matchedPair 0 := by
    ext j; classical simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hj, hmk⟩
      exact hreach_stay0 _ _ (SimpleGraph.ConnectedComponent.exact hmk.symm) (show (0 : Fin 6) ∈ matchedPair 0 by decide)
    · intro hj; simp only [matchedPair_zero', Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact ⟨hf0, rfl⟩
      · exact ⟨hf1, SimpleGraph.ConnectedComponent.sound hadj01.symm.reachable⟩
  have hC2 : compVertices g h C2 = matchedPair 2 := by
    ext j; classical simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hj, hmk⟩
      exact hreach_stay2 _ _ (SimpleGraph.ConnectedComponent.exact hmk.symm) (show (4 : Fin 6) ∈ matchedPair 2 by decide)
    · intro hj; simp only [matchedPair_two', Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact ⟨hf4, rfl⟩
      · exact ⟨hf5, SimpleGraph.ConnectedComponent.sound hadj45.symm.reachable⟩
  change compPartition g h = {matchedPair 0, matchedPair 2}
  ext A; rw [mem_compPartition_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨C, rfl⟩; obtain ⟨v, hv⟩ := C.exists_rep
    rcases hv_all_fn v with h0 | h1 | h4 | h5
    · left; have hveq : v = ⟨0, hf0⟩ := Subtype.ext h0; rw [← hv, hveq]; exact hC0
    · left; have hveq : v = ⟨1, hf1⟩ := Subtype.ext h1
      have hce : C = C0 := hv.symm.trans (by rw [hveq]; exact SimpleGraph.ConnectedComponent.sound hadj01.symm.reachable)
      rw [hce]; exact hC0
    · right; have hveq : v = ⟨4, hf4⟩ := Subtype.ext h4; rw [← hv, hveq]; exact hC2
    · right; have hveq : v = ⟨5, hf5⟩ := Subtype.ext h5
      have hce : C = C2 := hv.symm.trans (by rw [hveq]; exact SimpleGraph.ConnectedComponent.sound hadj45.symm.reachable)
      rw [hce]; exact hC2
  · rintro (rfl | rfl)
    · exact ⟨C0, hC0⟩
    · exact ⟨C2, hC2⟩

theorem mem_B0145_swap02' {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hh : h ∈ B0145 g) :
    h ∈ B0145 (gSwap02 g) := by
  have hS' := sixConstantStep_swap02 hS
  obtain ⟨_, hv0, hv1, hv4, hv5, hno2, hno3, hnc⟩ := B0145_spec' hS hh
  obtain ⟨⟨a, b, hr0, ha1, hb1⟩, ⟨c, d, hr2, hc1, hd1⟩, _⟩ := B0145_reps' hS hh
  have he01 : IntMem H ((h : ℤ) - g 0 - g 1) := by
    refine ⟨(a - 1) * g 0 + (b - 1) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
    have e0 : a * g 0 + b * g 1 = h := hr0.2.2
    have ha' : a * g 0 = (a - 1) * g 0 + g 0 := by
      have : a = (a - 1) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    have hb' : b * g 1 = (b - 1) * g 1 + g 1 := by
      have : b = (b - 1) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    omega
  have he45 : IntMem H ((h : ℤ) - g 4 - g 5) := by
    refine ⟨(c - 1) * g 4 + (d - 1) * g 5, pair_lin_mem hS 4 5 _ _, ?_⟩
    have e2 : c * g 4 + d * g 5 = h := hr2.2.2
    have hc' : c * g 4 = (c - 1) * g 4 + g 4 := by
      have : c = (c - 1) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    have hd' : d * g 5 = (d - 1) * g 5 + g 5 := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    omega
  apply mem_B0145_of_edges' (g := gSwap02 g) hS'
    (by rw [gSwap02_0]; exact hv4) (by rw [gSwap02_1]; exact hv5)
    (by rw [gSwap02_4]; exact hv0) (by rw [gSwap02_5]; exact hv1)
    (by rw [gSwap02_2]; exact hno2) (by rw [gSwap02_3]; exact hno3)
    (by rw [gSwap02_0, gSwap02_1]; exact he45) (by rw [gSwap02_4, gSwap02_5]; exact he01)
  intro u hu v hv hm
  simp only [matchedPair_zero', matchedPair_two', Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · rw [gSwap02_0, gSwap02_4] at hm; apply hnc 0 (by decide) 4 (by decide); convert hm using 1; ring
  · rw [gSwap02_0, gSwap02_5] at hm; apply hnc 1 (by decide) 4 (by decide); convert hm using 1; ring
  · rw [gSwap02_1, gSwap02_4] at hm; apply hnc 0 (by decide) 5 (by decide); convert hm using 1; ring
  · rw [gSwap02_1, gSwap02_5] at hm; apply hnc 1 (by decide) 5 (by decide); convert hm using 1; ring

theorem mem_B0145_swap02_iff' {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} : h ∈ B0145 (gSwap02 g) ↔ h ∈ B0145 g := by
  constructor
  · intro hh; have := mem_B0145_swap02' (sixConstantStep_swap02 hS) hh; rwa [gSwap02_invol] at this
  · exact mem_B0145_swap02' hS

theorem swap02_rep0 {g : Fin 6 → ℕ} {h c d : ℕ} (hr : IsUnwrappedRep6 g 2 h c d) :
    IsUnwrappedRep6 (gSwap02 g) 0 h c d := by
  refine ⟨?_, ?_, ?_⟩
  · change c < cLo6 (gSwap02 g) 0
    have h1 : cLo6 (gSwap02 g) 0 = cLo6 g 2 := by
      change gSwap02 g 1 / Nat.gcd (gSwap02 g 0) (gSwap02 g 1) = g 5 / Nat.gcd (g 4) (g 5)
      rw [gSwap02_0, gSwap02_1]
    rw [h1]; exact hr.1
  · change d < cHi6 (gSwap02 g) 0
    have h2 : cHi6 (gSwap02 g) 0 = cHi6 g 2 := by
      change gSwap02 g 0 / Nat.gcd (gSwap02 g 0) (gSwap02 g 1) = g 4 / Nat.gcd (g 4) (g 5)
      rw [gSwap02_0, gSwap02_1]
    rw [h2]; exact hr.2.1
  · change c * gSwap02 g 0 + d * gSwap02 g 1 = h
    rw [gSwap02_0, gSwap02_1]; exact hr.2.2

theorem swap02_rep2 {g : Fin 6 → ℕ} {h a b : ℕ} (hr : IsUnwrappedRep6 g 0 h a b) :
    IsUnwrappedRep6 (gSwap02 g) 2 h a b := by
  refine ⟨?_, ?_, ?_⟩
  · change a < cLo6 (gSwap02 g) 2
    have h1 : cLo6 (gSwap02 g) 2 = cLo6 g 0 := by
      change gSwap02 g 5 / Nat.gcd (gSwap02 g 4) (gSwap02 g 5) = g 1 / Nat.gcd (g 0) (g 1)
      rw [gSwap02_4, gSwap02_5]
    rw [h1]; exact hr.1
  · change b < cHi6 (gSwap02 g) 2
    have h2 : cHi6 (gSwap02 g) 2 = cHi6 g 0 := by
      change gSwap02 g 4 / Nat.gcd (gSwap02 g 4) (gSwap02 g 5) = g 0 / Nat.gcd (g 0) (g 1)
      rw [gSwap02_4, gSwap02_5]
    rw [h2]; exact hr.2.1
  · change a * gSwap02 g 4 + b * gSwap02 g 5 = h
    rw [gSwap02_4, gSwap02_5]; exact hr.2.2

theorem swap02_ZUP {g : Fin 6 → ℕ} {z : ℤ} {P : Fin 3 → ℕ} (hP : P ∈ Z_UP g z) :
    ![P 2, P 1, P 0] ∈ Z_UP (gSwap02 g) z := by
  have h0 : ((P 0 * g 1 + P 1 * g 3 + P 2 * g 5 : ℕ) : ℤ) = z := by simpa [Z_UP, dot3, gUp] using hP
  change ((P 2 * gSwap02 g 1 + P 1 * gSwap02 g 3 + P 0 * gSwap02 g 5 : ℕ) : ℤ) = z
  rw [gSwap02_1, gSwap02_3, gSwap02_5]; push_cast at h0 ⊢; linarith only [h0]

theorem swap02_ZUP_inv {g : Fin 6 → ℕ} {z : ℤ} {P : Fin 3 → ℕ} (hP : P ∈ Z_UP (gSwap02 g) z) :
    ![P 2, P 1, P 0] ∈ Z_UP g z := by
  have := swap02_ZUP hP; rwa [gSwap02_invol] at this

theorem swap02_ZDN {g : Fin 6 → ℕ} {z : ℤ} {Q : Fin 3 → ℕ} (hQ : Q ∈ Z_DN g z) :
    ![Q 2, Q 1, Q 0] ∈ Z_DN (gSwap02 g) z := by
  have h0 : ((Q 0 * g 0 + Q 1 * g 2 + Q 2 * g 4 : ℕ) : ℤ) = z := by simpa [Z_DN, dot3, gDn] using hQ
  change ((Q 2 * gSwap02 g 0 + Q 1 * gSwap02 g 2 + Q 0 * gSwap02 g 4 : ℕ) : ℤ) = z
  rw [gSwap02_0, gSwap02_2, gSwap02_4]; push_cast at h0 ⊢; linarith only [h0]

theorem swap02_ZDN_inv {g : Fin 6 → ℕ} {z : ℤ} {Q : Fin 3 → ℕ} (hQ : Q ∈ Z_DN (gSwap02 g) z) :
    ![Q 2, Q 1, Q 0] ∈ Z_DN g z := by
  have := swap02_ZDN hQ; rwa [gSwap02_invol] at this

theorem swap02_minMult_up0 (g : Fin 6 → ℕ) :
    minMult3 (gUp (gSwap02 g)) 0 = minMult3 (gUp g) 2 := by
  unfold minMult3; congr 1; ext m; constructor
  · rintro ⟨hm, r, hr0, hrel⟩; refine ⟨hm, ![r 2, r 1, 0], by simp, ?_⟩
    change m * gSwap02 g 1 = r 0 * gSwap02 g 1 + r 1 * gSwap02 g 3 + r 2 * gSwap02 g 5 at hrel
    rw [gSwap02_1, gSwap02_3, gSwap02_5, hr0, zero_mul, zero_add] at hrel
    change m * g 5 = r 2 * g 1 + r 1 * g 3 + 0 * g 5; omega
  · rintro ⟨hm, r, hr2, hrel⟩; refine ⟨hm, ![0, r 1, r 0], by simp, ?_⟩
    change m * g 5 = r 0 * g 1 + r 1 * g 3 + r 2 * g 5 at hrel
    rw [hr2, zero_mul, add_zero] at hrel
    change m * gSwap02 g 1 = 0 * gSwap02 g 1 + r 1 * gSwap02 g 3 + r 0 * gSwap02 g 5
    rw [gSwap02_1, gSwap02_3, gSwap02_5]; omega

theorem swap02_minMult_dn0 (g : Fin 6 → ℕ) :
    minMult3 (gDn (gSwap02 g)) 0 = minMult3 (gDn g) 2 := by
  unfold minMult3; congr 1; ext m; constructor
  · rintro ⟨hm, r, hr0, hrel⟩; refine ⟨hm, ![r 2, r 1, 0], by simp, ?_⟩
    change m * gSwap02 g 0 = r 0 * gSwap02 g 0 + r 1 * gSwap02 g 2 + r 2 * gSwap02 g 4 at hrel
    rw [gSwap02_0, gSwap02_2, gSwap02_4, hr0, zero_mul, zero_add] at hrel
    change m * g 4 = r 2 * g 0 + r 1 * g 2 + 0 * g 4; omega
  · rintro ⟨hm, r, hr2, hrel⟩; refine ⟨hm, ![0, r 1, r 0], by simp, ?_⟩
    change m * g 4 = r 0 * g 0 + r 1 * g 2 + r 2 * g 4 at hrel
    rw [hr2, zero_mul, add_zero] at hrel
    change m * gSwap02 g 0 = 0 * gSwap02 g 0 + r 1 * gSwap02 g 2 + r 0 * gSwap02 g 4
    rw [gSwap02_0, gSwap02_2, gSwap02_4]; omega

def aa_swap02 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K) :
    AAWalkData H (gSwap02 g) F δ h₁ K :=
  { hK := D.hK
    hwalk := ⟨⟨D.hwalk.1.1, fun r hr => (mem_B0145_swap02_iff' hS).mpr (D.hwalk.1.2 r hr)⟩,
              fun h0 hh0 hm => D.hwalk.2.1 h0 hh0 ((mem_B0145_swap02_iff' hS).mp hm),
              fun hm => D.hwalk.2.2 ((mem_B0145_swap02_iff' hS).mp hm)⟩
    hloA := by
      show IntMem H ((h₁ : ℤ) - (δ : ℤ) - (gSwap02 g 3 : ℤ))
      rw [gSwap02_3]; exact D.hloA
    hhiA := by
      show IntMem H (((h₁ + K * δ : ℕ) : ℤ) - (gSwap02 g 2 : ℤ))
      rw [gSwap02_2]; exact D.hhiA
    p := D.s, q := D.q, s := D.p
    hpqs := by
      change ![D.s, D.q, D.p] ∈ Z_UP (gSwap02 g) ((h₁ : ℤ) - δ - gSwap02 g 3)
      rw [gSwap02_3]; exact swap02_ZUP D.hpqs
    hq_min := fun x hx => by
      change x ∈ Z_UP (gSwap02 g) ((h₁ : ℤ) - δ - gSwap02 g 3) at hx
      rw [gSwap02_3] at hx
      have hx' : ![x 2, x 1, x 0] ∈ Z_UP g ((h₁ : ℤ) - δ - g 3) := swap02_ZUP_inv hx
      simpa using D.hq_min _ hx'
    p' := D.s', q' := D.q', s' := D.p'
    hpqs' := by
      change ![D.s', D.q', D.p'] ∈ Z_DN (gSwap02 g) (((h₁ + K * δ : ℕ) : ℤ) - gSwap02 g 2)
      rw [gSwap02_2]; exact swap02_ZDN D.hpqs'
    hq'_min := fun x hx => by
      change x ∈ Z_DN (gSwap02 g) (((h₁ + K * δ : ℕ) : ℤ) - gSwap02 g 2) at hx
      rw [gSwap02_2] at hx
      have hx' : ![x 2, x 1, x 0] ∈ Z_DN g (((h₁ + K * δ : ℕ) : ℤ) - g 2) := swap02_ZDN_inv hx
      simpa using D.hq'_min _ hx' }

set_option maxHeartbeats 1000000 in
theorem aa_dn_exceeding_corner {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K)
    {a₁ b₁ c₁ d₁ aK bK cK dK β₁ ε₁ : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK)
    (hW1 : ((β₁ * g 1 + ε₁ * g 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ))
    (hsum : β₁ + ε₁ = K)
    {Qstar : Fin 3 → ℕ} (hQsZ : Qstar ∈ Z_DN g (F + δ)) (hu_gt : β₁ + D.p' < Qstar 0) :
    Qstar 1 < D.q' ∧ Qstar 2 < ε₁ + D.s' ∧
    ∃ (x' : ℕ) (r'₀ : Fin 3 → ℕ),
      1 ≤ x' ∧ IsHerzogRel3 (gDn g) 0 r'₀ ∧ 1 ≤ r'₀ 1 ∧ 1 ≤ r'₀ 2 ∧
      ∀ t : Fin 3, (Qstar t : ℤ) =
        (![β₁ + D.p', D.q', ε₁ + D.s'] t : ℤ) - (x' : ℤ) * herzogVec3 (gDn g) 0 r'₀ t := by
  have hK := D.hK
  have hK2 := D.hK
  have hcont := D.hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  obtain ⟨_, _, _, _, _, _, h1_no3, h1_nc⟩ := B0145_spec' hS hh1
  obtain ⟨ha1, hb1⟩ := (B0145_rep_pos' hS hh1).1 a₁ b₁ hrep1_0
  obtain ⟨hc1, hd1⟩ := (B0145_rep_pos' hS hh1).2 c₁ d₁ hrep1_2
  obtain ⟨hsa, hsb, hsc, hsd⟩ := walk_shift_ends hS hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨hq_lt, hq'_lt, hp_le, hs_le, hp'_le, hs'_le⟩ :=
    aa_basic_bounds hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨β₀, ε₀, hsum0, hW10, hWK0, huniq10, _, _, hP2', _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    lemma_7_1_aa_setup_proved hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  -- Identify `β₁ = β₀, ε₁ = ε₀` by uniqueness of `W₁`!
  have hβε_eq : β₁ = β₀ ∧ ε₁ = ε₀ := by
    have h1 := huniq10 ![0, β₁, 0, 0, 0, ε₁] (by
      unfold weightedDegree; rw [Fin.sum_univ_six]; simpa using hW1)
    exact ⟨by have t := h1.2.1; simp at t; exact t, by have t := h1.2.2.2.2.2; simp at t; exact t⟩
  rcases hβε_eq with ⟨rfl, rfl⟩
  obtain ⟨x₁, γ₁, η₁, hx1, hrepX1⟩ := (B0145_reps' hS hh1).2.2
  obtain ⟨xK, γK, ηK, hxK, hrepXK⟩ := (B0145_reps' hS hhK).2.2
  have h61 := lemma_6_1_6axis_proved hS hK hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK
  have hm0'_bd : a₁ + 1 ≤ minMult3 (gDn g) 0 := h61.2.1.2.2.1
  have hm4'_bd : c₁ + 1 ≤ minMult3 (gDn g) 2 := h61.2.1.2.2.2.1
  have hs0 : g 1 = g 0 + δ := hS.step 0
  have hs1 : g 3 = g 2 + δ := hS.step 1
  have hs2 : g 5 = g 4 + δ := hS.step 2
  have hpqs' : (D.p' * g 0 + D.q' * g 2 + D.s' * g 4 : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) - g 2 := by
    simpa [Z_DN, dot3, gDn] using D.hpqs'
  have hQs_dot : (Qstar 0 * g 0 + Qstar 1 * g 2 + Qstar 2 * g 4 : ℤ) = F + δ := by
    simpa [Z_DN, dot3, gDn] using hQsZ
  have hP2'_dot : ((β₁ + D.p') * g 0 + D.q' * g 2 + (ε₁ + D.s') * g 4 : ℤ) = F + δ := by
    simpa [Z_DN, dot3, gDn] using hP2'
  -- DN boundary exclusions (exact mirror of `hnot_bd` and `hnot_Ag1`)
  have hnot_bd_dn : ¬ (d₁ = 1 ∧ β₁ = 0 ∧ D.s' = cK) := by
    rintro ⟨hd1_1, hβ0, hs'cK⟩
    have hK2 := D.hK
    have hεK : ε₁ = K := by linarith only [hsum, hβ0]
    have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by linarith only [hK2])
    have hdK_K : dK = K := by linarith only [hsd, hd1_1, hK1]
    obtain ⟨mLo, hmLoH, hmLoeq⟩ := D.hloA
    change (mLo : ℤ) = (h₁ : ℤ) - δ - g 3 at hmLoeq
    apply (hS.symmetric _).mp ⟨mLo, hmLoH, rfl⟩
    refine ⟨D.p' * g 0 + (D.q' + 1) * g 2, pair_lin_mem hS 0 2 _ _, ?_⟩
    have eK2 : (cK : ℤ) * g 4 + dK * g 5 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_2.2.2
    have hKs : (K - 1) * δ + δ = K * δ := by
      have : K = (K - 1) + 1 := by omega
      conv_rhs => rw [this, add_mul, one_mul]
    have hKs_z : ((h₁ + K * δ : ℕ) : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) + δ := by
      exact_mod_cast (show h₁ + (K - 1) * δ + δ = h₁ + K * δ by omega).symm
    rw [hβ0, hεK] at hW10; rw [hdK_K] at eK2; rw [hs'cK] at hpqs'
    push_cast at hW10 eK2 hpqs' hmLoeq hKs_z ⊢; linarith only [hW10, eK2, hpqs', hmLoeq, hKs_z]
  have hkill_m4' : β₁ = 0 → D.s' = cK → minMult3 (gDn g) 2 = c₁ + 1 → False := by
    intro hβ0 hs'cK hm4eq
    obtain ⟨hm4_pos, r4, hr4_2, hr4_rel⟩ := minMult3_spec (gDn g) (gDn_pos hS) 2
    change minMult3 (gDn g) 2 * g 4 = r4 0 * g 0 + r4 1 * g 2 + r4 2 * g 4 at hr4_rel
    simp only [hr4_2, zero_mul, add_zero] at hr4_rel
    rw [hm4eq] at hr4_rel
    have h0_2 : (c₁ + 1) * g 4 + (d₁ - 1) * g 5 = h₁ - δ := by
      have e2 : c₁ * g 4 + d₁ * g 5 = h₁ := hrep1_2.2.2
      have hd' : d₁ * g 5 = (d₁ - 1) * g 5 + g 5 := by
        have : d₁ = (d₁ - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hc' : (c₁ + 1) * g 4 = c₁ * g 4 + g 4 := by ring
      have hs2n : g 5 = g 4 + δ := hS.step 2
      have : g 5 ≤ d₁ * g 5 := Nat.le_mul_of_pos_left _ hd1
      omega
    have h0_0 : (a₁ + 1) * g 0 + (b₁ - 1) * g 1 = h₁ - δ := by
      have e0 : a₁ * g 0 + b₁ * g 1 = h₁ := hrep1_0.2.2
      have hb' : b₁ * g 1 = (b₁ - 1) * g 1 + g 1 := by
        have : b₁ = (b₁ - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have ha' : (a₁ + 1) * g 0 = a₁ * g 0 + g 0 := by ring
      have hs0n : g 1 = g 0 + δ := hS.step 0
      have : g 1 ≤ b₁ * g 1 := Nat.le_mul_of_pos_left _ hb1
      omega
    have hδle : δ ≤ h₁ := by
      have e0 : a₁ * g 0 + b₁ * g 1 = h₁ := hrep1_0.2.2
      have hs0n : g 1 = g 0 + δ := hS.step 0
      have : g 1 ≤ b₁ * g 1 := Nat.le_mul_of_pos_left _ hb1; omega
    by_cases hr4_1 : 1 ≤ r4 1
    · apply h1_no3
      refine ⟨r4 0 * g 0 + (r4 1 - 1) * g 2 + (d₁ - 1) * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (r4 0) 0 (r4 1 - 1) 0 0 (d₁ - 1), ?_⟩
      have hr' : r4 1 * g 2 = (r4 1 - 1) * g 2 + g 2 := by
        have : r4 1 = (r4 1 - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hs1n : g 3 = g 2 + δ := hS.step 1
      omega
    · have hr4_1z : r4 1 = 0 := by omega
      rw [hr4_1z, zero_mul, add_zero] at hr4_rel
      have hr4_0_ge : a₁ + 1 ≤ r4 0 := by
        have hr4_0_pos : 1 ≤ r4 0 := by
          have := Nat.mul_pos (show 0 < c₁ + 1 by omega) (hS.gen_pos 4)
          by_contra hz
          have h0 : r4 0 = 0 := by omega
          rw [h0, zero_mul] at hr4_rel; omega
        have hm0_le : minMult3 (gDn g) 0 ≤ r4 0 := by
          apply minMult3_le (r := ![0, 0, c₁ + 1]) hr4_0_pos (by simp)
          simpa [dot3, gDn] using hr4_rel.symm
        omega
      by_cases hd2 : 2 ≤ d₁
      · apply h1_nc 1 (by decide) 5 (by decide)
        refine ⟨(a₁ + (r4 0 - (a₁ + 1))) * g 0 + (d₁ - 2) * g 5, pair_lin_mem hS 0 5 _ _, ?_⟩
        have e0 := hrep1_0.2.2
        have hb' : b₁ * g 1 = (b₁ - 1) * g 1 + g 1 := by
          have : b₁ = (b₁ - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hd' : (d₁ - 1) * g 5 = (d₁ - 2) * g 5 + g 5 := by
          have : d₁ - 1 = (d₁ - 2) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hr' : r4 0 * g 0 = (a₁ + 1) * g 0 + (r4 0 - (a₁ + 1)) * g 0 := by
          have : r4 0 = (a₁ + 1) + (r4 0 - (a₁ + 1)) := by omega
          conv_lhs => rw [this, add_mul]
        have ha' : (a₁ + (r4 0 - (a₁ + 1))) * g 0 = a₁ * g 0 + (r4 0 - (a₁ + 1)) * g 0 := add_mul _ _ _
        have e10 : a₁ * g 0 + b₁ * g 1 = h₁ := hrep1_0.2.2
        have hb1' : b₁ * g 1 = (b₁ - 1) * g 1 + g 1 := by
          have : b₁ = (b₁ - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have ha1' : (a₁ + 1) * g 0 = a₁ * g 0 + g 0 := by ring
        omega
      · exact hnot_bd_dn ⟨by omega, hβ0, hs'cK⟩
  have hw_lt : Qstar 2 < ε₁ + D.s' := by
    by_contra hge
    by_cases hv_lt : Qstar 1 < D.q'
    · have hmem : ![Qstar 0 - β₁, Qstar 1, Qstar 2 - ε₁] ∈ Z_DN g (((h₁ + K * δ : ℕ) : ℤ) - g 2) := by
        change (dot3 _ (gDn g) : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) - g 2
        simp only [dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        have _c0 : ((Qstar 0 - β₁ : ℕ) : ℤ) = (Qstar 0 : ℤ) - β₁ := by omega
        have _c2 : ((Qstar 2 - ε₁ : ℕ) : ℤ) = (Qstar 2 : ℤ) - ε₁ := by omega
        have hKs : (K - 1) * δ + δ = K * δ := by
          have hK2 := D.hK
          have : K = (K - 1) + 1 := (Nat.sub_add_cancel (by linarith only [hK2])).symm
          conv_rhs => rw [this, add_mul, one_mul]
        have hKs_z : ((h₁ + K * δ : ℕ) : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) + δ := by
          exact_mod_cast (show h₁ + (K - 1) * δ + δ = h₁ + K * δ by linarith only [hKs]).symm
        push_cast at hWK0 hKs_z ⊢; rw [_c0, _c2]; linarith only [hQs_dot, hWK0, hKs_z]
      have := D.hq'_min _ hmem; simp at this; omega
    · have h1 : (β₁ + D.p' + 1) * g 0 ≤ Qstar 0 * g 0 := Nat.mul_le_mul_right _ (by omega)
      have h2 : D.q' * g 2 ≤ Qstar 1 * g 2 := Nat.mul_le_mul_right _ (by omega)
      have h3 : (ε₁ + D.s') * g 4 ≤ Qstar 2 * g 4 := Nat.mul_le_mul_right _ (by omega)
      have h1z : (((β₁ + D.p' : ℕ) : ℤ) + 1) * g 0 ≤ Qstar 0 * g 0 := by exact_mod_cast h1
      have h2z : (D.q' : ℤ) * g 2 ≤ Qstar 1 * g 2 := by exact_mod_cast h2
      have h3z : ((ε₁ + D.s' : ℕ) : ℤ) * g 4 ≤ Qstar 2 * g 4 := by exact_mod_cast h3
      have hg0p : (0 : ℤ) < g 0 := by exact_mod_cast hS.gen_pos 0
      push_cast at hQs_dot hP2'_dot h1z h3z; linarith only [hQs_dot, hP2'_dot, h1z, h2z, h3z, hg0p]
  have hv_lt : Qstar 1 < D.q' := by
    by_contra hge
    have hm4_le : minMult3 (gDn g) 2 ≤ ε₁ + D.s' - Qstar 2 := by
      apply minMult3_le (r := ![Qstar 0 - (β₁ + D.p'), Qstar 1 - D.q', 0]) (by omega) (by simp)
      simp only [dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
      have hZ : (((ε₁ + D.s' - Qstar 2) * g 4 : ℕ) : ℤ) =
          (((Qstar 0 - (β₁ + D.p')) * g 0 + (Qstar 1 - D.q') * g 2 : ℕ) : ℤ) := by
        have _c0 : ((ε₁ + D.s' - Qstar 2 : ℕ) : ℤ) = (ε₁ : ℤ) + D.s' - Qstar 2 := by omega
        have _c1 : ((Qstar 0 - (β₁ + D.p') : ℕ) : ℤ) = (Qstar 0 : ℤ) - (β₁ + D.p') := by omega
        have _c2 : ((Qstar 1 - D.q' : ℕ) : ℤ) = (Qstar 1 : ℤ) - D.q' := by omega
        push_cast at hQs_dot hP2'_dot ⊢; rw [_c0, _c1, _c2]; linarith only [hQs_dot, hP2'_dot]
      exact_mod_cast hZ
    have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by linarith only [hK])
    have hm4_le' : minMult3 (gDn g) 2 ≤ ε₁ + D.s' := le_trans hm4_le (Nat.sub_le _ _)
    exact hkill_m4' (by linarith only [hm4'_bd, hm4_le', hsc, hs'_le, hsum, hK1])
      (by linarith only [hm4'_bd, hm4_le', hsc, hs'_le, hsum, hK1])
      (by linarith only [hm4'_bd, hm4_le', hsc, hs'_le, hsum, hK1])
  refine ⟨hv_lt, hw_lt, ?_⟩
  let w : Fin 3 → ℤ := fun t => (Qstar t : ℤ) - (![β₁ + D.p', D.q', ε₁ + D.s'] t : ℤ)
  have hw_sum : (∑ t : Fin 3, w t * (gDn g t : ℤ)) = 0 := by
    rw [Fin.sum_univ_three]
    simp only [w, gDn, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    push_cast at hQs_dot hP2'_dot ⊢; linarith only [hQs_dot, hP2'_dot]
  rcases herzog_three_gen_proved (gDn g) (gDn_pos hS) (gDn_min hS) with
    ⟨_, i, j, k, rk, hij, hik, hjk, hci_eq, hrk, hgen⟩ |
    ⟨_, r, hr_spec, hr_pos, _, hv_sum, hgen⟩
  · obtain ⟨a, b, hw_eq⟩ := hgen w hw_sum
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · have hw0 := hw_eq 0; have hw1 := hw_eq 1; have hw2 := hw_eq 2
      have h0ne_i : (0 : Fin 3) ≠ i := hik.symm; have h0ne_j : (0 : Fin 3) ≠ j := hjk.symm
      simp only [w, herzogVec3, ↓reduceIte, h0ne_i, h0ne_j, mul_zero, zero_add, Matrix.cons_val_zero] at hw0
      have hm0p : (0 : ℤ) < minMult3 (gDn g) 0 := by
        have := (minMult3_spec (gDn g) (gDn_pos hS) 0).1; omega
      have hb_neg : b ≤ -1 := by
        by_contra hge; have : b * -(minMult3 (gDn g) 0 : ℤ) ≤ 0 := by nlinarith only [hge, hm0p]
        have : (0 : ℤ) < (Qstar 0 : ℤ) - ((β₁ + D.p' : ℕ) : ℤ) := by omega
        linarith only [hw0, this, ‹b * -(minMult3 (gDn g) 0 : ℤ) ≤ 0›]
      set x' := (-b).toNat
      have hx'_eq : (x' : ℤ) = -b := Int.toNat_of_nonneg (by omega)
      have hij_cases : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
        fin_cases i <;> fin_cases j <;> simp at hij hik hjk ⊢
      have ha'_ex : ∃ a' : ℤ,
          (D.q' : ℤ) - Qstar 1 = (x' : ℤ) * rk 1 + a' * minMult3 (gDn g) 1 ∧
          ((ε₁ + D.s' : ℕ) : ℤ) - Qstar 2 = (x' : ℤ) * rk 2 - a' * minMult3 (gDn g) 2 := by
        rcases hij_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨a, ?_, ?_⟩
          · simp only [w, herzogVec3, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, show (1 : Fin 3) ≠ 0 by decide] at hw1
            have hb : b = -(x' : ℤ) := by omega
            rw [hb] at hw1; linarith only [hw1]
          · simp only [w, herzogVec3, ↓reduceIte, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
              show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] at hw2
            have hb : b = -(x' : ℤ) := by omega
            rw [hb] at hw2; linarith only [hw2]
        · refine ⟨-a, ?_, ?_⟩
          · simp only [w, herzogVec3, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
              show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide] at hw1
            have hb : b = -(x' : ℤ) := by omega
            rw [hb] at hw1; linarith only [hw1]
          · simp only [w, herzogVec3, ↓reduceIte, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
              show (2 : Fin 3) ≠ 0 by decide] at hw2
            have hb : b = -(x' : ℤ) := by omega
            rw [hb] at hw2; linarith only [hw2]
      obtain ⟨a', ha1_eq, ha2_eq⟩ := ha'_ex
      have ha'_zero : a' = 0 := by
        by_contra hne
        rcases (show 1 ≤ a' ∨ a' ≤ -1 by omega) with hpos | hneg
        · have : (0 : ℤ) ≤ (x' : ℤ) * rk 1 := by positivity
          have hm2p : (0 : ℤ) < minMult3 (gDn g) 1 := by
            have := (minMult3_spec (gDn g) (gDn_pos hS) 1).1; omega
          have hq'_ltz : (D.q' : ℤ) < minMult3 (gDn g) 1 := by exact_mod_cast hq'_lt
          nlinarith only [ha1_eq, hpos, hm2p, hq'_ltz, ‹(0 : ℤ) ≤ _›]
        · have : (0 : ℤ) ≤ (x' : ℤ) * rk 2 := by positivity
          have hm4p : (0 : ℤ) < minMult3 (gDn g) 2 := by
            have := (minMult3_spec (gDn g) (gDn_pos hS) 2).1; omega
          have hle_m4 : (minMult3 (gDn g) 2 : ℤ) ≤ ((ε₁ + D.s' : ℕ) : ℤ) - Qstar 2 := by
            nlinarith only [ha2_eq, hneg, hm4p, ‹(0 : ℤ) ≤ _›]
          have hle_m4_n : minMult3 (gDn g) 2 ≤ ε₁ + D.s' := by
            have hq0 : (0 : ℤ) ≤ Qstar 2 := by exact_mod_cast Nat.zero_le _
            have : (minMult3 (gDn g) 2 : ℤ) ≤ ((ε₁ + D.s' : ℕ) : ℤ) := by linarith only [hle_m4, hq0]
            exact_mod_cast this
          have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by linarith only [hK])
          exact hkill_m4' (by linarith only [hm4'_bd, hle_m4_n, hsc, hs'_le, hsum, hK1])
            (by linarith only [hm4'_bd, hle_m4_n, hsc, hs'_le, hsum, hK1])
            (by linarith only [hm4'_bd, hle_m4_n, hsc, hs'_le, hsum, hK1])
      rw [ha'_zero, zero_mul, add_zero] at ha1_eq
      rw [ha'_zero, zero_mul, sub_zero] at ha2_eq
      have hrk1 : 1 ≤ rk 1 := by
          by_contra hz
          have h0 : rk 1 = 0 := by omega
          rw [h0, Nat.cast_zero, mul_zero] at ha1_eq; omega
      have hrk2 : 1 ≤ rk 2 := by
          by_contra hz
          have h0 : rk 2 = 0 := by omega
          rw [h0, Nat.cast_zero, mul_zero] at ha2_eq; omega
      refine ⟨x', rk, by omega, hrk, hrk1, hrk2, fun t => ?_⟩
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [w, herzogVec3, ↓reduceIte, Matrix.cons_val_zero] at hw0 ⊢
        have hb : b = -(x' : ℤ) := by omega
        rw [hb] at hw0; linarith only [hw0]
      · simp only [herzogVec3, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]
        linarith only [ha1_eq]
      · simp only [herzogVec3, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        linarith only [ha2_eq]
    · exfalso
      have hw1 := hw_eq 1
      have h1ne_i : (1 : Fin 3) ≠ i := hik.symm; have h1ne_j : (1 : Fin 3) ≠ j := hjk.symm
      simp only [w, herzogVec3, ↓reduceIte, h1ne_i, h1ne_j, mul_zero, zero_add, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] at hw1
      have hm2p : (0 : ℤ) < minMult3 (gDn g) 1 := by have := (minMult3_spec (gDn g) (gDn_pos hS) 1).1; omega
      have hb_pos : 1 ≤ b := by
        by_contra hle; have : 0 ≤ b * -(minMult3 (gDn g) 1 : ℤ) := by nlinarith only [hle, hm2p]
        linarith only [hw1, this, hv_lt]
      have hq'_ltz : (D.q' : ℤ) < minMult3 (gDn g) 1 := by exact_mod_cast hq'_lt
      nlinarith only [hw1, hb_pos, hq'_ltz, hm2p]
    · exfalso
      have hw2 := hw_eq 2
      have h2ne_i : (2 : Fin 3) ≠ i := hik.symm; have h2ne_j : (2 : Fin 3) ≠ j := hjk.symm
      simp only [w, herzogVec3, ↓reduceIte, h2ne_i, h2ne_j, mul_zero, zero_add, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hw2
      have hm4p : (0 : ℤ) < minMult3 (gDn g) 2 := by have := (minMult3_spec (gDn g) (gDn_pos hS) 2).1; omega
      have hb_pos : 1 ≤ b := by
        by_contra hle; have : 0 ≤ b * -(minMult3 (gDn g) 2 : ℤ) := by nlinarith only [hle, hm4p]
        have : (Qstar 2 : ℤ) < ((ε₁ + D.s' : ℕ) : ℤ) := by exact_mod_cast hw_lt
        linarith only [hw2, this, ‹0 ≤ b * -(minMult3 (gDn g) 2 : ℤ)›]
      have hle_m4 : (minMult3 (gDn g) 2 : ℤ) ≤ ((ε₁ + D.s' : ℕ) : ℤ) - Qstar 2 := by nlinarith only [hw2, hb_pos, hm4p]
      have hle_m4_n : minMult3 (gDn g) 2 ≤ ε₁ + D.s' := by
        have hq0 : (0 : ℤ) ≤ Qstar 2 := by exact_mod_cast Nat.zero_le _
        have : (minMult3 (gDn g) 2 : ℤ) ≤ ((ε₁ + D.s' : ℕ) : ℤ) := by linarith only [hle_m4, hq0]
        exact_mod_cast this
      have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by linarith only [hK])
      exact hkill_m4' (by linarith only [hm4'_bd, hle_m4_n, hsc, hs'_le, hsum, hK1])
        (by linarith only [hm4'_bd, hle_m4_n, hsc, hs'_le, hsum, hK1])
        (by linarith only [hm4'_bd, hle_m4_n, hsc, hs'_le, hsum, hK1])
  · obtain ⟨a, b, hw_eq⟩ := hgen w hw_sum
    have hw0 := hw_eq 0; have hw1 := hw_eq 1; have hw2 := hw_eq 2
    simp only [w, herzogVec3, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, Matrix.cons_val_zero] at hw0
    simp only [w, herzogVec3, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] at hw1
    simp only [w, herzogVec3, ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hw2
    have hsum1 := hv_sum 1; have hsum2 := hv_sum 2
    simp only [herzogVec3, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] at hsum1 hsum2
    have hr01_pos : 1 ≤ r 0 1 := hr_pos 0 1 (by decide)
    have hr02_pos : 1 ≤ r 0 2 := hr_pos 0 2 (by decide)
    have hr10_pos : 1 ≤ r 1 0 := hr_pos 1 0 (by decide)
    have hr12_pos : 1 ≤ r 1 2 := hr_pos 1 2 (by decide)
    have hr21_pos : 1 ≤ r 2 1 := hr_pos 2 1 (by decide)
    have ha_neg : a ≤ -1 := by
      by_contra hge
      have ha0 : 0 ≤ a := by omega
      have hb_pos : 1 ≤ b := by
        have : (0 : ℤ) < (Qstar 0 : ℤ) - ((β₁ + D.p' : ℕ) : ℤ) := by omega
        by_contra hle; have : a * -(minMult3 (gDn g) 0 : ℤ) ≤ 0 := by nlinarith only [ha0]
        have : b * (r 1 0 : ℤ) ≤ 0 := by nlinarith only [hle, hr10_pos]
        linarith only [hw0, ‹(0 : ℤ) < _›, ‹a * _ ≤ 0›, ‹b * _ ≤ 0›]
      have : (0 : ℤ) ≤ a * (r 0 2 : ℤ) := by positivity
      have : (0 : ℤ) < b * (r 1 2 : ℤ) := by nlinarith only [hb_pos, hr12_pos]
      have : (Qstar 2 : ℤ) < ((ε₁ + D.s' : ℕ) : ℤ) := by exact_mod_cast hw_lt
      linarith only [hw2, ‹(0 : ℤ) ≤ _›, ‹(0 : ℤ) < _›, ‹(Qstar 2 : ℤ) < _›]
    set x' := (-a).toNat
    have hx'_eq : (x' : ℤ) = -a := Int.toNat_of_nonneg (by omega)
    have hb_le0 : b ≤ 0 := by
      by_contra hgt
      have : (0 : ℤ) ≤ (x' : ℤ) * r 0 1 := by positivity
      have hm2p : (0 : ℤ) < minMult3 (gDn g) 1 := by have := (minMult3_spec (gDn g) (gDn_pos hS) 1).1; omega
      have hq'_ltz : (D.q' : ℤ) < minMult3 (gDn g) 1 := by exact_mod_cast hq'_lt
      have ha : a = -(x' : ℤ) := by omega
      rw [ha] at hw1
      nlinarith only [hw1, hgt, hm2p, hq'_ltz, ‹(0 : ℤ) ≤ _›]
    have hb_zero : b = 0 := by
      by_contra hne
      set y := (-b).toNat
      have hy_eq : (y : ℤ) = -b := Int.toNat_of_nonneg (by omega)
      have hy1 : 1 ≤ y := by omega
      have hy_lt_x : y < x' := by
        have hr01_lt : (r 0 1 : ℤ) < minMult3 (gDn g) 1 := by linarith only [hsum1, hr21_pos]
        by_contra hge
        have h1 : (x' : ℤ) * r 0 1 < (x' : ℤ) * minMult3 (gDn g) 1 := by nlinarith only [hr01_lt, hx'_eq, ha_neg]
        have h2 : (x' : ℤ) * minMult3 (gDn g) 1 ≤ (y : ℤ) * minMult3 (gDn g) 1 := by nlinarith only [hge]
        have ha : a = -(x' : ℤ) := by omega
        have hb : b = -(y : ℤ) := by omega
        rw [ha, hb] at hw1; linarith only [hw1, h1, h2, hv_lt]
      have hm4_eq_sum : (minMult3 (gDn g) 2 : ℤ) = (r 0 2 : ℤ) + r 1 2 := by linarith only [hsum2]
      have h1 : (1 : ℤ) ≤ ((x' - 1 : ℕ) : ℤ) * r 0 2 := by
        have hx'1 : 1 ≤ x' - 1 := by omega
        nlinarith only [hx'1, hr02_pos]
      have h2 : (0 : ℤ) ≤ ((y - 1 : ℕ) : ℤ) * r 1 2 := by positivity
      have hsplit : (x' : ℤ) * r 0 2 + (y : ℤ) * r 1 2 =
          ((x' - 1 : ℕ) : ℤ) * r 0 2 + ((y - 1 : ℕ) : ℤ) * r 1 2 + minMult3 (gDn g) 2 := by
        have _cx : ((x' - 1 : ℕ) : ℤ) = (x' : ℤ) - 1 := by omega
        have _cy : ((y - 1 : ℕ) : ℤ) = (y : ℤ) - 1 := by omega
        rw [_cx, _cy, hm4_eq_sum]; ring
      have hbig : ((ε₁ + D.s' : ℕ) : ℤ) - Qstar 2 ≥ 1 + minMult3 (gDn g) 2 := by
        have ha : a = -(x' : ℤ) := by omega
        have hb : b = -(y : ℤ) := by omega
        rw [ha, hb] at hw2; linarith only [hw2, hsplit, h1, h2]
      have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (by linarith only [hK])
      have hbig_n : 1 + minMult3 (gDn g) 2 ≤ ε₁ + D.s' := by
        have hq0 : (0 : ℤ) ≤ Qstar 2 := by exact_mod_cast Nat.zero_le _
        have : ((1 + minMult3 (gDn g) 2 : ℕ) : ℤ) ≤ ((ε₁ + D.s' : ℕ) : ℤ) := by push_cast at hbig ⊢; linarith only [hbig, hq0]
        exact_mod_cast this
      linarith only [hbig_n, hm4'_bd, hsc, hs'_le, hsum, hK1]
    refine ⟨x', r 0, by omega, hr_spec 0, hr01_pos, hr02_pos, fun t => ?_⟩
    have hwt := hw_eq t; rw [hb_zero, zero_mul, add_zero] at hwt; dsimp only [w] at hwt
    have ha : a = -(x' : ℤ) := by omega
    rw [ha] at hwt; linarith only [hwt]

theorem lemma_7_6_boundary_sat_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K)
    {a₁ b₁ c₁ d₁ aK bK cK dK β₁ ε₁ : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁)
    (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK)
    (hW1 : ((β₁ * g 1 + ε₁ * g 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ))
    (hsum : β₁ + ε₁ = K) :
    (D.p' = aK → ∀ P ∈ Z_UP g (F - δ), P 0 ≤ β₁ + D.p) ∧
    (D.p = b₁ → ∀ Q ∈ Z_DN g (F + δ), Q 0 ≤ β₁ + D.p') ∧
    (D.s' = cK → ∀ P ∈ Z_UP g (F - δ), P 2 ≤ ε₁ + D.s) ∧
    (D.s = d₁ → ∀ Q ∈ Z_DN g (F + δ), Q 2 ≤ ε₁ + D.s') := by
  have hK2 := D.hK
  have hcont := D.hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  obtain ⟨x₁, γ₁, η₁, hx1, hrepX1⟩ := (B0145_reps' hS hh1).2.2
  obtain ⟨xK, γK, ηK, hxK, hrepXK⟩ := (B0145_reps' hS hhK).2.2
  have h61 := lemma_6_1_6axis_proved hS D.hK hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK
  obtain ⟨β₀, ε₀, _, hW10, _, huniq10, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hexceed_up⟩ :=
    lemma_7_1_aa_setup_proved hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  have hβε : β₁ = β₀ ∧ ε₁ = ε₀ := by
    have h1 := huniq10 ![0, β₁, 0, 0, 0, ε₁] (by unfold weightedDegree; rw [Fin.sum_univ_six]; simpa using hW1)
    exact ⟨by have t := h1.2.1; simp at t; exact t, by have t := h1.2.2.2.2.2; simp at t; exact t⟩
  rcases hβε with ⟨rfl, rfl⟩
  have hKs : (K - 1) * δ + δ = K * δ := by
    have : K = (K - 1) + 1 := by have := D.hK; omega
    conv_rhs => rw [this, add_mul, one_mul]
  have hpqs : (D.p * g 1 + D.q * g 3 + D.s * g 5 : ℤ) = (h₁ : ℤ) - δ - g 3 := by
    simpa [Z_UP, dot3, gUp] using D.hpqs
  have hpqs' : (D.p' * g 0 + D.q' * g 2 + D.s' * g 4 : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) - g 2 := by
    simpa [Z_DN, dot3, gDn] using D.hpqs'
  have hs0 := hS.step 0; have hs2 := hS.step 2
  -- (1) `p' = aK → P 0 ≤ β₁ + D.p`
  have h1 : D.p' = aK → ∀ P ∈ Z_UP g (F - δ), P 0 ≤ β₁ + D.p := by
    intro hp'eq P hPZ; by_contra hgt
    obtain ⟨_, _, x, r₁, hx1', _, _, _, hPeq⟩ := hexceed_up P hPZ (by omega)
    have hP0 := hPeq 0
    simp only [herzogVec3, ↓reduceIte, Matrix.cons_val_zero] at hP0
    have hI : ![bK, 0, 0] ∈ I_UP H g δ := by
      refine ⟨(D.q' + 1) * g 2 + D.s' * g 4, pair_lin_mem hS 2 4 _ _, ?_⟩
      simp only [W_UP, dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
      have eK0 : (aK : ℤ) * g 0 + bK * g 1 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_0.2.2
      have hKs_z : ((h₁ + K * δ : ℕ) : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) + δ := by
        exact_mod_cast (show h₁ + (K - 1) * δ + δ = h₁ + K * δ by omega).symm
      rw [hp'eq] at hpqs'; push_cast; linarith only [eK0, hpqs', hKs_z, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0]
    have hP0_ge : bK + 1 ≤ P 0 := by
      have hm1 := h61.2.1.1
      have : (minMult3 (gUp g) 0 : ℤ) ≤ (x : ℤ) * minMult3 (gUp g) 0 := by nlinarith only [hx1', hm1]
      linarith
    exact ((proposition_2_4_z3dual_proved hS).1.1 _).mp hI
      ⟨P, hPZ, fun i => by fin_cases i <;> simp <;> omega⟩
  -- (2) `p = b₁ → Q 0 ≤ β₁ + D.p'`
  have h2 : D.p = b₁ → ∀ Q ∈ Z_DN g (F + δ), Q 0 ≤ β₁ + D.p' := by
    intro hpeq Q hQZ; by_contra hgt
    obtain ⟨_, _, x', r'₀, hx'1, _, _, _, hQeq⟩ :=
      aa_dn_exceeding_corner hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2 hW1 hsum hQZ (by omega)
    have hQ0 := hQeq 0
    simp only [herzogVec3, ↓reduceIte, Matrix.cons_val_zero] at hQ0
    have hI : ![a₁, 0, 0] ∈ I_DN H g δ := by
      refine ⟨(D.q + 1) * g 3 + D.s * g 5, pair_lin_mem hS 3 5 _ _, ?_⟩
      simp only [W_DN, dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
      have e10 : (a₁ : ℤ) * g 0 + b₁ * g 1 = h₁ := by exact_mod_cast hrep1_0.2.2
      rw [hpeq] at hpqs; push_cast; linarith only [e10, hpqs, show (g 1 : ℤ) = g 0 + δ by exact_mod_cast hs0]
    have hQ0_ge : a₁ + 1 ≤ Q 0 := by
      have hm0 := h61.2.1.2.2.1
      have : (minMult3 (gDn g) 0 : ℤ) ≤ (x' : ℤ) * minMult3 (gDn g) 0 := by nlinarith only [hx'1, hm0]
      linarith
    exact ((proposition_2_4_z3dual_proved hS).1.2 _).mp hI
      ⟨Q, hQZ, fun i => by fin_cases i <;> simp <;> omega⟩
  -- (3) & (4) by `{0, 1} ↔ {4, 5}` swap (`aa_swap02`)!
  let g' := gSwap02 g
  have hS' : SixConstantStep H g' F δ := sixConstantStep_swap02 hS
  let D' := aa_swap02 hS D
  have hrep1_0' : IsUnwrappedRep6 g' 0 h₁ c₁ d₁ := swap02_rep0 hrep1_2
  have hrep1_2' : IsUnwrappedRep6 g' 2 h₁ a₁ b₁ := swap02_rep2 hrep1_0
  have hrepK_0' : IsUnwrappedRep6 g' 0 (h₁ + (K - 1) * δ) cK dK := swap02_rep0 hrepK_2
  have hrepK_2' : IsUnwrappedRep6 g' 2 (h₁ + (K - 1) * δ) aK bK := swap02_rep2 hrepK_0
  have hW1' : ((ε₁ * g' 1 + β₁ * g' 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g' 3 : ℤ) := by
    dsimp only [g']; rw [gSwap02_1, gSwap02_5, gSwap02_3]; push_cast at hW1 ⊢; linarith only [hW1]
  have h3 : D.s' = cK → ∀ P ∈ Z_UP g (F - δ), P 2 ≤ ε₁ + D.s := by
    intro hs'eq P hPZ; by_contra hgt
    obtain ⟨β'₀, ε'₀, _, _, _, huniq1', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hexceed'⟩ :=
      lemma_7_1_aa_setup_proved hS' D' hrep1_0' hrep1_2' hrepK_0' hrepK_2'
    have hβε' : ε₁ = β'₀ ∧ β₁ = ε'₀ := by
      have h := huniq1' ![0, ε₁, 0, 0, 0, β₁] (by unfold weightedDegree; rw [Fin.sum_univ_six]; simpa using hW1')
      exact ⟨by have t := h.2.1; simp at t; exact t, by have t := h.2.2.2.2.2; simp at t; exact t⟩
    have hP' : ![P 2, P 1, P 0] ∈ Z_UP g' (F - δ) := swap02_ZUP hPZ
    have hDp' : D'.p = D.s := rfl
    obtain ⟨_, _, x, r₁, hx1', _, _, _, hPeq⟩ := hexceed' _ hP' (by simp [hDp']; omega)
    have hP0 := hPeq 0; simp only [herzogVec3, ↓reduceIte, Matrix.cons_val_zero] at hP0
    have hm5_eq : minMult3 (gUp g') 0 = minMult3 (gUp g) 2 := swap02_minMult_up0 g
    have hI : ![0, 0, dK] ∈ I_UP H g δ := by
      refine ⟨D.p' * g 0 + (D.q' + 1) * g 2, pair_lin_mem hS 0 2 _ _, ?_⟩
      simp only [W_UP, dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, zero_mul, zero_add]
      have eK2 : (cK : ℤ) * g 4 + dK * g 5 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_2.2.2
      have hKs_z : ((h₁ + K * δ : ℕ) : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) + δ := by
        exact_mod_cast (show h₁ + (K - 1) * δ + δ = h₁ + K * δ by omega).symm
      rw [hs'eq] at hpqs'; push_cast; linarith only [eK2, hpqs', hKs_z, show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2]
    have hP2_ge : dK + 1 ≤ P 2 := by
      have hm5 := h61.2.1.2.1; rw [hm5_eq] at hP0
      have : (minMult3 (gUp g) 2 : ℤ) ≤ (x : ℤ) * minMult3 (gUp g) 2 := by nlinarith only [hx1', hm5]
      linarith
    exact ((proposition_2_4_z3dual_proved hS).1.1 _).mp hI ⟨P, hPZ, fun i => by fin_cases i <;> simp <;> omega⟩
  have h4 : D.s = d₁ → ∀ Q ∈ Z_DN g (F + δ), Q 2 ≤ ε₁ + D.s' := by
    intro hseq Q hQZ; by_contra hgt
    have hQ' : ![Q 2, Q 1, Q 0] ∈ Z_DN g' (F + δ) := swap02_ZDN hQZ
    have hDp'' : D'.p' = D.s' := rfl
    obtain ⟨_, _, x', r'₀, hx'1, _, _, _, hQeq⟩ :=
      aa_dn_exceeding_corner hS' D' hrep1_0' hrep1_2' hrepK_0' hrepK_2' hW1' (by omega) hQ' (by simp [hDp'']; omega)
    have hQ0 := hQeq 0; simp only [herzogVec3, ↓reduceIte, Matrix.cons_val_zero] at hQ0
    have hm4_eq : minMult3 (gDn g') 0 = minMult3 (gDn g) 2 := swap02_minMult_dn0 g
    have hI : ![0, 0, c₁] ∈ I_DN H g δ := by
      refine ⟨D.p * g 1 + (D.q + 1) * g 3, pair_lin_mem hS 1 3 _ _, ?_⟩
      simp only [W_DN, dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, zero_mul, zero_add]
      have e12 : (c₁ : ℤ) * g 4 + d₁ * g 5 = h₁ := by exact_mod_cast hrep1_2.2.2
      rw [hseq] at hpqs; push_cast; linarith only [e12, hpqs, show (g 5 : ℤ) = g 4 + δ by exact_mod_cast hs2]
    have hQ2_ge : c₁ + 1 ≤ Q 2 := by
      have hm4 := h61.2.1.2.2.2.1; rw [hm4_eq] at hQ0
      have : (minMult3 (gDn g) 2 : ℤ) ≤ (x' : ℤ) * minMult3 (gDn g) 2 := by nlinarith only [hx'1, hm4]
      linarith
    exact ((proposition_2_4_z3dual_proved hS).1.2 _).mp hI ⟨Q, hQZ, fun i => by fin_cases i <;> simp <;> omega⟩
  exact ⟨h1, h2, h3, h4⟩


end BresinskyB.Proofs.Sec7
