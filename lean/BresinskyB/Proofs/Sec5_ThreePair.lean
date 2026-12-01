/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import BresinskyB.Defs.Walks
import all Bresinsky.GeneratorGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Section 5: Sharp three-pair multiplicity (`M₃(H) ≤ 3`)

Proves Lemma 5.1 (single step-`δ` line, self-line involution, and no third-pair
wrap) and the upper-bound / single-contiguous-walk / center-lock half of Theorem 5.2
(`M₃(H) ≤ 3`), hypothesis-parametrized on Section 2 results (`theorem_2_2_nowrap`,
`corollary_2_3_nowrap_x`, and `lemma_2_5_axis_uncond`).
-/

@[expose] public section

namespace BresinskyB.Proofs.Sec5

open Bresinsky BresinskyB

/-! ### Exact upstream Section 2 hypothesis signatures -/

/-- Exact `k = 3` specialization of Theorem 2.2 (Universal No-Wrap). -/
abbrev Nowrap6Hyp : Prop :=
  ∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ},
    SixConstantStep H g F δ → ∀ {h : ℕ}, h ∈ H →
    (∀ u : Fin 6, u.val < 2 → ∀ v : Fin 6, 2 ≤ v.val → ¬ hasRosalesEdge g h u v) →
    (∃ v : Fin 6, 2 ≤ v.val ∧ IntMem H ((h : ℤ) - (g v : ℤ))) →
    ∀ a b : ℕ, a * g 0 + b * g 1 = h → a < cLo6 g 0 ∧ b < cHi6 g 0

/-- Exact B₁₂₃ unwrappedness conjunct of Corollary 2.3. -/
abbrev Cor23B123Hyp (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) : Prop :=
  ∀ h ∈ B123 g,
    (∃ x : ℕ, (x : ℤ) = W03 g F h ∧ IsUnwrapped6 g 2 x) ∧
    (∃ x : ℕ, (x : ℤ) = W05 g F h ∧ IsUnwrapped6 g 1 x) ∧
    (∃ x : ℕ, (x : ℤ) = W25 g F h ∧ IsUnwrapped6 g 0 x)

/-- Exact B₁₂₃ half of Lemma 2.5 (Unconditional Axis Bounds). -/
abbrev AxisB123Hyp (g : Fin 6 → ℕ) (δ : ℕ) : Prop :=
  ∀ {h₁ K : ℕ}, 2 ≤ K → IsContiguousWalk (B123 g) δ h₁ K →
    (∀ a₁ b₁ c₁ d₁ p v s : ℕ,
      IsUnwrappedRep6 g 0 h₁ a₁ b₁ → IsUnwrappedRep6 g 2 h₁ c₁ d₁ →
      ((p * g 1 + v * g 3 + s * g 5 : ℕ) : ℤ) = (h₁ : ℤ) - (δ : ℤ) →
      p ≤ b₁ ∧ s ≤ d₁ ∧
      ∀ c'₁ d'₁ : ℕ, IsUnwrappedRep6 g 1 h₁ c'₁ d'₁ → v ≤ d'₁) ∧
    (∀ aK bK cK dK p' v' s' : ℕ,
      IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK →
      IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK →
      p' * g 0 + v' * g 2 + s' * g 4 = h₁ + K * δ →
      p' ≤ aK ∧ s' ≤ cK ∧
      ∀ c'K d'K : ℕ, IsUnwrappedRep6 g 1 (h₁ + (K - 1) * δ) c'K d'K → v' ≤ c'K)

/-! ### Basic constant-step and Rosales-graph helpers -/

private theorem g_mem {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (i : Fin 6) : g i ∈ H := by
  rw [← hS.generates]
  exact AddSubmonoid.subset_closure ⟨i, rfl⟩

private theorem g_pos {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (i : Fin 6) : 0 < g i := by
  have hat : g i ∈ atoms H := by rw [hS.minimal]; exact ⟨i, rfl⟩
  exact Nat.pos_of_ne_zero hat.2.1

private theorem g_step0 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) : g 1 = g 0 + δ := hS.step 0

private theorem g_step1 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) : g 3 = g 2 + δ := hS.step 1

private theorem g_step2 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) : g 5 = g 4 + δ := hS.step 2

private theorem intMem_of_nat {H : AddSubmonoid ℕ} {n : ℕ} (hn : n ∈ H) :
    IntMem H (n : ℤ) := ⟨n, hn, rfl⟩

private theorem nat_mem_of_intMem {H : AddSubmonoid ℕ} {n : ℕ} (hn : IntMem H (n : ℤ)) :
    n ∈ H := by
  rcases hn with ⟨m, hm, hEq⟩
  have : m = n := by omega
  rwa [← this]

private theorem intMem_nat_iff {H : AddSubmonoid ℕ} {n : ℕ} :
    IntMem H (n : ℤ) ↔ n ∈ H :=
  ⟨nat_mem_of_intMem, intMem_of_nat⟩

private theorem linComb_mem {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (a b c d e f : ℕ) :
    a * g 0 + b * g 1 + c * g 2 + d * g 3 + e * g 4 + f * g 5 ∈ H := by
  have hm (n : ℕ) (i : Fin 6) : n * g i ∈ H := by
    simpa [nsmul_eq_mul] using H.nsmul_mem (g_mem hS i) n
  exact H.add_mem (H.add_mem (H.add_mem (H.add_mem (H.add_mem
    (hm a 0) (hm b 1)) (hm c 2)) (hm d 3)) (hm e 4)) (hm f 5)

private theorem pair_lin_mem {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (i j : Fin 6) (a b : ℕ) :
    a * g i + b * g j ∈ H := by
  have hm (n : ℕ) (k : Fin 6) : n * g k ∈ H := by
    simpa [nsmul_eq_mul] using H.nsmul_mem (g_mem hS k) n
  exact H.add_mem (hm a i) (hm b j)

private theorem mem_H_weightedDegree {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {n : ℕ} (hn : n ∈ H) :
    ∃ x : Fin 6 → ℕ, weightedDegree g x = n := by
  rw [← hS.generates] at hn
  exact (mem_closure_iff_weightedDegree g).mp hn

private theorem weightedDegree_fin6 (g x : Fin 6 → ℕ) :
    weightedDegree g x =
      x 0 * g 0 + x 1 * g 1 + x 2 * g 2 + x 3 * g 3 + x 4 * g 4 + x 5 * g 5 := by
  simp [weightedDegree, Fin.sum_univ_six]

private theorem signedFace_singleton_iff {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (h : ℕ) (i : Fin 6) :
    SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {i} ↔
      IntMem H ((h : ℤ) - (g i : ℤ)) := by
  simp [SignedDivisorFace, hS.generates]

private theorem signedFace_pair_iff {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (h : ℕ) {i j : Fin 6} (hij : i ≠ j) :
    SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {i, j} ↔
      IntMem H ((h : ℤ) - (g i : ℤ) - (g j : ℤ)) := by
  simp only [SignedDivisorFace, hS.generates, Finset.sum_pair hij]
  constructor <;> intro hm <;> convert hm using 1 <;> omega

private theorem hasRosalesEdge_iff {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (h : ℕ) {i j : Fin 6} (hij : i ≠ j) :
    hasRosalesEdge g h i j ↔ IntMem H ((h : ℤ) - (g i : ℤ) - (g j : ℤ)) := by
  simp [hasRosalesEdge, hij, signedFace_pair_iff hS h hij]

private theorem mem_compPartition_iff {e : ℕ} (g : Fin e → ℕ) (h : ℕ) (A : Finset (Fin e)) :
    A ∈ compPartition g h ↔
      ∃ C : (GeneratorGraph.graph g h).ConnectedComponent, compVertices g h C = A := by
  classical
  simp [compPartition]

private theorem compVertices_mem_iff {e : ℕ} (g : Fin e → ℕ) (h : ℕ)
    (C : (GeneratorGraph.graph g h).ConnectedComponent) (i : Fin e) :
    i ∈ compVertices g h C ↔
      ∃ hi : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {i},
        (GeneratorGraph.graph g h).connectedComponentMk ⟨i, hi⟩ = C := by
  classical
  simp [compVertices]

/-- Extract vertex membership and cross-pair edge nonexistence from `h ∈ B123 g`. -/
private theorem B123_spec {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hh : h ∈ B123 g) :
    h ∈ H ∧
    (∀ u : Fin 6, IntMem H ((h : ℤ) - (g u : ℤ))) ∧
    (∀ i j : Fin 3, i ≠ j → ∀ u ∈ matchedPair i, ∀ v ∈ matchedPair j,
      ¬ IntMem H ((h : ℤ) - (g u : ℤ) - (g v : ℤ))) := by
  have hpart : compPartition g h = {matchedPair 0, matchedPair 1, matchedPair 2} := hh
  have hpair_mem (i : Fin 3) : matchedPair i ∈ compPartition g h := by
    rw [hpart]
    fin_cases i <;> simp
  have hvert : ∀ u : Fin 6, IntMem H ((h : ℤ) - (g u : ℤ)) := by
    intro u
    let i : Fin 3 := ⟨u.val / 2, by omega⟩
    have hu : u ∈ matchedPair i := by
      fin_cases u <;> simp [i, matchedPair, matchedPairK]
    obtain ⟨C, hC⟩ := (mem_compPartition_iff g h _).mp (hpair_mem i)
    rw [← hC, compVertices_mem_iff] at hu
    obtain ⟨hi, _⟩ := hu
    exact (signedFace_singleton_iff hS h u).mp hi
  have hh_mem : h ∈ H := by
    obtain ⟨m, hm, hEq⟩ := hvert 0
    have : h = m + g 0 := by omega
    rw [this]
    exact H.add_mem hm (g_mem hS 0)
  refine ⟨hh_mem, hvert, ?_⟩
  intro i j hij u hu v hv hedge
  have huv : u ≠ v := by
    intro hEq
    subst hEq
    fin_cases u <;> fin_cases i <;> fin_cases j <;> simp [matchedPair, matchedPairK] at hij hu hv
  obtain ⟨Ci, hCi⟩ := (mem_compPartition_iff g h _).mp (hpair_mem i)
  obtain ⟨Cj, hCj⟩ := (mem_compPartition_iff g h _).mp (hpair_mem j)
  have hu' := hu; rw [← hCi, compVertices_mem_iff] at hu'
  have hv' := hv; rw [← hCj, compVertices_mem_iff] at hv'
  obtain ⟨hui, hCui⟩ := hu'
  obtain ⟨hvj, hCvj⟩ := hv'
  have hadj : (GeneratorGraph.graph g h).Adj ⟨u, hui⟩ ⟨v, hvj⟩ := by
    refine ⟨fun hEq => huv (congrArg Subtype.val hEq), ?_⟩
    exact (signedFace_pair_iff hS h huv).mpr hedge
  have hCiEqCj : Ci = Cj := by
    rw [← hCui, ← hCvj]
    exact SimpleGraph.ConnectedComponent.sound hadj.reachable
  have hpeq : matchedPair i = matchedPair j := by rw [← hCi, ← hCj, hCiEqCj]
  have hmemj : u ∈ matchedPair j := hpeq ▸ hu
  fin_cases u <;> fin_cases i <;> fin_cases j <;> simp [matchedPair, matchedPairK] at hij hu hmemj

/-- Sufficient condition for `h ∈ B123 g`: all 6 vertices present, all 3 intra-pair
edges present, and all cross-pair edges absent. -/
private theorem mem_B123_of_edges {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ}
    (hvert : ∀ u : Fin 6, IntMem H ((h : ℤ) - (g u : ℤ)))
    (hintra : ∀ i : Fin 3,
      IntMem H ((h : ℤ) - (g ⟨2 * i.val, by omega⟩ : ℤ) - (g ⟨2 * i.val + 1, by omega⟩ : ℤ)))
    (hno_cross : ∀ i j : Fin 3, i ≠ j → ∀ u ∈ matchedPair i, ∀ v ∈ matchedPair j,
      ¬ IntMem H ((h : ℤ) - (g u : ℤ) - (g v : ℤ))) :
    h ∈ B123 g := by
  classical
  have hface (u : Fin 6) : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {u} :=
    (signedFace_singleton_iff hS h u).mpr (hvert u)
  let pairOf (u : Fin 6) : Fin 3 := ⟨u.val / 2, by omega⟩
  have hmem_pairOf (w : Fin 6) : w ∈ matchedPair (pairOf w) := by
    fin_cases w <;> decide
  have hsame_of_adj {u v : GeneratorGraph.Vertex g h}
      (hadj : (GeneratorGraph.graph g h).Adj u v) : pairOf u.val = pairOf v.val := by
    by_contra hne
    have huv : u.val ≠ v.val := fun hEq => hadj.1 (Subtype.ext hEq)
    exact hno_cross (pairOf u.val) (pairOf v.val) hne u.val (hmem_pairOf u.val) v.val (hmem_pairOf v.val)
      ((signedFace_pair_iff hS h huv).mp hadj.2)
  have hsame_of_reach {u v : GeneratorGraph.Vertex g h}
      (hr : (GeneratorGraph.graph g h).Reachable u v) : pairOf u.val = pairOf v.val := by
    obtain ⟨w⟩ := hr
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hsame_of_adj hadj).trans ih
  have hreach_pair (i : Fin 3) :
      (GeneratorGraph.graph g h).Reachable
        ⟨⟨2 * i.val, by omega⟩, hface _⟩ ⟨⟨2 * i.val + 1, by omega⟩, hface _⟩ := by
    apply SimpleGraph.Adj.reachable
    have hne : (⟨2 * i.val, by omega⟩ : Fin 6) ≠ ⟨2 * i.val + 1, by omega⟩ := by
      fin_cases i <;> decide
    refine ⟨fun hEq => hne (congrArg Subtype.val hEq), ?_⟩
    exact (signedFace_pair_iff hS h hne).mpr (hintra i)
  have hcomp_eq (u : GeneratorGraph.Vertex g h) :
      compVertices g h ((GeneratorGraph.graph g h).connectedComponentMk u) =
        matchedPair (pairOf u.val) := by
    ext v
    rw [compVertices_mem_iff]
    constructor
    · rintro ⟨hv, hEq⟩
      have hr : (GeneratorGraph.graph g h).Reachable ⟨v, hv⟩ u :=
        SimpleGraph.ConnectedComponent.exact hEq
      have hp : pairOf v = pairOf u.val := hsame_of_reach hr
      rw [← hp]
      exact hmem_pairOf v
    · intro hv
      refine ⟨hface v, SimpleGraph.ConnectedComponent.sound ?_⟩
      have hpu : u.val ∈ matchedPair (pairOf u.val) := hmem_pairOf u.val
      set i := pairOf u.val
      have hreach_to_lo (w : Fin 6) (hw : w ∈ matchedPair i) :
          (GeneratorGraph.graph g h).Reachable ⟨w, hface w⟩
            ⟨⟨2 * i.val, by omega⟩, hface _⟩ := by
        simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact SimpleGraph.Reachable.rfl
        · exact (hreach_pair i).symm
      exact (hreach_to_lo v hv).trans (hreach_to_lo u.val hpu).symm
  show compPartition g h = {matchedPair 0, matchedPair 1, matchedPair 2}
  ext A
  rw [mem_compPartition_iff]
  constructor
  · rintro ⟨C, rfl⟩
    obtain ⟨u, rfl⟩ := C.exists_rep
    change compVertices g h ((GeneratorGraph.graph g h).connectedComponentMk u) ∈ _
    rw [hcomp_eq u]
    generalize pairOf u.val = p
    fin_cases p <;> simp
  · intro hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · refine ⟨(GeneratorGraph.graph g h).connectedComponentMk ⟨0, hface 0⟩, ?_⟩
      simpa [pairOf] using hcomp_eq ⟨0, hface 0⟩
    · refine ⟨(GeneratorGraph.graph g h).connectedComponentMk ⟨2, hface 2⟩, ?_⟩
      simpa [pairOf] using hcomp_eq ⟨2, hface 2⟩
    · refine ⟨(GeneratorGraph.graph g h).connectedComponentMk ⟨4, hface 4⟩, ?_⟩
      simpa [pairOf] using hcomp_eq ⟨4, hface 4⟩

/-! ### Pair-permutation invariance and unwrapped uniqueness -/

/-- Permuting the three matched pairs preserves `SixConstantStep`. -/
private theorem sixConstantStep_perm {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (σ : Equiv.Perm (Fin 3)) :
    SixConstantStep H (g ∘ symPerm σ false) F δ where
  hk := hS.hk
  finite_complement := hS.finite_complement
  injective := hS.injective.comp (symPerm σ false).injective
  generates := by
    rw [Set.range_comp, (symPerm σ false).range_eq_univ, Set.image_univ]
    exact hS.generates
  minimal := by
    rw [Set.range_comp, (symPerm σ false).range_eq_univ, Set.image_univ]
    exact hS.minimal
  symmetric := hS.symmetric
  hδ := hS.hδ
  step j := by
    have h0 : symPerm σ false ⟨2 * j.val, by omega⟩ = ⟨2 * (σ j).val, by omega⟩ := by
      fin_cases j <;> simp [symPerm]
    have h1 : symPerm σ false ⟨2 * j.val + 1, by omega⟩ = ⟨2 * (σ j).val + 1, by omega⟩ := by
      fin_cases j <;> simp [symPerm]
    change g (symPerm σ false ⟨2 * j.val + 1, by omega⟩) =
      g (symPerm σ false ⟨2 * j.val, by omega⟩) + δ
    rw [h0, h1]
    exact hS.step (σ j)

/-- Period identity `cLo * g_{2i} = cHi * g_{2i+1}`. -/
private theorem cLo_mul_eq_cHi_mul (g : Fin 6 → ℕ) (i : Fin 3) :
    cLo6 g i * g ⟨2 * i.val, by omega⟩ = cHi6 g i * g ⟨2 * i.val + 1, by omega⟩ := by
  unfold cLo6 cLo cHi6 cHi pairGcd
  set a := g ⟨2 * i.val, by omega⟩
  set b := g ⟨2 * i.val + 1, by omega⟩
  set d := Nat.gcd a b
  have ha : d ∣ a := Nat.gcd_dvd_left a b
  have hb : d ∣ b := Nat.gcd_dvd_right a b
  rcases ha with ⟨ka, hka⟩
  rcases hb with ⟨kb, hkb⟩
  by_cases hd : d = 0
  · simp [hd] at hka hkb; simp [hka, hkb]
  · have hda : a / d = ka := by rw [hka, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)]
    have hdb : b / d = kb := by rw [hkb, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)]
    rw [hda, hdb, hka, hkb]
    ring

/-- Coprimality of `cHi6 g i` and `cLo6 g i`. -/
private theorem coprime_cHi_cLo {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (i : Fin 3) :
    Nat.Coprime (cHi6 g i) (cLo6 g i) := by
  unfold cHi6 cHi cLo6 cLo pairGcd
  have hpos : 0 < Nat.gcd (g ⟨2 * i.val, by omega⟩) (g ⟨2 * i.val + 1, by omega⟩) :=
    Nat.gcd_pos_of_pos_left _ (g_pos hS _)
  exact Nat.coprime_div_gcd_div_gcd hpos

/-- `cHi6 g i < cLo6 g i` since `g_{2i+1} = g_{2i} + δ > g_{2i}`. -/
private theorem cHi_lt_cLo {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (i : Fin 3) :
    cHi6 g i < cLo6 g i := by
  have hmul := cLo_mul_eq_cHi_mul g i
  have hstep : g ⟨2 * i.val + 1, by omega⟩ = g ⟨2 * i.val, by omega⟩ + δ := hS.step i
  have hpos : 0 < g ⟨2 * i.val, by omega⟩ := g_pos hS _
  have hδ : 0 < δ := hS.hδ
  have hpos_hi : 0 < cHi6 g i := by
    unfold cHi6 cHi pairGcd
    exact Nat.div_pos (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ hpos)
  nlinarith

/-- Divisibility from `x * g_{2i} = y * g_{2i+1}` in `ℤ`: `cLo ∣ x` and `cHi ∣ y`. -/
private theorem cLo_cHi_dvd_of_mul_eq {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (i : Fin 3) {x y : ℤ}
    (hEq : x * (g ⟨2 * i.val, by omega⟩ : ℤ) = y * (g ⟨2 * i.val + 1, by omega⟩ : ℤ)) :
    ∃ k : ℤ, x = k * (cLo6 g i : ℤ) ∧ y = k * (cHi6 g i : ℤ) := by
  set a := g ⟨2 * i.val, by omega⟩
  set b := g ⟨2 * i.val + 1, by omega⟩
  set d := Nat.gcd a b
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (g_pos hS _)
  have ha : (a : ℤ) = (d : ℤ) * (cHi6 g i : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb : (b : ℤ) = (d : ℤ) * (cLo6 g i : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have hEq' : x * (cHi6 g i : ℤ) = y * (cLo6 g i : ℤ) := by
    have hd0 : (d : ℤ) ≠ 0 := by omega
    have : (d : ℤ) * (x * (cHi6 g i : ℤ)) = (d : ℤ) * (y * (cLo6 g i : ℤ)) := by
      calc (d : ℤ) * (x * (cHi6 g i : ℤ)) = x * ((d : ℤ) * (cHi6 g i : ℤ)) := by ring
        _ = x * (a : ℤ) := by rw [← ha]
        _ = y * (b : ℤ) := hEq
        _ = y * ((d : ℤ) * (cLo6 g i : ℤ)) := by rw [hb]
        _ = (d : ℤ) * (y * (cLo6 g i : ℤ)) := by ring
    exact mul_left_cancel₀ hd0 this
  have hcop : IsCoprime (cHi6 g i : ℤ) (cLo6 g i : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr (coprime_cHi_cLo hS i))
  have hdvd : (cLo6 g i : ℤ) ∣ x := by
    have h1 : (cLo6 g i : ℤ) ∣ x * (cHi6 g i : ℤ) := ⟨y, by linarith⟩
    exact hcop.symm.dvd_of_dvd_mul_right h1
  rcases hdvd with ⟨k, hk⟩
  refine ⟨k, by linarith, ?_⟩
  have hlo0 : (cLo6 g i : ℤ) ≠ 0 := by
    have := cHi_lt_cLo hS i; omega
  have : (cLo6 g i : ℤ) * (k * (cHi6 g i : ℤ)) = (cLo6 g i : ℤ) * y := by
    calc (cLo6 g i : ℤ) * (k * (cHi6 g i : ℤ)) = (cLo6 g i * k) * (cHi6 g i : ℤ) := by ring
      _ = x * (cHi6 g i : ℤ) := by rw [← hk]
      _ = y * (cLo6 g i : ℤ) := hEq'
      _ = (cLo6 g i : ℤ) * y := by ring
  exact (mul_left_cancel₀ hlo0 this).symm

/-- Uniqueness of unwrapped pair representations. -/
private theorem unwrapped_unique {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (i : Fin 3) {x a₁ b₁ a₂ b₂ : ℕ}
    (h1 : IsUnwrappedRep6 g i x a₁ b₁) (h2 : IsUnwrappedRep6 g i x a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hEq : ((a₁ : ℤ) - (a₂ : ℤ)) * (g ⟨2 * i.val, by omega⟩ : ℤ) =
      ((b₂ : ℤ) - (b₁ : ℤ)) * (g ⟨2 * i.val + 1, by omega⟩ : ℤ) := by
    have h1' : (a₁ : ℤ) * g ⟨2 * i.val, by omega⟩ + (b₁ : ℤ) * g ⟨2 * i.val + 1, by omega⟩ = x := by
      exact_mod_cast h1.2.2
    have h2' : (a₂ : ℤ) * g ⟨2 * i.val, by omega⟩ + (b₂ : ℤ) * g ⟨2 * i.val + 1, by omega⟩ = x := by
      exact_mod_cast h2.2.2
    linarith
  obtain ⟨k, hk1, hk2⟩ := cLo_cHi_dvd_of_mul_eq hS i hEq
  have ha1 : (a₁ : ℤ) < (cLo6 g i : ℤ) := by exact_mod_cast h1.1
  have ha2 : (a₂ : ℤ) < (cLo6 g i : ℤ) := by exact_mod_cast h2.1
  have hk0 : k = 0 := by nlinarith
  rw [hk0, zero_mul] at hk1 hk2
  omega

/-- No-wrap applied to any matched pair `i : Fin 3` via `symPerm (swapPair0 i) false`. -/
private theorem nowrap_pair {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (hNowrap : Nowrap6Hyp) (i : Fin 3) {h : ℕ} (hh : h ∈ H)
    (hno_cross : ∀ u ∈ matchedPair i, ∀ v : Fin 6, v ∉ matchedPair i →
      ¬ IntMem H ((h : ℤ) - (g u : ℤ) - (g v : ℤ)))
    (hout : ∃ v : Fin 6, v ∉ matchedPair i ∧ IntMem H ((h : ℤ) - (g v : ℤ))) :
    ∀ a b : ℕ, a * g ⟨2 * i.val, by omega⟩ + b * g ⟨2 * i.val + 1, by omega⟩ = h →
      IsUnwrappedRep6 g i h a b := by
  let σ := swapPair0 i
  let g' := g ∘ symPerm σ false
  have hS' : SixConstantStep H g' F δ := sixConstantStep_perm hS σ
  have hperm0 : symPerm σ false 0 = ⟨2 * i.val, by omega⟩ := by
    fin_cases i <;> decide
  have hperm1 : symPerm σ false 1 = ⟨2 * i.val + 1, by omega⟩ := by
    fin_cases i <;> decide
  have hmem_iff (u : Fin 6) : u.val < 2 ↔ symPerm σ false u ∈ matchedPair i := by
    fin_cases i <;> fin_cases u <;> decide
  have hno_cross' : ∀ u : Fin 6, u.val < 2 → ∀ v : Fin 6, 2 ≤ v.val →
      ¬ hasRosalesEdge g' h u v := by
    intro u hu v hv hedge
    have huv : u ≠ v := by intro hEq; subst hEq; omega
    have hm := (hasRosalesEdge_iff hS' h huv).mp hedge
    have hu' : symPerm σ false u ∈ matchedPair i := (hmem_iff u).mp hu
    have hv' : symPerm σ false v ∉ matchedPair i := by
      intro hmem; have := (hmem_iff v).mpr hmem; omega
    exact hno_cross _ hu' _ hv' hm
  have hout' : ∃ v : Fin 6, 2 ≤ v.val ∧ IntMem H ((h : ℤ) - (g' v : ℤ)) := by
    obtain ⟨v, hv, hvm⟩ := hout
    refine ⟨(symPerm σ false).symm v, ?_, ?_⟩
    · by_contra hlt
      have hlt' : ((symPerm σ false).symm v).val < 2 := by omega
      have := (hmem_iff ((symPerm σ false).symm v)).mp hlt'
      simp at this
      exact hv this
    · simpa [g'] using hvm
  intro a b hab
  have hab' : a * g' 0 + b * g' 1 = h := by
    simpa [g', hperm0, hperm1] using hab
  obtain ⟨ha, hb⟩ := hNowrap hS' hh hno_cross' hout' a b hab'
  have hlo : cLo6 g' 0 = cLo6 g i := by
    unfold cLo6 cLo pairGcd
    change g' 1 / Nat.gcd (g' 0) (g' 1) = _
    simp [g', hperm0, hperm1]
  have hhi : cHi6 g' 0 = cHi6 g i := by
    unfold cHi6 cHi pairGcd
    change g' 0 / Nat.gcd (g' 0) (g' 1) = _
    simp [g', hperm0, hperm1]
  exact ⟨by change a < cLo6 g i; rw [← hlo]; exact ha, by change b < cHi6 g i; rw [← hhi]; exact hb, hab⟩

/-- If `h ∈ H` has `h - g_{2i} ∈ H`, `h - g_{2i+1} ∈ H`, no cross-edges out of
`matchedPair i`, and an outside generator `g_v` with `h - g_v ∈ H`, then `h` has
a unique unwrapped representation `a g_{2i} + b g_{2i+1}` with `a, b ≥ 1`. -/
private theorem exists_pos_unwrapped_pair {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (hNowrap : Nowrap6Hyp) (i : Fin 3) {h : ℕ} (hh : h ∈ H)
    (h0 : IntMem H ((h : ℤ) - (g ⟨2 * i.val, by omega⟩ : ℤ)))
    (h1 : IntMem H ((h : ℤ) - (g ⟨2 * i.val + 1, by omega⟩ : ℤ)))
    (hno_cross : ∀ u ∈ matchedPair i, ∀ v : Fin 6, v ∉ matchedPair i →
      ¬ IntMem H ((h : ℤ) - (g u : ℤ) - (g v : ℤ)))
    (hout : ∃ v : Fin 6, v ∉ matchedPair i ∧ IntMem H ((h : ℤ) - (g v : ℤ))) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ IsUnwrappedRep6 g i h a b := by
  have rep_of_sub (u : Fin 6) (hu : u ∈ matchedPair i)
      (hsub : IntMem H ((h : ℤ) - (g u : ℤ))) :
      ∃ a b : ℕ,
        (u = ⟨2 * i.val, by omega⟩ → 1 ≤ a) ∧
        (u = ⟨2 * i.val + 1, by omega⟩ → 1 ≤ b) ∧
        a * g ⟨2 * i.val, by omega⟩ + b * g ⟨2 * i.val + 1, by omega⟩ = h := by
    obtain ⟨m, hm, hmEq⟩ := hsub
    obtain ⟨x, hx⟩ := mem_H_weightedDegree hS hm
    have hx_zero : ∀ v : Fin 6, v ∉ matchedPair i → x v = 0 := by
      intro v hv
      by_contra hne
      have hpos : 1 ≤ x v := Nat.pos_of_ne_zero hne
      have hgv : g v ≤ m := by
        calc g v = 1 * g v := (Nat.one_mul _).symm
          _ ≤ x v * g v := Nat.mul_le_mul_right _ hpos
          _ ≤ weightedDegree g x :=
            Finset.single_le_sum (f := fun j => x j * g j) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ v)
          _ = m := hx
      have hmem : m - g v ∈ H := by
        let y : Fin 6 → ℕ := fun j => if j = v then x j - 1 else x j
        have hy : weightedDegree g y + g v = weightedDegree g x := by
          have : weightedDegree g x = ∑ j ∈ Finset.univ.erase v, x j * g j + x v * g v := by
            rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_comm]
          have hy' : weightedDegree g y = ∑ j ∈ Finset.univ.erase v, x j * g j + (x v - 1) * g v := by
            rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_comm]
            congr 1
            · apply Finset.sum_congr rfl
              intro j hj
              simp [y, Finset.ne_of_mem_erase hj]
            · simp [y]
          rw [this, hy']
          have := Nat.sub_add_cancel hpos
          calc ∑ j ∈ Finset.univ.erase v, x j * g j + (x v - 1) * g v + g v
              = ∑ j ∈ Finset.univ.erase v, x j * g j + ((x v - 1) + 1) * g v := by ring
            _ = ∑ j ∈ Finset.univ.erase v, x j * g j + x v * g v := by rw [this]
        have : m - g v = weightedDegree g y := by omega
        rw [this, ← hS.generates]
        exact (mem_closure_iff_weightedDegree g).mpr ⟨y, rfl⟩
      apply hno_cross u hu v hv
      exact ⟨m - g v, hmem, by omega⟩
    let i0 : Fin 6 := ⟨2 * i.val, by omega⟩
    let i1 : Fin 6 := ⟨2 * i.val + 1, by omega⟩
    have hm_sum : m = x i0 * g i0 + x i1 * g i1 := by
      rw [← hx, weightedDegree_fin6]
      fin_cases i
      · have h2 := hx_zero 2 (by decide); have h3 := hx_zero 3 (by decide)
        have h4 := hx_zero 4 (by decide); have h5 := hx_zero 5 (by decide)
        simp [i0, i1, h2, h3, h4, h5]
      · have h0' := hx_zero 0 (by decide); have h1' := hx_zero 1 (by decide)
        have h4 := hx_zero 4 (by decide); have h5 := hx_zero 5 (by decide)
        simp [i0, i1, h0', h1', h4, h5]
      · have h0' := hx_zero 0 (by decide); have h1' := hx_zero 1 (by decide)
        have h2 := hx_zero 2 (by decide); have h3 := hx_zero 3 (by decide)
        simp [i0, i1, h0', h1', h2, h3]
    have hne01 : i0 ≠ i1 := by intro hEq; fin_cases i <;> simp [i0, i1] at hEq
    simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · refine ⟨x i0 + 1, x i1, fun _ => by omega, fun hEq => (hne01 hEq).elim, ?_⟩
      change (x i0 + 1) * g i0 + x i1 * g i1 = h
      have hnat : h = m + g i0 := by
        change (m : ℤ) = (h : ℤ) - (g i0 : ℤ) at hmEq; omega
      rw [hnat, hm_sum]; ring
    · refine ⟨x i0, x i1 + 1, fun hEq => (hne01 hEq.symm).elim, fun _ => by omega, ?_⟩
      change x i0 * g i0 + (x i1 + 1) * g i1 = h
      have hnat : h = m + g i1 := by
        change (m : ℤ) = (h : ℤ) - (g i1 : ℤ) at hmEq; omega
      rw [hnat, hm_sum]; ring
  obtain ⟨a₁, b₁, ha₁, _, hEq₁⟩ := rep_of_sub ⟨2 * i.val, by omega⟩
    (by simp [matchedPair, matchedPairK]) h0
  obtain ⟨a₂, b₂, _, hb₂, hEq₂⟩ := rep_of_sub ⟨2 * i.val + 1, by omega⟩
    (by simp [matchedPair, matchedPairK]) h1
  have hu₁ := nowrap_pair hS hNowrap i hh hno_cross hout a₁ b₁ hEq₁
  have hu₂ := nowrap_pair hS hNowrap i hh hno_cross hout a₂ b₂ hEq₂
  obtain ⟨rfl, rfl⟩ := unwrapped_unique hS i hu₁ hu₂
  exact ⟨a₁, b₁, ha₁ rfl, hb₂ rfl, hu₁⟩

/-- Every `h ∈ B123 g` has positive unique unwrapped representations on all three pairs. -/
private theorem B123_unwrapped_reps {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (hNowrap : Nowrap6Hyp) {h : ℕ} (hh : h ∈ B123 g) (i : Fin 3) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ IsUnwrappedRep6 g i h a b := by
  obtain ⟨hh_mem, hvert, hno_cross⟩ := B123_spec hS hh
  have hout : ∃ v : Fin 6, v ∉ matchedPair i ∧ IntMem H ((h : ℤ) - (g v : ℤ)) := by
    fin_cases i
    · exact ⟨2, by decide, hvert 2⟩
    · exact ⟨0, by decide, hvert 0⟩
    · exact ⟨0, by decide, hvert 0⟩
  have hnc : ∀ u ∈ matchedPair i, ∀ v : Fin 6, v ∉ matchedPair i →
      ¬ IntMem H ((h : ℤ) - (g u : ℤ) - (g v : ℤ)) := by
    intro u hu v hv
    let j : Fin 3 := ⟨v.val / 2, by omega⟩
    have hvj : v ∈ matchedPair j := by
      fin_cases v <;> simp [j, matchedPair, matchedPairK]
    have hij : i ≠ j := by
      intro hEq; subst hEq; exact hv hvj
    exact hno_cross i j hij u hu v hvj
  exact exists_pos_unwrapped_pair hS hNowrap i hh_mem (hvert _) (hvert _) hnc hout

/-! ### Generalized Same-Orientation Walk Lock (handles both `h, h' ∈ B123` and `(h, H*(h))`) -/

set_option maxHeartbeats 400000 in
/-- If `h = a g₀ + b g₁ = c g₂ + d g₃` (unwrapped, `a, b, c, d ≥ 1`, no `{0,1}`--`{2,3}`
cross-edges) and `h' = a' g₀ + b' g₁ = c' g₂ + d' g₃` (unwrapped, `a', c' ≥ 1`, no
non-pure-UP `{0,1}`--`{2,3}` cross-edges, i.e., `(0,2), (0,3), (1,2)` absent) share
the same strict orientation on `{0, 1}` and `{2, 3}`, then `h' - h = s δ` with linear
shifts on both pairs (`a' = a - s, b' = b + s, c' = c - s, d' = d + s`). -/
private theorem same_orient_lock_01_23 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ)
    {h h' a b c d a' b' c' d' : ℕ}
    (hab : IsUnwrappedRep6 g 0 h a b) (hcd : IsUnwrappedRep6 g 1 h c d)
    (hb'_lt : b' < cHi6 g 0) (hab'_eq : a' * g 0 + b' * g 1 = h')
    (hd'_lt : d' < cHi6 g 1) (hcd'_eq : c' * g 2 + d' * g 3 = h')
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (ha'1 : 1 ≤ a') (hc'1 : 1 ≤ c')
    (h_nc : ∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair 1,
      ¬ IntMem H ((h : ℤ) - (g u : ℤ) - (g v : ℤ)))
    (h'_nc02 : ¬ IntMem H ((h' : ℤ) - (g 0 : ℤ) - (g 2 : ℤ)))
    (h'_nc03 : ¬ IntMem H ((h' : ℤ) - (g 0 : ℤ) - (g 3 : ℤ)))
    (h'_nc12 : ¬ IntMem H ((h' : ℤ) - (g 1 : ℤ) - (g 2 : ℤ)))
    (hor : (a' < a ∧ b < b' ∧ c' < c ∧ d < d') ∨
           (a < a' ∧ b' < b ∧ c < c' ∧ d' < d)) :
    ∃ s : ℤ,
      (h' : ℤ) - (h : ℤ) = s * (δ : ℤ) ∧
      (a' : ℤ) = (a : ℤ) - s ∧ (b' : ℤ) = (b : ℤ) + s ∧
      (c' : ℤ) = (c : ℤ) - s ∧ (d' : ℤ) = (d : ℤ) + s := by
  have hs0 : (g 1 : ℤ) = (g 0 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step0 hS
  have hs1 : (g 3 : ℤ) = (g 2 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step1 hS
  have hδ : (0 : ℤ) < (δ : ℤ) := by exact_mod_cast hS.hδ
  have hg0 : (0 : ℤ) < (g 0 : ℤ) := by exact_mod_cast g_pos hS 0
  have hg1 : (0 : ℤ) < (g 1 : ℤ) := by exact_mod_cast g_pos hS 1
  have hg2 : (0 : ℤ) < (g 2 : ℤ) := by exact_mod_cast g_pos hS 2
  have hg3 : (0 : ℤ) < (g 3 : ℤ) := by exact_mod_cast g_pos hS 3
  have hh0 : (a : ℤ) * g 0 + (b : ℤ) * g 1 = h := by exact_mod_cast hab.2.2
  have hh1 : (c : ℤ) * g 2 + (d : ℤ) * g 3 = h := by exact_mod_cast hcd.2.2
  have hh'0 : (a' : ℤ) * g 0 + (b' : ℤ) * g 1 = h' := by exact_mod_cast hab'_eq
  have hh'1 : (c' : ℤ) * g 2 + (d' : ℤ) * g 3 = h' := by exact_mod_cast hcd'_eq
  have hnc02 : ¬ IntMem H ((h : ℤ) - g 0 - g 2) := h_nc 0 (by decide) 2 (by decide)
  have hnc03 : ¬ IntMem H ((h : ℤ) - g 0 - g 3) := h_nc 0 (by decide) 3 (by decide)
  have hnc12 : ¬ IntMem H ((h : ℤ) - g 1 - g 2) := h_nc 1 (by decide) 2 (by decide)
  have hnc13 : ¬ IntMem H ((h : ℤ) - g 1 - g 3) := h_nc 1 (by decide) 3 (by decide)
  -- Helper: forbidden `(i, j)` edge in `x` from nonnegative coefficients
  have mk_edge {x : ℕ} {u v : Fin 6} {r0 r1 r2 r3 : ℕ}
      (hEq : (r0 : ℤ) * g 0 + (r1 : ℤ) * g 1 + (r2 : ℤ) * g 2 + (r3 : ℤ) * g 3 =
        (x : ℤ) - (g u : ℤ) - (g v : ℤ)) :
      IntMem H ((x : ℤ) - (g u : ℤ) - (g v : ℤ)) := by
    refine ⟨r0 * g 0 + r1 * g 1 + r2 * g 2 + r3 * g 3, ?_, ?_⟩
    · simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS r0 r1 r2 r3 0 0
    · push_cast; linarith
  rcases hor with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
  · -- Direction 1: `a' < a, b < b', c' < c, d < d'`
    set k₁ := a - a'
    set k₂ := b' - b
    set m₁ := c - c'
    set m₂ := d' - d
    have hk1_pos : 1 ≤ k₁ := by omega
    have hk2_pos : 1 ≤ k₂ := by omega
    have hm1_pos : 1 ≤ m₁ := by omega
    have hm2_pos : 1 ≤ m₂ := by omega
    have hk1_lt : k₁ < a := by omega
    have hm1_lt : m₁ < c := by omega
    have hk2_lt : k₂ < b' := by omega
    have hm2_lt : m₂ < d' := by omega
    have hdiff0 : (h' : ℤ) - (h : ℤ) = (k₂ : ℤ) * g 1 - (k₁ : ℤ) * g 0 := by
      have e1 : (k₁ : ℤ) = (a : ℤ) - a' := by omega
      have e2 : (k₂ : ℤ) = (b' : ℤ) - b := by omega
      rw [e1, e2]; linarith only [hh0, hh'0]
    have hdiff1 : (h' : ℤ) - (h : ℤ) = (m₂ : ℤ) * g 3 - (m₁ : ℤ) * g 2 := by
      have e1 : (m₁ : ℤ) = (c : ℤ) - c' := by omega
      have e2 : (m₂ : ℤ) = (d' : ℤ) - d := by omega
      rw [e1, e2]; linarith only [hh1, hh'1]
    -- Rule out `k₂ > k₁ ∧ m₂ > m₁`
    have hnot_gt : ¬ (k₁ < k₂ ∧ m₁ < m₂) := by
      rintro ⟨hgt1, hgt2⟩
      by_cases hkc : k₁ < c
      · apply h'_nc12
        exact mk_edge (r0 := 0) (r1 := k₂ - k₁ - 1) (r2 := c - k₁ - 1) (r3 := d + k₁) (by
          have _hc0 : ((k₂ - k₁ - 1 : ℕ) : ℤ) = (k₂ : ℤ) - k₁ - 1 := by omega
          have _hc1 : ((c - k₁ - 1 : ℕ) : ℤ) = (c : ℤ) - k₁ - 1 := by omega
          push_cast; rw [_hc0, _hc1]; simp only [hs0, hs1] at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; ring_nf at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; linarith only [hdiff0, hdiff1, hh0, hh1, hh'0, hh'1])
      · have hma : m₁ < a := by omega
        apply h'_nc03
        exact mk_edge (r0 := a - m₁ - 1) (r1 := b + m₁) (r2 := 0) (r3 := m₂ - m₁ - 1) (by
          have _hc0 : ((a - m₁ - 1 : ℕ) : ℤ) = (a : ℤ) - m₁ - 1 := by omega
          have _hc1 : ((m₂ - m₁ - 1 : ℕ) : ℤ) = (m₂ : ℤ) - m₁ - 1 := by omega
          push_cast; rw [_hc0, _hc1]; simp only [hs0, hs1] at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; ring_nf at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; linarith only [hdiff0, hdiff1, hh0, hh1, hh'0, hh'1])
    -- Rule out `k₂ < k₁ ∧ m₂ < m₁`
    have hnot_lt : ¬ (k₂ < k₁ ∧ m₂ < m₁) := by
      rintro ⟨hlt1, hlt2⟩
      by_cases hkd : k₂ ≤ d'
      · apply hnc02
        exact mk_edge (r0 := k₁ - k₂ - 1) (r1 := 0) (r2 := c' + k₂ - 1) (r3 := d' - k₂) (by
          have _hc0 : ((k₁ - k₂ - 1 : ℕ) : ℤ) = (k₁ : ℤ) - k₂ - 1 := by omega
          have _hc1 : ((c' + k₂ - 1 : ℕ) : ℤ) = (c' : ℤ) + k₂ - 1 := by omega
          have _hc2 : ((d' - k₂ : ℕ) : ℤ) = (d' : ℤ) - k₂ := by omega
          push_cast; rw [_hc0, _hc1, _hc2]; simp only [hs0, hs1] at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; ring_nf at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; linarith only [hdiff0, hdiff1, hh0, hh1, hh'0, hh'1])
      · have hmb : m₂ ≤ b' := by omega
        apply hnc02
        exact mk_edge (r0 := a' + m₂ - 1) (r1 := b' - m₂) (r2 := m₁ - m₂ - 1) (r3 := 0) (by
          have _hc0 : ((a' + m₂ - 1 : ℕ) : ℤ) = (a' : ℤ) + m₂ - 1 := by omega
          have _hc1 : ((b' - m₂ : ℕ) : ℤ) = (b' : ℤ) - m₂ := by omega
          have _hc2 : ((m₁ - m₂ - 1 : ℕ) : ℤ) = (m₁ : ℤ) - m₂ - 1 := by omega
          push_cast; rw [_hc0, _hc1, _hc2]; simp only [hs0, hs1] at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; ring_nf at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; linarith only [hdiff0, hdiff1, hh0, hh1, hh'0, hh'1])
    -- Rule out `k₁ ≤ k₂ ∧ m₂ ≤ m₁ ∧ ¬ (k₁ = k₂ ∧ m₁ = m₂)`
    have hnot_mix1 : ¬ (k₁ ≤ k₂ ∧ m₂ ≤ m₁ ∧ ¬ (k₁ = k₂ ∧ m₁ = m₂)) := by
      rintro ⟨h1, h2, hne⟩
      have hpos_rhs : (0 : ℤ) < ((k₂ : ℤ) - k₁) * g 1 + ((m₁ : ℤ) - m₂) * g 2 := by
        have : k₁ < k₂ ∨ m₂ < m₁ := by omega
        rcases this with hlt | hlt <;> nlinarith only [hlt, h1, h2, hg0, hg1, hg2, hg3]
      have hrel : ((m₂ : ℤ) - k₁) * (δ : ℤ) = ((k₂ : ℤ) - k₁) * g 1 + ((m₁ : ℤ) - m₂) * g 2 := by
        simp only [hs0, hs1] at hdiff0 hdiff1 ⊢; ring_nf at hdiff0 hdiff1 ⊢; linarith only [hdiff0, hdiff1]
      have hmk_pos : k₁ < m₂ := by nlinarith only [hrel, hpos_rhs, hδ]
      have hmk_lt_d' : m₂ - k₁ < d' := by omega
      have hsub_eq : ((m₂ - k₁ : ℕ) : ℤ) * g 3 =
          ((m₁ - k₁ : ℕ) : ℤ) * g 2 + ((k₂ - k₁ : ℕ) : ℤ) * g 1 := by
        have _hc0 : ((m₂ - k₁ : ℕ) : ℤ) = (m₂ : ℤ) - k₁ := by omega
        have _hc1 : ((m₁ - k₁ : ℕ) : ℤ) = (m₁ : ℤ) - k₁ := by omega
        have _hc2 : ((k₂ - k₁ : ℕ) : ℤ) = (k₂ : ℤ) - k₁ := by omega
        simp only [_hc0, _hc1, _hc2, hs0, hs1] at hrel ⊢; ring_nf at hrel ⊢; linarith only [hrel]
      by_cases hklt : k₁ < k₂
      · apply h'_nc12
        exact mk_edge (r0 := 0) (r1 := k₂ - k₁ - 1) (r2 := c' + (m₁ - k₁) - 1)
          (r3 := d' - (m₂ - k₁)) (by
          have _hc0 : ((k₂ - k₁ - 1 : ℕ) : ℤ) = (k₂ : ℤ) - k₁ - 1 := by omega
          have _hc1 : ((c' + (m₁ - k₁) - 1 : ℕ) : ℤ) = (c' : ℤ) + (m₁ : ℤ) - k₁ - 1 := by omega
          have _hc2 : ((d' - (m₂ - k₁) : ℕ) : ℤ) = (d' : ℤ) - ((m₂ : ℤ) - k₁) := by omega
          push_cast; rw [_hc0, _hc1, _hc2]; simp only [hs0, hs1] at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; ring_nf at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; linarith only [hdiff0, hdiff1, hh0, hh1, hh'0, hh'1])
      · have hkeq : k₁ = k₂ := by omega
        have hmul : ((m₁ - k₁ : ℕ) : ℤ) * g 2 = ((m₂ - k₁ : ℕ) : ℤ) * g 3 := by
          have : k₂ - k₁ = 0 := by omega
          rw [this] at hsub_eq; simp at hsub_eq; linarith
        obtain ⟨q, _, hq2⟩ := cLo_cHi_dvd_of_mul_eq hS 1 hmul
        have hlt_cHi : ((m₂ - k₁ : ℕ) : ℤ) < (cHi6 g 1 : ℤ) := by
          omega
        have hpos_z : (0 : ℤ) < ((m₂ - k₁ : ℕ) : ℤ) := by omega
        have hq_pos : 1 ≤ q := by nlinarith only [hq2, hpos_z, hlt_cHi]
        nlinarith only [hq2, hlt_cHi, hq_pos]
    -- Rule out `k₂ ≤ k₁ ∧ m₁ ≤ m₂ ∧ ¬ (k₁ = k₂ ∧ m₁ = m₂)` (symmetric!)
    have hnot_mix2 : ¬ (k₂ ≤ k₁ ∧ m₁ ≤ m₂ ∧ ¬ (k₁ = k₂ ∧ m₁ = m₂)) := by
      rintro ⟨h1, h2, hne⟩
      have hpos_rhs : (0 : ℤ) < ((m₂ : ℤ) - m₁) * g 3 + ((k₁ : ℤ) - k₂) * g 0 := by
        have : m₁ < m₂ ∨ k₂ < k₁ := by omega
        rcases this with hlt | hlt <;> nlinarith only [hlt, h1, h2, hg0, hg1, hg2, hg3]
      have hrel : ((k₂ : ℤ) - m₁) * (δ : ℤ) = ((m₂ : ℤ) - m₁) * g 3 + ((k₁ : ℤ) - k₂) * g 0 := by
        simp only [hs0, hs1] at hdiff0 hdiff1 ⊢; ring_nf at hdiff0 hdiff1 ⊢; linarith only [hdiff0, hdiff1]
      have hkm_pos : m₁ < k₂ := by nlinarith only [hrel, hpos_rhs, hδ]
      have hsub_eq : ((k₂ - m₁ : ℕ) : ℤ) * g 1 =
          ((k₁ - m₁ : ℕ) : ℤ) * g 0 + ((m₂ - m₁ : ℕ) : ℤ) * g 3 := by
        have _hc0 : ((k₂ - m₁ : ℕ) : ℤ) = (k₂ : ℤ) - m₁ := by omega
        have _hc1 : ((k₁ - m₁ : ℕ) : ℤ) = (k₁ : ℤ) - m₁ := by omega
        have _hc2 : ((m₂ - m₁ : ℕ) : ℤ) = (m₂ : ℤ) - m₁ := by omega
        simp only [_hc0, _hc1, _hc2, hs0, hs1] at hrel ⊢; ring_nf at hrel ⊢; linarith only [hrel]
      by_cases hmlt : m₁ < m₂
      · apply h'_nc03
        exact mk_edge (r0 := a' + (k₁ - m₁) - 1) (r1 := b' - (k₂ - m₁)) (r2 := 0)
          (r3 := m₂ - m₁ - 1) (by
          have _hc0 : ((a' + (k₁ - m₁) - 1 : ℕ) : ℤ) = (a' : ℤ) + (k₁ : ℤ) - m₁ - 1 := by omega
          have _hc1 : ((b' - (k₂ - m₁) : ℕ) : ℤ) = (b' : ℤ) - ((k₂ : ℤ) - m₁) := by omega
          have _hc2 : ((m₂ - m₁ - 1 : ℕ) : ℤ) = (m₂ : ℤ) - m₁ - 1 := by omega
          push_cast; rw [_hc0, _hc1, _hc2]; simp only [hs0, hs1] at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; ring_nf at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; linarith only [hdiff0, hdiff1, hh0, hh1, hh'0, hh'1])
      · have hmul : ((k₁ - m₁ : ℕ) : ℤ) * g 0 = ((k₂ - m₁ : ℕ) : ℤ) * g 1 := by
          have : m₂ - m₁ = 0 := by omega
          rw [this] at hsub_eq; simp at hsub_eq; linarith
        obtain ⟨q, _, hq2⟩ := cLo_cHi_dvd_of_mul_eq hS 0 hmul
        have hlt_cHi : ((k₂ - m₁ : ℕ) : ℤ) < (cHi6 g 0 : ℤ) := by
          omega
        have hpos_z : (0 : ℤ) < ((k₂ - m₁ : ℕ) : ℤ) := by omega
        have hq_pos : 1 ≤ q := by nlinarith only [hq2, hpos_z, hlt_cHi]
        nlinarith only [hq2, hlt_cHi, hq_pos]
    have hk_eq : k₁ = k₂ := by omega
    have hm_eq : m₁ = m₂ := by omega
    have hkm : k₁ = m₁ := by
      have : (k₁ : ℤ) * (δ : ℤ) = (m₁ : ℤ) * (δ : ℤ) := by
        have hk' : (k₂ : ℤ) = (k₁ : ℤ) := by exact_mod_cast hk_eq.symm
        have hm' : (m₂ : ℤ) = (m₁ : ℤ) := by exact_mod_cast hm_eq.symm
        simp only [hk', hm', hs0, hs1] at hdiff0 hdiff1; ring_nf at hdiff0 hdiff1; linarith only [hdiff0, hdiff1]
      have : (k₁ : ℤ) = (m₁ : ℤ) := mul_right_cancel₀ (ne_of_gt hδ) this
      omega
    refine ⟨(k₁ : ℤ), ?_, ?_, ?_, ?_, ?_⟩ <;> try omega
    have hk' : (k₂ : ℤ) = (k₁ : ℤ) := by exact_mod_cast hk_eq.symm
    simp only [hk', hs0] at hdiff0; ring_nf at hdiff0 ⊢; linarith only [hdiff0]
  · -- Direction 2: `a < a', b' < b, c < c', d' < d` (`b', d' ≥ 0` allowed)
    set k₁ := a' - a
    set k₂ := b - b'
    set m₁ := c' - c
    set m₂ := d - d'
    have hk1_pos : 1 ≤ k₁ := by omega
    have hk2_pos : 1 ≤ k₂ := by omega
    have hm1_pos : 1 ≤ m₁ := by omega
    have hm2_pos : 1 ≤ m₂ := by omega
    have hk1_lt : k₁ < a' := by omega
    have hm1_lt : m₁ < c' := by omega
    have hk2_le : k₂ ≤ b := by omega
    have hm2_le : m₂ ≤ d := by omega
    have hdiff0 : (h' : ℤ) - (h : ℤ) = (k₁ : ℤ) * g 0 - (k₂ : ℤ) * g 1 := by
      have e1 : (k₁ : ℤ) = (a' : ℤ) - a := by omega
      have e2 : (k₂ : ℤ) = (b : ℤ) - b' := by omega
      rw [e1, e2]; linarith only [hh0, hh'0]
    have hdiff1 : (h' : ℤ) - (h : ℤ) = (m₁ : ℤ) * g 2 - (m₂ : ℤ) * g 3 := by
      have e1 : (m₁ : ℤ) = (c' : ℤ) - c := by omega
      have e2 : (m₂ : ℤ) = (d : ℤ) - d' := by omega
      rw [e1, e2]; linarith only [hh1, hh'1]
    -- Rule out `k₁ < k₂ ∧ m₁ < m₂` (produces `(1, 3)` in `h`)
    have hnot_gt : ¬ (k₁ < k₂ ∧ m₁ < m₂) := by
      rintro ⟨hgt1, hgt2⟩
      by_cases hkc : k₁ ≤ c'
      · apply hnc13
        exact mk_edge (r0 := 0) (r1 := k₂ - k₁ - 1) (r2 := c' - k₁) (r3 := d' + k₁ - 1) (by
          have _hc0 : ((k₂ - k₁ - 1 : ℕ) : ℤ) = (k₂ : ℤ) - k₁ - 1 := by omega
          have _hc1 : ((c' - k₁ : ℕ) : ℤ) = (c' : ℤ) - k₁ := by omega
          have _hc2 : ((d' + k₁ - 1 : ℕ) : ℤ) = (d' : ℤ) + k₁ - 1 := by omega
          push_cast; rw [_hc0, _hc1, _hc2]; simp only [hs0, hs1] at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; ring_nf at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; linarith only [hdiff0, hdiff1, hh0, hh1, hh'0, hh'1])
      · have hma : m₁ ≤ a' := by omega
        apply hnc13
        exact mk_edge (r0 := a' - m₁) (r1 := b' + m₁ - 1) (r2 := 0) (r3 := m₂ - m₁ - 1) (by
          have _hc0 : ((a' - m₁ : ℕ) : ℤ) = (a' : ℤ) - m₁ := by omega
          have _hc1 : ((b' + m₁ - 1 : ℕ) : ℤ) = (b' : ℤ) + m₁ - 1 := by omega
          have _hc2 : ((m₂ - m₁ - 1 : ℕ) : ℤ) = (m₂ : ℤ) - m₁ - 1 := by omega
          push_cast; rw [_hc0, _hc1, _hc2]; simp only [hs0, hs1] at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; ring_nf at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; linarith only [hdiff0, hdiff1, hh0, hh1, hh'0, hh'1])
    -- Rule out `k₂ < k₁ ∧ m₂ < m₁` (produces `(0, 2)` in `h'`)
    have hnot_lt : ¬ (k₂ < k₁ ∧ m₂ < m₁) := by
      rintro ⟨hlt1, hlt2⟩
      by_cases hkd : k₂ ≤ d
      · apply h'_nc02
        exact mk_edge (r0 := k₁ - k₂ - 1) (r1 := 0) (r2 := c + k₂ - 1) (r3 := d - k₂) (by
          have _hc0 : ((k₁ - k₂ - 1 : ℕ) : ℤ) = (k₁ : ℤ) - k₂ - 1 := by omega
          have _hc1 : ((c + k₂ - 1 : ℕ) : ℤ) = (c : ℤ) + k₂ - 1 := by omega
          have _hc2 : ((d - k₂ : ℕ) : ℤ) = (d : ℤ) - k₂ := by omega
          push_cast; rw [_hc0, _hc1, _hc2]; simp only [hs0, hs1] at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; ring_nf at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; linarith only [hdiff0, hdiff1, hh0, hh1, hh'0, hh'1])
      · have hmb : m₂ ≤ b := by omega
        apply h'_nc02
        exact mk_edge (r0 := a + m₂ - 1) (r1 := b - m₂) (r2 := m₁ - m₂ - 1) (r3 := 0) (by
          have _hc0 : ((a + m₂ - 1 : ℕ) : ℤ) = (a : ℤ) + m₂ - 1 := by omega
          have _hc1 : ((b - m₂ : ℕ) : ℤ) = (b : ℤ) - m₂ := by omega
          have _hc2 : ((m₁ - m₂ - 1 : ℕ) : ℤ) = (m₁ : ℤ) - m₂ - 1 := by omega
          push_cast; rw [_hc0, _hc1, _hc2]; simp only [hs0, hs1] at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; ring_nf at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; linarith only [hdiff0, hdiff1, hh0, hh1, hh'0, hh'1])
    -- Rule out `k₁ ≤ k₂ ∧ m₂ ≤ m₁ ∧ ¬ (k₁ = k₂ ∧ m₁ = m₂)`
    have hnot_mix1 : ¬ (k₁ ≤ k₂ ∧ m₂ ≤ m₁ ∧ ¬ (k₁ = k₂ ∧ m₁ = m₂)) := by
      rintro ⟨h1, h2, hne⟩
      have hpos_rhs : (0 : ℤ) < ((k₂ : ℤ) - k₁) * g 1 + ((m₁ : ℤ) - m₂) * g 2 := by
        have : k₁ < k₂ ∨ m₂ < m₁ := by omega
        rcases this with hlt | hlt <;> nlinarith only [hlt, h1, h2, hg0, hg1, hg2, hg3]
      have hrel : ((m₂ : ℤ) - k₁) * (δ : ℤ) = ((k₂ : ℤ) - k₁) * g 1 + ((m₁ : ℤ) - m₂) * g 2 := by
        simp only [hs0, hs1] at hdiff0 hdiff1 ⊢; ring_nf at hdiff0 hdiff1 ⊢; linarith only [hdiff0, hdiff1]
      have hmk_pos : k₁ < m₂ := by nlinarith only [hrel, hpos_rhs, hδ]
      have hmk_lt_d : m₂ - k₁ < d := by omega
      have hsub_eq : ((m₂ - k₁ : ℕ) : ℤ) * g 3 =
          ((m₁ - k₁ : ℕ) : ℤ) * g 2 + ((k₂ - k₁ : ℕ) : ℤ) * g 1 := by
        have _hc0 : ((m₂ - k₁ : ℕ) : ℤ) = (m₂ : ℤ) - k₁ := by omega
        have _hc1 : ((m₁ - k₁ : ℕ) : ℤ) = (m₁ : ℤ) - k₁ := by omega
        have _hc2 : ((k₂ - k₁ : ℕ) : ℤ) = (k₂ : ℤ) - k₁ := by omega
        simp only [_hc0, _hc1, _hc2, hs0, hs1] at hrel ⊢; ring_nf at hrel ⊢; linarith only [hrel]
      by_cases hklt : k₁ < k₂
      · apply hnc12
        exact mk_edge (r0 := 0) (r1 := k₂ - k₁ - 1) (r2 := c + (m₁ - k₁) - 1)
          (r3 := d - (m₂ - k₁)) (by
          have _hc0 : ((k₂ - k₁ - 1 : ℕ) : ℤ) = (k₂ : ℤ) - k₁ - 1 := by omega
          have _hc1 : ((c + (m₁ - k₁) - 1 : ℕ) : ℤ) = (c : ℤ) + (m₁ : ℤ) - k₁ - 1 := by omega
          have _hc2 : ((d - (m₂ - k₁) : ℕ) : ℤ) = (d : ℤ) - ((m₂ : ℤ) - k₁) := by omega
          push_cast; rw [_hc0, _hc1, _hc2]; simp only [hs0, hs1] at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; ring_nf at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; linarith only [hdiff0, hdiff1, hh0, hh1, hh'0, hh'1])
      · have hmul : ((m₁ - k₁ : ℕ) : ℤ) * g 2 = ((m₂ - k₁ : ℕ) : ℤ) * g 3 := by
          have : k₂ - k₁ = 0 := by omega
          rw [this] at hsub_eq; simp at hsub_eq; linarith
        obtain ⟨q, _, hq2⟩ := cLo_cHi_dvd_of_mul_eq hS 1 hmul
        have hlt_cHi : ((m₂ - k₁ : ℕ) : ℤ) < (cHi6 g 1 : ℤ) := by
          have : d < cHi6 g 1 := hcd.2.1; omega
        have hpos_z : (0 : ℤ) < ((m₂ - k₁ : ℕ) : ℤ) := by omega
        have hq_pos : 1 ≤ q := by nlinarith only [hq2, hpos_z, hlt_cHi]
        nlinarith only [hq2, hlt_cHi, hq_pos]
    -- Rule out `k₂ ≤ k₁ ∧ m₁ ≤ m₂ ∧ ¬ (k₁ = k₂ ∧ m₁ = m₂)`
    have hnot_mix2 : ¬ (k₂ ≤ k₁ ∧ m₁ ≤ m₂ ∧ ¬ (k₁ = k₂ ∧ m₁ = m₂)) := by
      rintro ⟨h1, h2, hne⟩
      have hpos_rhs : (0 : ℤ) < ((m₂ : ℤ) - m₁) * g 3 + ((k₁ : ℤ) - k₂) * g 0 := by
        have : m₁ < m₂ ∨ k₂ < k₁ := by omega
        rcases this with hlt | hlt <;> nlinarith only [hlt, h1, h2, hg0, hg1, hg2, hg3]
      have hrel : ((k₂ : ℤ) - m₁) * (δ : ℤ) = ((m₂ : ℤ) - m₁) * g 3 + ((k₁ : ℤ) - k₂) * g 0 := by
        simp only [hs0, hs1] at hdiff0 hdiff1 ⊢; ring_nf at hdiff0 hdiff1 ⊢; linarith only [hdiff0, hdiff1]
      have hkm_pos : m₁ < k₂ := by nlinarith only [hrel, hpos_rhs, hδ]
      have hkm_lt_b : k₂ - m₁ < b := by omega
      have hsub_eq : ((k₂ - m₁ : ℕ) : ℤ) * g 1 =
          ((k₁ - m₁ : ℕ) : ℤ) * g 0 + ((m₂ - m₁ : ℕ) : ℤ) * g 3 := by
        have _hc0 : ((k₂ - m₁ : ℕ) : ℤ) = (k₂ : ℤ) - m₁ := by omega
        have _hc1 : ((k₁ - m₁ : ℕ) : ℤ) = (k₁ : ℤ) - m₁ := by omega
        have _hc2 : ((m₂ - m₁ : ℕ) : ℤ) = (m₂ : ℤ) - m₁ := by omega
        simp only [_hc0, _hc1, _hc2, hs0, hs1] at hrel ⊢; ring_nf at hrel ⊢; linarith only [hrel]
      by_cases hmlt : m₁ < m₂
      · apply hnc03
        exact mk_edge (r0 := a + (k₁ - m₁) - 1) (r1 := b - (k₂ - m₁)) (r2 := 0)
          (r3 := m₂ - m₁ - 1) (by
          have _hc0 : ((a + (k₁ - m₁) - 1 : ℕ) : ℤ) = (a : ℤ) + (k₁ : ℤ) - m₁ - 1 := by omega
          have _hc1 : ((b - (k₂ - m₁) : ℕ) : ℤ) = (b : ℤ) - ((k₂ : ℤ) - m₁) := by omega
          have _hc2 : ((m₂ - m₁ - 1 : ℕ) : ℤ) = (m₂ : ℤ) - m₁ - 1 := by omega
          push_cast; rw [_hc0, _hc1, _hc2]; simp only [hs0, hs1] at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; ring_nf at hdiff0 hdiff1 hh0 hh1 hh'0 hh'1 ⊢; linarith only [hdiff0, hdiff1, hh0, hh1, hh'0, hh'1])
      · have hmul : ((k₁ - m₁ : ℕ) : ℤ) * g 0 = ((k₂ - m₁ : ℕ) : ℤ) * g 1 := by
          have : m₂ - m₁ = 0 := by omega
          rw [this] at hsub_eq; simp at hsub_eq; linarith
        obtain ⟨q, _, hq2⟩ := cLo_cHi_dvd_of_mul_eq hS 0 hmul
        have hlt_cHi : ((k₂ - m₁ : ℕ) : ℤ) < (cHi6 g 0 : ℤ) := by
          have : b < cHi6 g 0 := hab.2.1; omega
        have hpos_z : (0 : ℤ) < ((k₂ - m₁ : ℕ) : ℤ) := by omega
        have hq_pos : 1 ≤ q := by nlinarith only [hq2, hpos_z, hlt_cHi]
        nlinarith only [hq2, hlt_cHi, hq_pos]
    have hk_eq : k₁ = k₂ := by omega
    have hm_eq : m₁ = m₂ := by omega
    have hkm : k₁ = m₁ := by
      have : -(k₁ : ℤ) * (δ : ℤ) = -(m₁ : ℤ) * (δ : ℤ) := by
        have hk' : (k₂ : ℤ) = (k₁ : ℤ) := by exact_mod_cast hk_eq.symm
        have hm' : (m₂ : ℤ) = (m₁ : ℤ) := by exact_mod_cast hm_eq.symm
        simp only [hk', hm', hs0, hs1] at hdiff0 hdiff1; ring_nf at hdiff0 hdiff1; linarith only [hdiff0, hdiff1]
      have : (k₁ : ℤ) = (m₁ : ℤ) := mul_right_cancel₀ (ne_of_gt hδ) (by linarith)
      omega
    refine ⟨-(k₁ : ℤ), ?_, ?_, ?_, ?_, ?_⟩ <;> try omega
    have hk' : (k₂ : ℤ) = (k₁ : ℤ) := by exact_mod_cast hk_eq.symm
    simp only [hk', hs0] at hdiff0; ring_nf at hdiff0 ⊢; linarith only [hdiff0]

/-- Pair-generalized version of `same_orient_lock_01_23` for any distinct pairs `i, j : Fin 3`. -/
private theorem same_orient_lock_pairs {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {i j : Fin 3} (hij : i ≠ j)
    {h h' a b c d a' b' c' d' : ℕ}
    (hab : IsUnwrappedRep6 g i h a b) (hcd : IsUnwrappedRep6 g j h c d)
    (hb'_lt : b' < cHi6 g i) (hab'_eq : a' * g ⟨2 * i.val, by omega⟩ + b' * g ⟨2 * i.val + 1, by omega⟩ = h')
    (hd'_lt : d' < cHi6 g j) (hcd'_eq : c' * g ⟨2 * j.val, by omega⟩ + d' * g ⟨2 * j.val + 1, by omega⟩ = h')
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (ha'1 : 1 ≤ a') (hc'1 : 1 ≤ c')
    (h_nc : ∀ u ∈ matchedPair i, ∀ v ∈ matchedPair j,
      ¬ IntMem H ((h : ℤ) - (g u : ℤ) - (g v : ℤ)))
    (h'_nc_ee : ¬ IntMem H ((h' : ℤ) - (g ⟨2 * i.val, by omega⟩ : ℤ) - (g ⟨2 * j.val, by omega⟩ : ℤ)))
    (h'_nc_eo : ¬ IntMem H ((h' : ℤ) - (g ⟨2 * i.val, by omega⟩ : ℤ) - (g ⟨2 * j.val + 1, by omega⟩ : ℤ)))
    (h'_nc_oe : ¬ IntMem H ((h' : ℤ) - (g ⟨2 * i.val + 1, by omega⟩ : ℤ) - (g ⟨2 * j.val, by omega⟩ : ℤ)))
    (hor : (a' < a ∧ b < b' ∧ c' < c ∧ d < d') ∨
           (a < a' ∧ b' < b ∧ c < c' ∧ d' < d)) :
    ∃ s : ℤ,
      (h' : ℤ) - (h : ℤ) = s * (δ : ℤ) ∧
      (a' : ℤ) = (a : ℤ) - s ∧ (b' : ℤ) = (b : ℤ) + s ∧
      (c' : ℤ) = (c : ℤ) - s ∧ (d' : ℤ) = (d : ℤ) + s := by
  let k : Fin 3 := absentPair i j
  have hik : i ≠ k := by fin_cases i <;> fin_cases j <;> simp [k, absentPair] at hij ⊢
  have hjk : j ≠ k := by fin_cases i <;> fin_cases j <;> simp [k, absentPair] at hij ⊢
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := ![i, j, k]
      invFun := fun t => if t = i then 0 else if t = j then 1 else 2
      left_inv := by intro x; fin_cases x <;> simp [hij, hik, hjk, Ne.symm]
      right_inv := by intro x; fin_cases i <;> fin_cases j <;> fin_cases x <;>
                        simp [k, absentPair] at hij ⊢ }
  have hσ0 : σ 0 = i := rfl
  have hσ1 : σ 1 = j := rfl
  let g' := g ∘ symPerm σ false
  have hS' : SixConstantStep H g' F δ := sixConstantStep_perm hS σ
  have hp0 : symPerm σ false 0 = ⟨2 * i.val, by omega⟩ := by ext; simp [symPerm, hσ0]
  have hp1 : symPerm σ false 1 = ⟨2 * i.val + 1, by omega⟩ := by ext; simp [symPerm, hσ0]
  have hp2 : symPerm σ false 2 = ⟨2 * j.val, by omega⟩ := by ext; simp [symPerm, hσ1]
  have hp3 : symPerm σ false 3 = ⟨2 * j.val + 1, by omega⟩ := by ext; simp [symPerm, hσ1]
  have hrep0 {x p q : ℕ} (hr : IsUnwrappedRep6 g i x p q) : IsUnwrappedRep6 g' 0 x p q := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [cLo6, cLo, pairGcd, g', hp0, hp1] using hr.1
    · simpa [cHi6, cHi, pairGcd, g', hp0, hp1] using hr.2.1
    · simpa [g', hp0, hp1] using hr.2.2
  have hrep1 {x p q : ℕ} (hr : IsUnwrappedRep6 g j x p q) : IsUnwrappedRep6 g' 1 x p q := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [cLo6, cLo, pairGcd, g', hp2, hp3] using hr.1
    · simpa [cHi6, cHi, pairGcd, g', hp2, hp3] using hr.2.1
    · simpa [g', hp2, hp3] using hr.2.2
  have hnc' : ∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair 1,
      ¬ IntMem H ((h : ℤ) - (g' u : ℤ) - (g' v : ℤ)) := by
    intro u hu v hv
    simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · simpa [g', hp0, hp2] using h_nc _ (by simp [matchedPair, matchedPairK]) _ (by simp [matchedPair, matchedPairK])
    · simpa [g', hp0, hp3] using h_nc _ (by simp [matchedPair, matchedPairK]) _ (by simp [matchedPair, matchedPairK])
    · simpa [g', hp1, hp2] using h_nc _ (by simp [matchedPair, matchedPairK]) _ (by simp [matchedPair, matchedPairK])
    · simpa [g', hp1, hp3] using h_nc _ (by simp [matchedPair, matchedPairK]) _ (by simp [matchedPair, matchedPairK])
  exact same_orient_lock_01_23 hS' (hrep0 hab) (hrep1 hcd)
    (by simpa [cHi6, cHi, pairGcd, g', hp0, hp1] using hb'_lt)
    (by simpa [g', hp0, hp1] using hab'_eq)
    (by simpa [cHi6, cHi, pairGcd, g', hp2, hp3] using hd'_lt)
    (by simpa [g', hp2, hp3] using hcd'_eq)
    ha1 hb1 hc1 hd1 ha'1 hc'1 hnc'
    (by simpa [g', hp0, hp2] using h'_nc_ee)
    (by simpa [g', hp0, hp3] using h'_nc_eo)
    (by simpa [g', hp1, hp2] using h'_nc_oe) hor

/-! ### Lemma 5.1: Single Line, Self-Line Involution, and No Third-Pair Wrap -/

/-- Part (2a): all 9 non-pure-UP cross-edges of `H*(h)` vanish for `h ∈ B123 g`. -/
private theorem Hstar_no_nonPureUP {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hh : h ∈ B123 g) :
    ∀ i j : Fin 3, i ≠ j →
      ¬ IntMem H (Hstar g F h - g ⟨2 * i.val, by omega⟩ - g ⟨2 * j.val, by omega⟩) ∧
      ¬ IntMem H (Hstar g F h - g ⟨2 * i.val, by omega⟩ - g ⟨2 * j.val + 1, by omega⟩) := by
  obtain ⟨_, hvert, _⟩ := B123_spec hS hh
  have hs0 : (g 1 : ℤ) = (g 0 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step0 hS
  have hs1 : (g 3 : ℤ) = (g 2 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step1 hS
  have hs2 : (g 5 : ℤ) = (g 4 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step2 hS
  have hsym (k : Fin 6) (z : ℤ) (hz : z = F - ((h : ℤ) - (g k : ℤ))) : ¬ IntMem H z := by
    rw [hz]
    exact (hS.symmetric _).mp (hvert k)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact ⟨hsym 5 _ (by change Hstar g F h - g 0 - g 2 = _; unfold Hstar; linarith),
           hsym 4 _ (by change Hstar g F h - g 0 - g 3 = _; unfold Hstar; linarith)⟩
  · exact ⟨hsym 3 _ (by change Hstar g F h - g 0 - g 4 = _; unfold Hstar; linarith),
           hsym 2 _ (by change Hstar g F h - g 0 - g 5 = _; unfold Hstar; linarith)⟩
  · exact ⟨hsym 5 _ (by change Hstar g F h - g 2 - g 0 = _; unfold Hstar; linarith),
           hsym 4 _ (by change Hstar g F h - g 2 - g 1 = _; unfold Hstar; linarith)⟩
  · exact ⟨hsym 1 _ (by change Hstar g F h - g 2 - g 4 = _; unfold Hstar; linarith),
           hsym 0 _ (by change Hstar g F h - g 2 - g 5 = _; unfold Hstar; linarith)⟩
  · exact ⟨hsym 3 _ (by change Hstar g F h - g 4 - g 0 = _; unfold Hstar; linarith),
           hsym 2 _ (by change Hstar g F h - g 4 - g 1 = _; unfold Hstar; linarith)⟩
  · exact ⟨hsym 1 _ (by change Hstar g F h - g 4 - g 2 = _; unfold Hstar; linarith),
           hsym 0 _ (by change Hstar g F h - g 4 - g 3 = _; unfold Hstar; linarith)⟩

/-- Strictly incomparable pair representations when `h ≠ h'` and cross-edges fail. -/
private theorem pair_incomparable_B123_Hstar {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h h' : ℕ} (hh : h ∈ B123 g)
    (hHstar_eq : (h' : ℤ) = Hstar g F h)
    (hne : h ≠ h') (i : Fin 3) {a b a' b' : ℕ}
    (hab : IsUnwrappedRep6 g i h a b)
    (hab'_eq : a' * g ⟨2 * i.val, by omega⟩ + b' * g ⟨2 * i.val + 1, by omega⟩ = h') :
    (a' < a ∧ b < b') ∨ (a < a' ∧ b' < b) := by
  obtain ⟨_, _, hno_cross⟩ := B123_spec hS hh
  have hno_up := Hstar_no_nonPureUP hS hh
  let j : Fin 3 := if i = 0 then 1 else 0
  have hij : i ≠ j := by fin_cases i <;> decide
  have hh'_sub_even : IntMem H ((h' : ℤ) - (g ⟨2 * j.val, by omega⟩ : ℤ)) := by
    have hs0 : (g 1 : ℤ) = (g 0 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step0 hS
    have hs1 : (g 3 : ℤ) = (g 2 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step1 hS
    have hs2 : (g 5 : ℤ) = (g 4 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step2 hS
    fin_cases i
    · have h05 : ¬ IntMem H ((h : ℤ) - g 0 - g 5) :=
        hno_cross 0 2 (by decide) 0 (by decide) 5 (by decide)
      have := hS.symmetric.complement_of_gap h05
      convert this using 1; simp [j, hHstar_eq, Hstar]; linarith
    · have h25 : ¬ IntMem H ((h : ℤ) - g 2 - g 5) :=
        hno_cross 1 2 (by decide) 2 (by decide) 5 (by decide)
      have := hS.symmetric.complement_of_gap h25
      convert this using 1; simp [j, hHstar_eq, Hstar]; linarith
    · have h25 : ¬ IntMem H ((h : ℤ) - g 2 - g 5) :=
        hno_cross 1 2 (by decide) 2 (by decide) 5 (by decide)
      have := hS.symmetric.complement_of_gap h25
      convert this using 1; simp [j, hHstar_eq, Hstar]; linarith
  have hh_sub_even : IntMem H ((h : ℤ) - (g ⟨2 * j.val, by omega⟩ : ℤ)) :=
    (B123_spec hS hh).2.1 ⟨2 * j.val, by omega⟩
  have hnot_le1 : ¬ (a' ≤ a ∧ b' ≤ b) := by
    rintro ⟨hle_a, hle_b⟩
    have hgt : a' < a ∨ b' < b := by
      by_contra hEq
      have hae : a = a' := by omega
      have hbe : b = b' := by omega
      apply hne
      rw [← hab.2.2, ← hab'_eq, hae, hbe]
    rcases hgt with hlt | hlt
    · have hsum := intMem_add hh'_sub_even
        (intMem_of_nat (pair_lin_mem hS ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩
          (a - a' - 1) (b - b')))
      apply hno_cross i j hij ⟨2 * i.val, by omega⟩ (by simp [matchedPair, matchedPairK])
        ⟨2 * j.val, by omega⟩ (by simp [matchedPair, matchedPairK])
      convert hsum using 1
      have h1 : (a : ℤ) * g ⟨2 * i.val, by omega⟩ + (b : ℤ) * g ⟨2 * i.val + 1, by omega⟩ = h := by
        exact_mod_cast hab.2.2
      have h2 : (a' : ℤ) * g ⟨2 * i.val, by omega⟩ + (b' : ℤ) * g ⟨2 * i.val + 1, by omega⟩ = h' := by
        exact_mod_cast hab'_eq
      have _hc0 : ((a - a' - 1 : ℕ) : ℤ) = (a : ℤ) - a' - 1 := by omega
      have _hc1 : ((b - b' : ℕ) : ℤ) = (b : ℤ) - b' := by omega
      push_cast; rw [_hc0, _hc1]; linarith
    · have hsum := intMem_add hh'_sub_even
        (intMem_of_nat (pair_lin_mem hS ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩
          (a - a') (b - b' - 1)))
      apply hno_cross i j hij ⟨2 * i.val + 1, by omega⟩ (by simp [matchedPair, matchedPairK])
        ⟨2 * j.val, by omega⟩ (by simp [matchedPair, matchedPairK])
      convert hsum using 1
      have h1 : (a : ℤ) * g ⟨2 * i.val, by omega⟩ + (b : ℤ) * g ⟨2 * i.val + 1, by omega⟩ = h := by
        exact_mod_cast hab.2.2
      have h2 : (a' : ℤ) * g ⟨2 * i.val, by omega⟩ + (b' : ℤ) * g ⟨2 * i.val + 1, by omega⟩ = h' := by
        exact_mod_cast hab'_eq
      have _hc0 : ((a - a' : ℕ) : ℤ) = (a : ℤ) - a' := by omega
      have _hc1 : ((b - b' - 1 : ℕ) : ℤ) = (b : ℤ) - b' - 1 := by omega
      push_cast; rw [_hc0, _hc1]; linarith
  have hnot_le2 : ¬ (a ≤ a' ∧ b ≤ b') := by
    rintro ⟨hle_a, hle_b⟩
    have hgt : a < a' ∨ b < b' := by
      by_contra hEq
      have hae : a = a' := by omega
      have hbe : b = b' := by omega
      apply hne
      rw [← hab.2.2, ← hab'_eq, hae, hbe]
    rcases hgt with hlt | hlt
    · have hsum := intMem_add hh_sub_even
        (intMem_of_nat (pair_lin_mem hS ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩
          (a' - a - 1) (b' - b)))
      apply (hno_up i j hij).1
      rw [← hHstar_eq]
      convert hsum using 1
      have h1 : (a : ℤ) * g ⟨2 * i.val, by omega⟩ + (b : ℤ) * g ⟨2 * i.val + 1, by omega⟩ = h := by
        exact_mod_cast hab.2.2
      have h2 : (a' : ℤ) * g ⟨2 * i.val, by omega⟩ + (b' : ℤ) * g ⟨2 * i.val + 1, by omega⟩ = h' := by
        exact_mod_cast hab'_eq
      have _hc0 : ((a' - a - 1 : ℕ) : ℤ) = (a' : ℤ) - a - 1 := by omega
      have _hc1 : ((b' - b : ℕ) : ℤ) = (b' : ℤ) - b := by omega
      push_cast; rw [_hc0, _hc1]; linarith
    · have hsum := intMem_add hh_sub_even
        (intMem_of_nat (pair_lin_mem hS ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩
          (a' - a) (b' - b - 1)))
      apply (hno_up j i hij.symm).2
      rw [← hHstar_eq]
      convert hsum using 1
      have h1 : (a : ℤ) * g ⟨2 * i.val, by omega⟩ + (b : ℤ) * g ⟨2 * i.val + 1, by omega⟩ = h := by
        exact_mod_cast hab.2.2
      have h2 : (a' : ℤ) * g ⟨2 * i.val, by omega⟩ + (b' : ℤ) * g ⟨2 * i.val + 1, by omega⟩ = h' := by
        exact_mod_cast hab'_eq
      have _hc0 : ((a' - a : ℕ) : ℤ) = (a' : ℤ) - a := by omega
      have _hc1 : ((b' - b - 1 : ℕ) : ℤ) = (b' : ℤ) - b - 1 := by omega
      push_cast; rw [_hc0, _hc1]; linarith
  omega

set_option maxHeartbeats 800000 in
/-- Third-pair no-wrap (positive case `s ≥ 1`). -/
private theorem third_pair_linear_shift_pos {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (hNowrap : Nowrap6Hyp)
    {h : ℕ} (hh : h ∈ B123 g) {s : ℤ} (hHs : Hstar g F h - (h : ℤ) = s * (δ : ℤ))
    (hs_pos : 1 ≤ s)
    {a b c d ξ ζ μ ν γ η α β w25 w05 w03 : ℕ}
    (hrep0 : IsUnwrappedRep6 g 0 h a b) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hrep1 : IsUnwrappedRep6 g 1 h c d) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hrep2 : IsUnwrappedRep6 g 2 h ξ ζ) (hξ1 : 1 ≤ ξ) (hζ1 : 1 ≤ ζ)
    (hw25 : (w25 : ℤ) = W25 g F h) (hrepW25 : IsUnwrappedRep6 g 0 w25 μ ν)
    (hw05 : (w05 : ℤ) = W05 g F h) (hrepW05 : IsUnwrappedRep6 g 1 w05 γ η)
    (hw03 : (w03 : ℤ) = W03 g F h) (hrepW03 : IsUnwrappedRep6 g 2 w03 α β)
    (hlin0 : (μ + 1 : ℤ) = (a : ℤ) - s ∧ (ν : ℤ) = (b : ℤ) + s)
    (hlin1 : (γ + 1 : ℤ) = (c : ℤ) - s ∧ (η : ℤ) = (d : ℤ) + s) :
    (α + 1 : ℤ) = (ξ : ℤ) - s ∧ (β : ℤ) = (ζ : ℤ) + s := by
  obtain ⟨hh_mem, hvert, hno_cross⟩ := B123_spec hS hh
  have hno_up := Hstar_no_nonPureUP hS hh
  have hs0 : (g 1 : ℤ) = (g 0 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step0 hS
  have hs1 : (g 3 : ℤ) = (g 2 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step1 hS
  have hs2 : (g 5 : ℤ) = (g 4 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step2 hS
  have hδ : (0 : ℤ) < (δ : ℤ) := by exact_mod_cast hS.hδ
  have hHstar_2 : Hstar g F h = ((α + 1 : ℕ) : ℤ) * g 4 + (β : ℤ) * g 5 := by
    have hw : (α : ℤ) * g 4 + (β : ℤ) * g 5 = (w03 : ℤ) := by exact_mod_cast hrepW03.2.2
    rw [hw03] at hw
    unfold Hstar W03 at *; push_cast; linarith
  have hHstar_0 : Hstar g F h = ((μ + 1 : ℕ) : ℤ) * g 0 + (ν : ℤ) * g 1 := by
    have hw : (μ : ℤ) * g 0 + (ν : ℤ) * g 1 = (w25 : ℤ) := by exact_mod_cast hrepW25.2.2
    rw [hw25] at hw
    unfold Hstar W25 at *; push_cast; linarith
  have hHstar_1 : Hstar g F h = ((γ + 1 : ℕ) : ℤ) * g 2 + (η : ℤ) * g 3 := by
    have hw : (γ : ℤ) * g 2 + (η : ℤ) * g 3 = (w05 : ℤ) := by exact_mod_cast hrepW05.2.2
    rw [hw05] at hw
    unfold Hstar W05 at *; push_cast; linarith
  have hh0 : (a : ℤ) * g 0 + (b : ℤ) * g 1 = h := by exact_mod_cast hrep0.2.2
  have hh1 : (c : ℤ) * g 2 + (d : ℤ) * g 3 = h := by exact_mod_cast hrep1.2.2
  have hh2 : (ξ : ℤ) * g 4 + (ζ : ℤ) * g 5 = h := by exact_mod_cast hrep2.2.2
  have hmul_eq : (((α + 1 : ℤ) - ((ξ : ℤ) - s)) * (g 4 : ℤ)) =
      (((ζ : ℤ) + s - (β : ℤ)) * (g 5 : ℤ)) := by
    push_cast at hHstar_2; simp only [hs2] at hHstar_2 hh2 ⊢; ring_nf at hHstar_2 hh2 hHs ⊢; linarith only [hHstar_2, hh2, hHs]
  obtain ⟨k₄, hk4_a, hk4_b⟩ := cLo_cHi_dvd_of_mul_eq hS 2 hmul_eq
  have hclo_mul : (cLo6 g 2 : ℤ) * g 4 = (cHi6 g 2 : ℤ) * g 5 := by
    exact_mod_cast cLo_mul_eq_cHi_mul g 2
  have hchi_lt : cHi6 g 2 < cLo6 g 2 := cHi_lt_cLo hS 2
  suffices hk4_zero : k₄ = 0 by
    rw [hk4_zero, zero_mul] at hk4_a hk4_b
    omega
  · -- Case `s ≥ 1`
    set sn : ℕ := s.toNat
    have hsn : (sn : ℤ) = s := Int.toNat_of_nonneg (by omega)
    have hsn_pos : 1 ≤ sn := by omega
    have hnot_neg : ¬ (k₄ ≤ -1) := by
      intro hle
      have hβ_lt : (β : ℤ) < (cHi6 g 2 : ℤ) := by exact_mod_cast hrepW03.2.1
      nlinarith only [hle, hk4_b, hβ_lt, hζ1, hs_pos]
    have hnot_ge2 : ¬ (2 ≤ k₄) := by
      intro hge
      have hα_lt : (α : ℤ) < (cLo6 g 2 : ℤ) := by exact_mod_cast hrepW03.1
      have hξ_lt : (ξ : ℤ) < (cLo6 g 2 : ℤ) := by exact_mod_cast hrep2.1
      have hs_gt : (cHi6 g 2 : ℤ) < s := by nlinarith only [hge, hk4_a, hα_lt, hξ_lt, hchi_lt]
      -- `H*(h) = (a - s + c₅₄) g₀ + (b + s - c₅₄) g₁ + (c₄₅ - c₅₄) g₄` -> edge `(0, 4)` in `H*(h)`!
      apply (hno_up 0 2 (by decide)).1
      have hpos_a : 1 ≤ μ + 1 := by omega
      have hν_ge : cHi6 g 2 ≤ ν := by omega
      have hdiff_c : 1 ≤ cLo6 g 2 - cHi6 g 2 := by omega
      have hm := linComb_mem hS (μ + cHi6 g 2) (ν - cHi6 g 2) 0 0 (cLo6 g 2 - cHi6 g 2 - 1) 0
      refine ⟨_, hm, ?_⟩
      have _hc0 : ((ν - cHi6 g 2 : ℕ) : ℤ) = (ν : ℤ) - cHi6 g 2 := by omega
      have _hc1 : ((cLo6 g 2 - cHi6 g 2 - 1 : ℕ) : ℤ) = (cLo6 g 2 : ℤ) - cHi6 g 2 - 1 := by omega
      change _ = Hstar g F h - g 0 - g 4
      push_cast at hHstar_0 ⊢
      simp only [_hc0, _hc1, hs0, hs2] at hHstar_0 hclo_mul ⊢; ring_nf at hHstar_0 hclo_mul ⊢; linarith only [hHstar_0, hclo_mul]
    by_contra hne
    have hk4_one : k₄ = 1 := by omega
    -- `k₄ = 1`: `t₀ := c₅₄ - ζ ∈ [1, sn]`, `β = sn - t₀`
    set t₀ : ℕ := cHi6 g 2 - ζ
    have ht0_ge : 1 ≤ t₀ := by have : ζ < cHi6 g 2 := hrep2.2.1; omega
    have ht0_le : t₀ ≤ sn := by
      have : (β : ℤ) = (ζ : ℤ) + sn - cHi6 g 2 := by rw [hk4_one, one_mul, ← hsn] at hk4_b; omega
      omega
    have hβ_eq : β = sn - t₀ := by
      have : (β : ℤ) = (ζ : ℤ) + sn - cHi6 g 2 := by rw [hk4_one, one_mul, ← hsn] at hk4_b; omega
      omega
    -- All 8 cross-edges between `{4, 5}` and `{0, 1, 2, 3}` vanish in `h + t₀ * δ`
    have hno_cross_t0 : ∀ u ∈ matchedPair 2, ∀ v : Fin 6, v ∉ matchedPair 2 →
        ¬ IntMem H (((h + t₀ * δ : ℕ) : ℤ) - (g u : ℤ) - (g v : ℤ)) := by
      have hw05_eq : (γ : ℤ) * g 2 + (η : ℤ) * g 3 = F - h + g 0 + g 5 := by
        have h1 : (γ : ℤ) * g 2 + (η : ℤ) * g 3 = w05 := by exact_mod_cast hrepW05.2.2
        rw [h1, hw05]; rfl
      have hw25_eq : (μ : ℤ) * g 0 + (ν : ℤ) * g 1 = F - h + g 2 + g 5 := by
        have h1 : (μ : ℤ) * g 0 + (ν : ℤ) * g 1 = w25 := by exact_mod_cast hrepW25.2.2
        rw [h1, hw25]; rfl
      have hη_ge : t₀ + 1 ≤ η := by omega
      have hν_ge : t₀ + 1 ≤ ν := by omega
      intro u hu v hv
      have hfin_u : u = 4 ∨ u = 5 := by
        simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu
        exact hu
      have hfin_v : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
        fin_cases v <;> simp [matchedPair, matchedPairK] at hv ⊢
      -- By symmetry, prove `F - ((h + t₀ δ) - g u - g v) ∈ H`
      suffices hcomp : IntMem H (F - (((h + t₀ * δ : ℕ) : ℤ) - (g u : ℤ) - (g v : ℤ))) from
        fun hm => (hS.symmetric _).mp hm hcomp
      rcases hfin_u with rfl | rfl <;> rcases hfin_v with rfl | rfl | rfl | rfl
      · -- u=4, v=0: `W05 - (t₀+1)δ`
        refine ⟨(γ + t₀ + 1) * g 2 + (η - (t₀ + 1)) * g 3, pair_lin_mem hS 2 3 _ _, ?_⟩
        have _hc0 : ((η - (t₀ + 1) : ℕ) : ℤ) = (η : ℤ) - t₀ - 1 := by omega
        push_cast; rw [_hc0]; simp only [hs0, hs1, hs2] at hw05_eq hw25_eq ⊢; ring_nf at hw05_eq hw25_eq ⊢; first | linarith only [hw05_eq] | linarith only [hw25_eq] | linarith only [hw05_eq, hht0_z] | linarith only [hw25_eq, hht0_z]
      · -- u=4, v=1: `W05 - t₀ δ`
        refine ⟨(γ + t₀) * g 2 + (η - t₀) * g 3, pair_lin_mem hS 2 3 _ _, ?_⟩
        have _hc0 : ((η - t₀ : ℕ) : ℤ) = (η : ℤ) - t₀ := by omega
        push_cast; rw [_hc0]; simp only [hs0, hs1, hs2] at hw05_eq hw25_eq ⊢; ring_nf at hw05_eq hw25_eq ⊢; first | linarith only [hw05_eq] | linarith only [hw25_eq] | linarith only [hw05_eq, hht0_z] | linarith only [hw25_eq, hht0_z]
      · -- u=4, v=2: `W25 - (t₀+1) δ`
        refine ⟨(μ + t₀ + 1) * g 0 + (ν - (t₀ + 1)) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
        have _hc0 : ((ν - (t₀ + 1) : ℕ) : ℤ) = (ν : ℤ) - t₀ - 1 := by omega
        push_cast; rw [_hc0]; simp only [hs0, hs1, hs2] at hw05_eq hw25_eq ⊢; ring_nf at hw05_eq hw25_eq ⊢; first | linarith only [hw05_eq] | linarith only [hw25_eq] | linarith only [hw05_eq, hht0_z] | linarith only [hw25_eq, hht0_z]
      · -- u=4, v=3: `W25 - t₀ δ`
        refine ⟨(μ + t₀) * g 0 + (ν - t₀) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
        have _hc0 : ((ν - t₀ : ℕ) : ℤ) = (ν : ℤ) - t₀ := by omega
        push_cast; rw [_hc0]; simp only [hs0, hs1, hs2] at hw05_eq hw25_eq ⊢; ring_nf at hw05_eq hw25_eq ⊢; first | linarith only [hw05_eq] | linarith only [hw25_eq] | linarith only [hw05_eq, hht0_z] | linarith only [hw25_eq, hht0_z]
      · -- u=5, v=0: `W05 - t₀ δ`
        refine ⟨(γ + t₀) * g 2 + (η - t₀) * g 3, pair_lin_mem hS 2 3 _ _, ?_⟩
        have _hc0 : ((η - t₀ : ℕ) : ℤ) = (η : ℤ) - t₀ := by omega
        push_cast; rw [_hc0]; simp only [hs0, hs1, hs2] at hw05_eq hw25_eq ⊢; ring_nf at hw05_eq hw25_eq ⊢; first | linarith only [hw05_eq] | linarith only [hw25_eq] | linarith only [hw05_eq, hht0_z] | linarith only [hw25_eq, hht0_z]
      · -- u=5, v=1: `W05 - (t₀ - 1) δ`
        refine ⟨(γ + (t₀ - 1)) * g 2 + (η - (t₀ - 1)) * g 3, pair_lin_mem hS 2 3 _ _, ?_⟩
        have _hc0 : ((t₀ - 1 : ℕ) : ℤ) = (t₀ : ℤ) - 1 := by omega
        have _hc1 : ((η - (t₀ - 1) : ℕ) : ℤ) = (η : ℤ) - (t₀ : ℤ) + 1 := by omega
        push_cast; rw [_hc0, _hc1]; simp only [hs0, hs1, hs2] at hw05_eq hw25_eq ⊢; ring_nf at hw05_eq hw25_eq ⊢; first | linarith only [hw05_eq] | linarith only [hw25_eq] | linarith only [hw05_eq, hht0_z] | linarith only [hw25_eq, hht0_z]
      · -- u=5, v=2: `W25 - t₀ δ`
        refine ⟨(μ + t₀) * g 0 + (ν - t₀) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
        have _hc0 : ((ν - t₀ : ℕ) : ℤ) = (ν : ℤ) - t₀ := by omega
        push_cast; rw [_hc0]; simp only [hs0, hs1, hs2] at hw05_eq hw25_eq ⊢; ring_nf at hw05_eq hw25_eq ⊢; first | linarith only [hw05_eq] | linarith only [hw25_eq] | linarith only [hw05_eq, hht0_z] | linarith only [hw25_eq, hht0_z]
      · -- u=5, v=3: `W25 - (t₀ - 1) δ`
        refine ⟨(μ + (t₀ - 1)) * g 0 + (ν - (t₀ - 1)) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
        have _hc0 : ((t₀ - 1 : ℕ) : ℤ) = (t₀ : ℤ) - 1 := by omega
        have _hc1 : ((ν - (t₀ - 1) : ℕ) : ℤ) = (ν : ℤ) - (t₀ : ℤ) + 1 := by omega
        push_cast; rw [_hc0, _hc1]; simp only [hs0, hs1, hs2] at hw05_eq hw25_eq ⊢; ring_nf at hw05_eq hw25_eq ⊢; first | linarith only [hw05_eq] | linarith only [hw25_eq] | linarith only [hw05_eq, hht0_z] | linarith only [hw25_eq, hht0_z]
    -- Outside representation `(a - t₀) g₀ + (b + t₀) g₁ = h + t₀ * δ`
    have ha_gt : t₀ < a := by omega
    have hc_gt : t₀ < c := by omega
    have ht0_mem : h + t₀ * δ ∈ H := by
      have : h + t₀ * δ = (a - t₀) * g 0 + (b + t₀) * g 1 := by
        have _hc0 : ((a - t₀ : ℕ) : ℤ) = (a : ℤ) - t₀ := by omega
        have hEq : ((h + t₀ * δ : ℕ) : ℤ) = ((a - t₀ : ℕ) : ℤ) * g 0 + ((b + t₀ : ℕ) : ℤ) * g 1 := by
          push_cast; rw [_hc0, ← hh0, hs0]; ring
        exact_mod_cast hEq
      rw [this]; exact pair_lin_mem hS 0 1 _ _
    have ht0_out : ∃ v : Fin 6, v ∉ matchedPair 2 ∧ IntMem H (((h + t₀ * δ : ℕ) : ℤ) - (g v : ℤ)) := by
      refine ⟨0, by decide, ⟨(a - t₀ - 1) * g 0 + (b + t₀) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩⟩
      have _hc0 : ((a - t₀ - 1 : ℕ) : ℤ) = (a : ℤ) - t₀ - 1 := by omega
      push_cast; rw [_hc0]; rw [← hh0, hs0]; ring
    by_cases hξ_ge : t₀ ≤ ξ
    · -- Wrapped on `{4, 5}`: `(c₄₅ + ξ - t₀) g₄ = h + t₀ δ`, contradicting `nowrap_pair`
      have hwrap : (cLo6 g 2 + (ξ - t₀)) * g 4 + 0 * g 5 = h + t₀ * δ := by
        have _hc0 : ((ξ - t₀ : ℕ) : ℤ) = (ξ : ℤ) - t₀ := by omega
        have _hc1 : (t₀ : ℤ) = (cHi6 g 2 : ℤ) - ζ := by have : ζ < cHi6 g 2 := hrep2.2.1; omega
        have hEq : (((cLo6 g 2 + (ξ - t₀)) * g 4 + 0 * g 5 : ℕ) : ℤ) = ((h + t₀ * δ : ℕ) : ℤ) := by
          push_cast; rw [_hc0, ← hh2, _hc1]; simp only [hs2] at hclo_mul ⊢; ring_nf at hclo_mul ⊢; linarith only [hclo_mul]
        exact_mod_cast hEq
      have hu := nowrap_pair hS hNowrap 2 ht0_mem hno_cross_t0 ht0_out _ _ hwrap
      have : cLo6 g 2 + (ξ - t₀) < cLo6 g 2 := hu.1; omega
    · -- `ξ < t₀`: `M := c₄₅ - (t₀ - ξ) < c₄₅`, `h + t₀ δ = M g₄`
      set M : ℕ := cLo6 g 2 - (t₀ - ξ)
      have hM_pos : 1 ≤ M := by
        have : (α + 1 : ℤ) = (ξ : ℤ) - sn + cLo6 g 2 := by
          rw [hk4_one, one_mul, ← hsn] at hk4_a; omega
        omega
      have hM_lt : M < cLo6 g 2 := by omega
      have hM_eq : M * g 4 + 0 * g 5 = h + t₀ * δ := by
        have _hc0 : (M : ℤ) = (cLo6 g 2 : ℤ) + ξ - t₀ := by omega
        have _hc1 : (t₀ : ℤ) = (cHi6 g 2 : ℤ) - ζ := by have : ζ < cHi6 g 2 := hrep2.2.1; omega
        have hEq : ((M * g 4 + 0 * g 5 : ℕ) : ℤ) = ((h + t₀ * δ : ℕ) : ℤ) := by
          push_cast; rw [_hc0, ← hh2, _hc1]; simp only [hs2] at hclo_mul ⊢; ring_nf at hclo_mul ⊢; linarith only [hclo_mul]
        exact_mod_cast hEq
      have hno_g5 : ¬ IntMem H (((h + t₀ * δ : ℕ) : ℤ) - (g 5 : ℤ)) := by
        intro h5
        obtain ⟨m, hm, hmEq⟩ := h5
        obtain ⟨x, hx⟩ := mem_H_weightedDegree hS hm
        -- Any factorization of `h + t₀ δ - g 5` uses only `{4, 5}` (else cross-edge from `5`!)
        have hx0 : ∀ v : Fin 6, v ∉ matchedPair 2 → x v = 0 := by
          intro v hv
          by_contra hne0
          have hvpos : 1 ≤ x v := Nat.pos_of_ne_zero hne0
          have hgv : g v ≤ m := by
            calc g v = 1 * g v := (Nat.one_mul _).symm
              _ ≤ x v * g v := Nat.mul_le_mul_right _ hvpos
              _ ≤ weightedDegree g x :=
                Finset.single_le_sum (f := fun j => x j * g j) (fun _ _ => Nat.zero_le _)
                  (Finset.mem_univ v)
              _ = m := hx
          let y : Fin 6 → ℕ := fun j => if j = v then x j - 1 else x j
          have hy : weightedDegree g y + g v = m := by
            rw [← hx]
            have h1 : weightedDegree g x = ∑ j ∈ Finset.univ.erase v, x j * g j + x v * g v := by
              rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_comm]
            have h2 : weightedDegree g y = ∑ j ∈ Finset.univ.erase v, x j * g j + (x v - 1) * g v := by
              rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_comm]
              congr 1
              · apply Finset.sum_congr rfl; intro j hj; simp [y, Finset.ne_of_mem_erase hj]
              · simp [y]
            rw [h1, h2]
            have hsub1 := Nat.sub_add_cancel hvpos
            calc ∑ j ∈ Finset.univ.erase v, x j * g j + (x v - 1) * g v + g v
                = ∑ j ∈ Finset.univ.erase v, x j * g j + ((x v - 1) + 1) * g v := by ring
              _ = ∑ j ∈ Finset.univ.erase v, x j * g j + x v * g v := by rw [hsub1]
          have hmem_sub : m - g v ∈ H := by
            have : m - g v = weightedDegree g y := by omega
            rw [this, ← hS.generates]; exact (mem_closure_iff_weightedDegree g).mpr ⟨y, rfl⟩
          exact hno_cross_t0 5 (by decide) v hv ⟨m - g v, hmem_sub, by omega⟩
        have hrep5 : x 4 * g 4 + (x 5 + 1) * g 5 = h + t₀ * δ := by
          rw [weightedDegree_fin6] at hx
          have h0 := hx0 0 (by decide); have h1 := hx0 1 (by decide)
          have h2 := hx0 2 (by decide); have h3 := hx0 3 (by decide)
          simp only [h0, h1, h2, h3, zero_mul, zero_add] at hx
          have hm_nat : m + g 5 = h + t₀ * δ := by omega
          linarith
        have hu1 := nowrap_pair hS hNowrap 2 ht0_mem hno_cross_t0 ht0_out M 0 hM_eq
        have hu2 := nowrap_pair hS hNowrap 2 ht0_mem hno_cross_t0 ht0_out (x 4) (x 5 + 1) hrep5
        have := (unwrapped_unique hS 2 hu1 hu2).2
        omega
      -- `Y := F - (h + t₀ δ - g 5) ∈ H` excludes `g 1, g 3, g 4, g 5`, so `Y = u₀ g₀ + v₀ g₂`
      obtain ⟨Y, hY_mem, hY_eq⟩ := hS.symmetric.complement_of_gap hno_g5
      obtain ⟨xY, hxY⟩ := mem_H_weightedDegree hS hY_mem
      have hY_excl (idx : Fin 6) (hcomp : IntMem H (F - ((Y : ℤ) - (g idx : ℤ)))) : xY idx = 0 := by
        by_contra hne0
        have hvpos : 1 ≤ xY idx := Nat.pos_of_ne_zero hne0
        let y : Fin 6 → ℕ := fun j => if j = idx then xY j - 1 else xY j
        have hy : weightedDegree g y + g idx = Y := by
          rw [← hxY]
          have h1 : weightedDegree g xY = ∑ j ∈ Finset.univ.erase idx, xY j * g j + xY idx * g idx := by
            rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx), add_comm]
          have h2 : weightedDegree g y = ∑ j ∈ Finset.univ.erase idx, xY j * g j + (xY idx - 1) * g idx := by
            rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx), add_comm]
            congr 1
            · apply Finset.sum_congr rfl; intro j hj; simp [y, Finset.ne_of_mem_erase hj]
            · simp [y]
          rw [h1, h2]
          have hsub1 := Nat.sub_add_cancel hvpos
          calc ∑ j ∈ Finset.univ.erase idx, xY j * g j + (xY idx - 1) * g idx + g idx
              = ∑ j ∈ Finset.univ.erase idx, xY j * g j + ((xY idx - 1) + 1) * g idx := by ring
            _ = ∑ j ∈ Finset.univ.erase idx, xY j * g j + xY idx * g idx := by rw [hsub1]
        have hYsub : IntMem H ((Y : ℤ) - (g idx : ℤ)) := by
          refine ⟨weightedDegree g y, ?_, by omega⟩
          rw [← hS.generates]; exact (mem_closure_iff_weightedDegree g).mpr ⟨y, rfl⟩
        exact (hS.symmetric _).mp hYsub hcomp
      have hxY1 : xY 1 = 0 := hY_excl 1 (by
        refine ⟨(M - 1) * g 4 + 1 * g 0, pair_lin_mem hS 4 0 _ _, ?_⟩
        have _hc0 : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
        have hM' : (M : ℤ) * g 4 = ((h + t₀ * δ : ℕ) : ℤ) := by
          have : M * g 4 = h + t₀ * δ := by omega
          exact_mod_cast this
        push_cast; rw [_hc0]; linarith only [hY_eq, hM', hs0, hs1, hs2])
      have hxY3 : xY 3 = 0 := hY_excl 3 (by
        refine ⟨(M - 1) * g 4 + 1 * g 2, pair_lin_mem hS 4 2 _ _, ?_⟩
        have _hc0 : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
        have hM' : (M : ℤ) * g 4 = ((h + t₀ * δ : ℕ) : ℤ) := by
          have : M * g 4 = h + t₀ * δ := by omega
          exact_mod_cast this
        push_cast; rw [_hc0]; linarith only [hY_eq, hM', hs0, hs1, hs2])
      have hxY4 : xY 4 = 0 := hY_excl 4 (by
        refine ⟨(a - (t₀ - 1)) * g 0 + (b + (t₀ - 1)) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
        have _hc0 : ((t₀ - 1 : ℕ) : ℤ) = (t₀ : ℤ) - 1 := by omega
        have _hc1 : ((a - (t₀ - 1) : ℕ) : ℤ) = (a : ℤ) - (t₀ : ℤ) + 1 := by omega
        push_cast at hY_eq ⊢; rw [_hc0, _hc1]; simp only [hs0, hs2] at hh0 hY_eq ⊢; ring_nf at hh0 hY_eq ⊢; linarith only [hh0, hY_eq])
      have hxY5 : xY 5 = 0 := hY_excl 5 (by
        refine ⟨h + t₀ * δ, ht0_mem, by push_cast at hY_eq ⊢; linarith only [hY_eq]⟩)
      set u₀ := xY 0
      set v₀ := xY 2
      have hY_uv : Y = u₀ * g 0 + v₀ * g 2 := by
        rw [← hxY, weightedDegree_fin6, hxY1, hxY3, hxY4, hxY5]; ring
      have hβ_uv : ((u₀ + 1 : ℕ) : ℤ) * g 0 + ((v₀ + 1 : ℕ) : ℤ) * g 2 = (h : ℤ) + (β : ℤ) * δ := by
        have hY_uv' : (Y : ℤ) = (u₀ : ℤ) * g 0 + (v₀ : ℤ) * g 2 := by exact_mod_cast hY_uv
        have hβ_z : (β : ℤ) = (sn : ℤ) - t₀ := by omega
        unfold Hstar at hHs
        push_cast at hY_eq ⊢; rw [hβ_z, hsn]; linarith only [hY_uv', hY_eq, hHs]
      by_cases hβ0 : β = 0
      · -- Contradicts `h ∈ B123` via edge `(0, 2)`
        apply hno_cross 0 1 (by decide) 0 (by decide) 2 (by decide)
        refine ⟨u₀ * g 0 + v₀ * g 2, pair_lin_mem hS 0 2 _ _, ?_⟩
        rw [hβ0] at hβ_uv; push_cast at hβ_uv ⊢; linarith
      · -- `1 ≤ β ≤ sn - 1`
        have hβ_lt_sn : β < sn := by omega
        have ha_gt_β : β < a := by omega
        have hc_gt_β : β < c := by omega
        by_cases h1 : u₀ + 1 ≤ a - β ∧ v₀ + 1 ≤ c - β
        · -- Substitute `(u₀ + 1) g₀ = (c - β - (v₀ + 1)) g₂ + (d + β) g₃` into `h = a g₀ + b g₁` -> edge `(1, 3)` in `h`!
          apply hno_cross 0 1 (by decide) 1 (by decide) 3 (by decide)
          refine ⟨(a - (u₀ + 1)) * g 0 + (b - 1) * g 1 + (c - β - (v₀ + 1)) * g 2 + (d + β - 1) * g 3,
            by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (a - (u₀ + 1)) (b - 1) (c - β - (v₀ + 1)) (d + β - 1) 0 0, ?_⟩
          have _hc0 : ((a - (u₀ + 1) : ℕ) : ℤ) = (a : ℤ) - u₀ - 1 := by omega
          have _hc1 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
          have _hc2 : ((c - β - (v₀ + 1) : ℕ) : ℤ) = (c : ℤ) - β - v₀ - 1 := by omega
          have _hc3 : ((d + β - 1 : ℕ) : ℤ) = (d : ℤ) + β - 1 := by omega
          push_cast at hβ_uv ⊢; simp only [_hc0, _hc1, _hc2, _hc3, hs0, hs1] at hh0 hh1 hβ_uv ⊢; ring_nf at hh0 hh1 hβ_uv ⊢; linarith only [hh0, hh1, hβ_uv]
        · by_cases h2 : a - β < u₀ + 1
          · -- Substitute `(b + β) g₁` into `H*(h) = (μ + 1) g₀ + ν g₁` -> edge `(0, 2)` in `H*(h)`!
            apply (hno_up 0 1 (by decide)).1
            refine ⟨(μ + (u₀ + 1 - (a - β))) * g 0 + (ν - (b + β)) * g 1 + v₀ * g 2,
              by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (μ + (u₀ + 1 - (a - β))) (ν - (b + β)) v₀ 0 0 0, ?_⟩
            have _hc0 : ((u₀ + 1 - (a - β) : ℕ) : ℤ) = (u₀ : ℤ) + 1 - ((a : ℤ) - β) := by omega
            have _hc1 : ((ν - (b + β) : ℕ) : ℤ) = (ν : ℤ) - b - β := by omega
            change _ = Hstar g F h - g 0 - g 2
            push_cast at hHstar_0 hβ_uv ⊢; simp only [_hc0, _hc1, hs0] at hh0 hHstar_0 hβ_uv ⊢; ring_nf at hh0 hHstar_0 hβ_uv ⊢; linarith only [hh0, hHstar_0, hβ_uv]
          · have h3 : c - β < v₀ + 1 := by omega
            -- Substitute `(d + β) g₃` into `H*(h) = (γ + 1) g₂ + η g₃` -> edge `(0, 2)` in `H*(h)`!
            apply (hno_up 0 1 (by decide)).1
            refine ⟨u₀ * g 0 + (γ + (v₀ + 1 - (c - β))) * g 2 + (η - (d + β)) * g 3,
              by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS u₀ 0 (γ + (v₀ + 1 - (c - β))) (η - (d + β)) 0 0, ?_⟩
            have _hc0 : ((v₀ + 1 - (c - β) : ℕ) : ℤ) = (v₀ : ℤ) + 1 - ((c : ℤ) - β) := by omega
            have _hc1 : ((η - (d + β) : ℕ) : ℤ) = (η : ℤ) - d - β := by omega
            change _ = Hstar g F h - g 0 - g 2
            push_cast at hHstar_1 hβ_uv ⊢; simp only [_hc0, _hc1, hs1] at hh1 hHstar_1 hβ_uv ⊢; ring_nf at hh1 hHstar_1 hβ_uv ⊢; linarith only [hh1, hHstar_1, hβ_uv]

set_option maxHeartbeats 1200000 in
/-- Third-pair no-wrap (negative case `s ≤ -2`). -/
private theorem third_pair_linear_shift_neg {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (hNowrap : Nowrap6Hyp)
    {h : ℕ} (hh : h ∈ B123 g) {s : ℤ} (hHs : Hstar g F h - (h : ℤ) = s * (δ : ℤ))
    (hs_neg : s ≤ -2)
    {a b c d ξ ζ μ ν γ η α β w25 w05 w03 : ℕ}
    (hrep0 : IsUnwrappedRep6 g 0 h a b) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hrep1 : IsUnwrappedRep6 g 1 h c d) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hrep2 : IsUnwrappedRep6 g 2 h ξ ζ) (hξ1 : 1 ≤ ξ) (hζ1 : 1 ≤ ζ)
    (hw25 : (w25 : ℤ) = W25 g F h) (hrepW25 : IsUnwrappedRep6 g 0 w25 μ ν)
    (hw05 : (w05 : ℤ) = W05 g F h) (hrepW05 : IsUnwrappedRep6 g 1 w05 γ η)
    (hw03 : (w03 : ℤ) = W03 g F h) (hrepW03 : IsUnwrappedRep6 g 2 w03 α β)
    (hlin0 : (μ + 1 : ℤ) = (a : ℤ) - s ∧ (ν : ℤ) = (b : ℤ) + s)
    (hlin1 : (γ + 1 : ℤ) = (c : ℤ) - s ∧ (η : ℤ) = (d : ℤ) + s) :
    (α + 1 : ℤ) = (ξ : ℤ) - s ∧ (β : ℤ) = (ζ : ℤ) + s := by
  obtain ⟨hh_mem, hvert, hno_cross⟩ := B123_spec hS hh
  have hno_up := Hstar_no_nonPureUP hS hh
  have hs0 : (g 1 : ℤ) = (g 0 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step0 hS
  have hs1 : (g 3 : ℤ) = (g 2 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step1 hS
  have hs2 : (g 5 : ℤ) = (g 4 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step2 hS
  have hδ : (0 : ℤ) < (δ : ℤ) := by exact_mod_cast hS.hδ
  have hHstar_2 : Hstar g F h = ((α + 1 : ℕ) : ℤ) * g 4 + (β : ℤ) * g 5 := by
    have hw : (α : ℤ) * g 4 + (β : ℤ) * g 5 = (w03 : ℤ) := by exact_mod_cast hrepW03.2.2
    rw [hw03] at hw
    unfold Hstar W03 at *; push_cast; linarith
  have hHstar_0 : Hstar g F h = ((μ + 1 : ℕ) : ℤ) * g 0 + (ν : ℤ) * g 1 := by
    have hw : (μ : ℤ) * g 0 + (ν : ℤ) * g 1 = (w25 : ℤ) := by exact_mod_cast hrepW25.2.2
    rw [hw25] at hw
    unfold Hstar W25 at *; push_cast; linarith
  have hHstar_1 : Hstar g F h = ((γ + 1 : ℕ) : ℤ) * g 2 + (η : ℤ) * g 3 := by
    have hw : (γ : ℤ) * g 2 + (η : ℤ) * g 3 = (w05 : ℤ) := by exact_mod_cast hrepW05.2.2
    rw [hw05] at hw
    unfold Hstar W05 at *; push_cast; linarith
  have hh0 : (a : ℤ) * g 0 + (b : ℤ) * g 1 = h := by exact_mod_cast hrep0.2.2
  have hh1 : (c : ℤ) * g 2 + (d : ℤ) * g 3 = h := by exact_mod_cast hrep1.2.2
  have hh2 : (ξ : ℤ) * g 4 + (ζ : ℤ) * g 5 = h := by exact_mod_cast hrep2.2.2
  have hmul_eq : (((α + 1 : ℤ) - ((ξ : ℤ) - s)) * (g 4 : ℤ)) =
      (((ζ : ℤ) + s - (β : ℤ)) * (g 5 : ℤ)) := by
    push_cast at hHstar_2; simp only [hs2] at hHstar_2 hh2 ⊢; ring_nf at hHstar_2 hh2 hHs ⊢; linarith only [hHstar_2, hh2, hHs]
  obtain ⟨k₄, hk4_a, hk4_b⟩ := cLo_cHi_dvd_of_mul_eq hS 2 hmul_eq
  have hclo_mul : (cLo6 g 2 : ℤ) * g 4 = (cHi6 g 2 : ℤ) * g 5 := by
    exact_mod_cast cLo_mul_eq_cHi_mul g 2
  have hchi_lt : cHi6 g 2 < cLo6 g 2 := cHi_lt_cLo hS 2
  suffices hk4_zero : k₄ = 0 by
    rw [hk4_zero, zero_mul] at hk4_a hk4_b
    omega
  · -- Case `s ≤ -2`: set `s' := (-s).toNat ≥ 2`, `H_*(h) = H*(h) + δ = h - (s' - 1) δ`
    set sp : ℕ := (-s).toNat
    have hsp : (sp : ℤ) = -s := Int.toNat_of_nonneg (by omega)
    have hsp_ge2 : 2 ≤ sp := by omega
    have hnot_pos : ¬ (1 ≤ k₄) := by
      intro hge
      have hα_lt : (α : ℤ) < (cLo6 g 2 : ℤ) := by exact_mod_cast hrepW03.1
      nlinarith only [hge, hk4_a, hα_lt, hξ1, hs_neg]
    have hnot_le_neg2 : ¬ (k₄ ≤ -2) := by
      intro hle
      have hξ_lt : (ξ : ℤ) < (cLo6 g 2 : ℤ) := by exact_mod_cast hrep2.1
      have hsp_gt : (cLo6 g 2 : ℤ) < (sp : ℤ) := by nlinarith only [hle, hk4_a, hξ_lt, hsp]
      -- `b ≥ sp > c₄₅`; substitute `c₄₅ g₁ = c₄₅ g₀ + (c₄₅ - c₅₄) g₅` into `h = a g₀ + b g₁` -> edge `(0, 5)` in `h`!
      have hb_ge : cLo6 g 2 ≤ b := by omega
      have hdiff_c : 1 ≤ cLo6 g 2 - cHi6 g 2 := by omega
      apply hno_cross 0 2 (by decide) 0 (by decide) 5 (by decide)
      refine ⟨(a + cLo6 g 2 - 1) * g 0 + (b - cLo6 g 2) * g 1 + (cLo6 g 2 - cHi6 g 2 - 1) * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (a + cLo6 g 2 - 1) (b - cLo6 g 2) 0 0 0 (cLo6 g 2 - cHi6 g 2 - 1), ?_⟩
      have _hc0 : ((a + cLo6 g 2 - 1 : ℕ) : ℤ) = (a : ℤ) + cLo6 g 2 - 1 := by omega
      have _hc1 : ((b - cLo6 g 2 : ℕ) : ℤ) = (b : ℤ) - cLo6 g 2 := by omega
      have _hc2 : ((cLo6 g 2 - cHi6 g 2 - 1 : ℕ) : ℤ) = (cLo6 g 2 : ℤ) - cHi6 g 2 - 1 := by omega
      push_cast; simp only [_hc0, _hc1, _hc2, hs0, hs2] at hh0 hclo_mul ⊢; ring_nf at hh0 hclo_mul ⊢; linarith only [hh0, hclo_mul]
    by_contra hne
    have hk4_neg1 : k₄ = -1 := by omega
    -- `k₄ = -1`: `t₀ := c₄₅ - ξ ∈ [1, sp - 1]`, `α = (sp - 1) - t₀`
    set t₀ : ℕ := cLo6 g 2 - ξ
    have ht0_ge : 1 ≤ t₀ := by have : ξ < cLo6 g 2 := hrep2.1; omega
    have ht0_le : t₀ ≤ sp - 1 := by
      have : (α + 1 : ℤ) = (ξ : ℤ) + sp - cLo6 g 2 := by
        rw [hk4_neg1, neg_one_mul] at hk4_a; omega
      omega
    have hα_eq : α = (sp - 1) - t₀ := by
      have : (α + 1 : ℤ) = (ξ : ℤ) + sp - cLo6 g 2 := by
        rw [hk4_neg1, neg_one_mul] at hk4_a; omega
      omega
    have hb_gt : t₀ < b := by omega
    have hd_gt : t₀ < d := by omega
    have ht0_le_h : t₀ * δ ≤ h := by
      have hEq : ((a + t₀ : ℕ) : ℤ) * g 0 + ((b - t₀ : ℕ) : ℤ) * g 1 = (h : ℤ) - (t₀ : ℤ) * δ := by
        have _hc0 : ((b - t₀ : ℕ) : ℤ) = (b : ℤ) - t₀ := by omega
        push_cast; rw [_hc0, ← hh0, hs0]; ring
      have hnn : (0 : ℤ) ≤ ((a + t₀ : ℕ) : ℤ) * g 0 + ((b - t₀ : ℕ) : ℤ) * g 1 := by positivity
      omega
    set ht0 : ℕ := h - t₀ * δ
    have hht0_z : (ht0 : ℤ) = (h : ℤ) - (t₀ : ℤ) * δ := by omega
    -- All 8 cross-edges between `{4, 5}` and `{0, 1, 2, 3}` vanish in `ht0 = h - t₀ δ`
    have hno_cross_t0 : ∀ u ∈ matchedPair 2, ∀ v : Fin 6, v ∉ matchedPair 2 →
        ¬ IntMem H ((ht0 : ℤ) - (g u : ℤ) - (g v : ℤ)) := by
      have hw05_eq : (γ : ℤ) * g 2 + (η : ℤ) * g 3 = F - h + g 0 + g 5 := by
        have h1 : (γ : ℤ) * g 2 + (η : ℤ) * g 3 = w05 := by exact_mod_cast hrepW05.2.2
        rw [h1, hw05]; rfl
      have hw25_eq : (μ : ℤ) * g 0 + (ν : ℤ) * g 1 = F - h + g 2 + g 5 := by
        have h1 : (μ : ℤ) * g 0 + (ν : ℤ) * g 1 = w25 := by exact_mod_cast hrepW25.2.2
        rw [h1, hw25]; rfl
      have hγ_ge : t₀ + 1 ≤ γ := by omega
      have hμ_ge : t₀ + 1 ≤ μ := by omega
      intro u hu v hv
      have hfin_u : u = 4 ∨ u = 5 := by
        simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu
        exact hu
      have hfin_v : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
        fin_cases v <;> simp [matchedPair, matchedPairK] at hv ⊢
      suffices hcomp : IntMem H (F - ((ht0 : ℤ) - (g u : ℤ) - (g v : ℤ))) from
        fun hm => (hS.symmetric _).mp hm hcomp
      rcases hfin_u with rfl | rfl <;> rcases hfin_v with rfl | rfl | rfl | rfl
      · -- u=4, v=0: `W05 + (t₀ - 1) δ`
        refine ⟨(γ - (t₀ - 1)) * g 2 + (η + (t₀ - 1)) * g 3, pair_lin_mem hS 2 3 _ _, ?_⟩
        have _hc0 : ((t₀ - 1 : ℕ) : ℤ) = (t₀ : ℤ) - 1 := by omega
        have _hc1 : ((γ - (t₀ - 1) : ℕ) : ℤ) = (γ : ℤ) - (t₀ : ℤ) + 1 := by omega
        push_cast; rw [_hc0, _hc1]; simp only [hs0, hs1, hs2] at hw05_eq hw25_eq ⊢; ring_nf at hw05_eq hw25_eq ⊢; first | linarith only [hw05_eq] | linarith only [hw25_eq] | linarith only [hw05_eq, hht0_z] | linarith only [hw25_eq, hht0_z]
      · -- u=4, v=1: `W05 + t₀ δ`
        refine ⟨(γ - t₀) * g 2 + (η + t₀) * g 3, pair_lin_mem hS 2 3 _ _, ?_⟩
        have _hc0 : ((γ - t₀ : ℕ) : ℤ) = (γ : ℤ) - t₀ := by omega
        push_cast; rw [_hc0]; simp only [hs0, hs1, hs2] at hw05_eq hw25_eq ⊢; ring_nf at hw05_eq hw25_eq ⊢; first | linarith only [hw05_eq] | linarith only [hw25_eq] | linarith only [hw05_eq, hht0_z] | linarith only [hw25_eq, hht0_z]
      · -- u=4, v=2: `W25 + (t₀ - 1) δ`
        refine ⟨(μ - (t₀ - 1)) * g 0 + (ν + (t₀ - 1)) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
        have _hc0 : ((t₀ - 1 : ℕ) : ℤ) = (t₀ : ℤ) - 1 := by omega
        have _hc1 : ((μ - (t₀ - 1) : ℕ) : ℤ) = (μ : ℤ) - (t₀ : ℤ) + 1 := by omega
        push_cast; rw [_hc0, _hc1]; simp only [hs0, hs1, hs2] at hw05_eq hw25_eq ⊢; ring_nf at hw05_eq hw25_eq ⊢; first | linarith only [hw05_eq] | linarith only [hw25_eq] | linarith only [hw05_eq, hht0_z] | linarith only [hw25_eq, hht0_z]
      · -- u=4, v=3: `W25 + t₀ δ`
        refine ⟨(μ - t₀) * g 0 + (ν + t₀) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
        have _hc0 : ((μ - t₀ : ℕ) : ℤ) = (μ : ℤ) - t₀ := by omega
        push_cast; rw [_hc0]; simp only [hs0, hs1, hs2] at hw05_eq hw25_eq ⊢; ring_nf at hw05_eq hw25_eq ⊢; first | linarith only [hw05_eq] | linarith only [hw25_eq] | linarith only [hw05_eq, hht0_z] | linarith only [hw25_eq, hht0_z]
      · -- u=5, v=0: `W05 + t₀ δ`
        refine ⟨(γ - t₀) * g 2 + (η + t₀) * g 3, pair_lin_mem hS 2 3 _ _, ?_⟩
        have _hc0 : ((γ - t₀ : ℕ) : ℤ) = (γ : ℤ) - t₀ := by omega
        push_cast; rw [_hc0]; simp only [hs0, hs1, hs2] at hw05_eq hw25_eq ⊢; ring_nf at hw05_eq hw25_eq ⊢; first | linarith only [hw05_eq] | linarith only [hw25_eq] | linarith only [hw05_eq, hht0_z] | linarith only [hw25_eq, hht0_z]
      · -- u=5, v=1: `W05 + (t₀ + 1) δ`
        refine ⟨(γ - (t₀ + 1)) * g 2 + (η + t₀ + 1) * g 3, pair_lin_mem hS 2 3 _ _, ?_⟩
        have _hc0 : ((γ - (t₀ + 1) : ℕ) : ℤ) = (γ : ℤ) - t₀ - 1 := by omega
        push_cast; rw [_hc0]; simp only [hs0, hs1, hs2] at hw05_eq hw25_eq ⊢; ring_nf at hw05_eq hw25_eq ⊢; first | linarith only [hw05_eq] | linarith only [hw25_eq] | linarith only [hw05_eq, hht0_z] | linarith only [hw25_eq, hht0_z]
      · -- u=5, v=2: `W25 + t₀ δ`
        refine ⟨(μ - t₀) * g 0 + (ν + t₀) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
        have _hc0 : ((μ - t₀ : ℕ) : ℤ) = (μ : ℤ) - t₀ := by omega
        push_cast; rw [_hc0]; simp only [hs0, hs1, hs2] at hw05_eq hw25_eq ⊢; ring_nf at hw05_eq hw25_eq ⊢; first | linarith only [hw05_eq] | linarith only [hw25_eq] | linarith only [hw05_eq, hht0_z] | linarith only [hw25_eq, hht0_z]
      · -- u=5, v=3: `W25 + (t₀ + 1) δ`
        refine ⟨(μ - (t₀ + 1)) * g 0 + (ν + t₀ + 1) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
        have _hc0 : ((μ - (t₀ + 1) : ℕ) : ℤ) = (μ : ℤ) - t₀ - 1 := by omega
        push_cast; rw [_hc0]; simp only [hs0, hs1, hs2] at hw05_eq hw25_eq ⊢; ring_nf at hw05_eq hw25_eq ⊢; first | linarith only [hw05_eq] | linarith only [hw25_eq] | linarith only [hw05_eq, hht0_z] | linarith only [hw25_eq, hht0_z]
    have ht0_mem : ht0 ∈ H := by
      have : ht0 = (a + t₀) * g 0 + (b - t₀) * g 1 := by
        have _hc0 : ((b - t₀ : ℕ) : ℤ) = (b : ℤ) - t₀ := by omega
        have hEq : (ht0 : ℤ) = ((a + t₀ : ℕ) : ℤ) * g 0 + ((b - t₀ : ℕ) : ℤ) * g 1 := by
          push_cast; rw [_hc0, hht0_z, ← hh0, hs0]; ring
        exact_mod_cast hEq
      rw [this]; exact pair_lin_mem hS 0 1 _ _
    have ht0_out : ∃ v : Fin 6, v ∉ matchedPair 2 ∧ IntMem H ((ht0 : ℤ) - (g v : ℤ)) := by
      refine ⟨1, by decide, ⟨(a + t₀) * g 0 + (b - t₀ - 1) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩⟩
      have _hc0 : ((b - t₀ - 1 : ℕ) : ℤ) = (b : ℤ) - t₀ - 1 := by omega
      push_cast; rw [_hc0]; rw [hht0_z, ← hh0, hs0]; ring
    by_cases hζ_ge : t₀ ≤ ζ
    · -- Wrapped on `{4, 5}`: `0 * g₄ + (c₅₄ + ζ - t₀) g₅ = ht0`
      have hwrap : 0 * g 4 + (cHi6 g 2 + (ζ - t₀)) * g 5 = ht0 := by
        have _hc0 : ((ζ - t₀ : ℕ) : ℤ) = (ζ : ℤ) - t₀ := by omega
        have _hc1 : (t₀ : ℤ) = (cLo6 g 2 : ℤ) - ξ := by have : ξ < cLo6 g 2 := hrep2.1; omega
        have hEq : ((0 * g 4 + (cHi6 g 2 + (ζ - t₀)) * g 5 : ℕ) : ℤ) = (ht0 : ℤ) := by
          push_cast; rw [_hc0, hht0_z, ← hh2, _hc1]; simp only [hs2] at hclo_mul ⊢; ring_nf at hclo_mul ⊢; linarith only [hclo_mul]
        exact_mod_cast hEq
      have hu := nowrap_pair hS hNowrap 2 ht0_mem hno_cross_t0 ht0_out _ _ hwrap
      have : cHi6 g 2 + (ζ - t₀) < cHi6 g 2 := hu.2.1; omega
    · -- `ζ < t₀`: `M' := c₅₄ - (t₀ - ζ) < c₅₄`, `ht0 = M' g₅`
      set M' : ℕ := cHi6 g 2 - (t₀ - ζ)
      have hM'_pos : 1 ≤ M' := by
        have : (β : ℤ) = (ζ : ℤ) - sp + cHi6 g 2 := by
          rw [hk4_neg1, neg_one_mul] at hk4_b; omega
        omega
      have hM'_lt : M' < cHi6 g 2 := by omega
      have hM'_eq : 0 * g 4 + M' * g 5 = ht0 := by
        have _hc0 : (M' : ℤ) = (cHi6 g 2 : ℤ) + ζ - t₀ := by omega
        have _hc1 : (t₀ : ℤ) = (cLo6 g 2 : ℤ) - ξ := by have : ξ < cLo6 g 2 := hrep2.1; omega
        have hEq : ((0 * g 4 + M' * g 5 : ℕ) : ℤ) = (ht0 : ℤ) := by
          push_cast; rw [_hc0, hht0_z, ← hh2, _hc1]; simp only [hs2] at hclo_mul ⊢; ring_nf at hclo_mul ⊢; linarith only [hclo_mul]
        exact_mod_cast hEq
      have hno_g4 : ¬ IntMem H ((ht0 : ℤ) - (g 4 : ℤ)) := by
        intro h4
        obtain ⟨m, hm, hmEq⟩ := h4
        obtain ⟨x, hx⟩ := mem_H_weightedDegree hS hm
        have hx0 : ∀ v : Fin 6, v ∉ matchedPair 2 → x v = 0 := by
          intro v hv
          by_contra hne0
          have hvpos : 1 ≤ x v := Nat.pos_of_ne_zero hne0
          let y : Fin 6 → ℕ := fun j => if j = v then x j - 1 else x j
          have hy : weightedDegree g y + g v = m := by
            rw [← hx]
            have h1 : weightedDegree g x = ∑ j ∈ Finset.univ.erase v, x j * g j + x v * g v := by
              rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_comm]
            have h2 : weightedDegree g y = ∑ j ∈ Finset.univ.erase v, x j * g j + (x v - 1) * g v := by
              rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_comm]
              congr 1
              · apply Finset.sum_congr rfl; intro j hj; simp [y, Finset.ne_of_mem_erase hj]
              · simp [y]
            rw [h1, h2]
            have hsub1 := Nat.sub_add_cancel hvpos
            calc ∑ j ∈ Finset.univ.erase v, x j * g j + (x v - 1) * g v + g v
                = ∑ j ∈ Finset.univ.erase v, x j * g j + ((x v - 1) + 1) * g v := by ring
              _ = ∑ j ∈ Finset.univ.erase v, x j * g j + x v * g v := by rw [hsub1]
          have hmem_sub : m - g v ∈ H := by
            have : m - g v = weightedDegree g y := by omega
            rw [this, ← hS.generates]; exact (mem_closure_iff_weightedDegree g).mpr ⟨y, rfl⟩
          exact hno_cross_t0 4 (by decide) v hv ⟨m - g v, hmem_sub, by omega⟩
        have hrep4 : (x 4 + 1) * g 4 + x 5 * g 5 = ht0 := by
          rw [weightedDegree_fin6] at hx
          have h0 := hx0 0 (by decide); have h1 := hx0 1 (by decide)
          have h2 := hx0 2 (by decide); have h3 := hx0 3 (by decide)
          simp only [h0, h1, h2, h3, zero_mul, zero_add] at hx
          have hm_nat : m + g 4 = ht0 := by omega
          linarith
        have hu1 := nowrap_pair hS hNowrap 2 ht0_mem hno_cross_t0 ht0_out 0 M' hM'_eq
        have hu2 := nowrap_pair hS hNowrap 2 ht0_mem hno_cross_t0 ht0_out (x 4 + 1) (x 5) hrep4
        have := (unwrapped_unique hS 2 hu1 hu2).1
        omega
      obtain ⟨Y', hY'_mem, hY'_eq⟩ := hS.symmetric.complement_of_gap hno_g4
      obtain ⟨xY, hxY⟩ := mem_H_weightedDegree hS hY'_mem
      have hY_excl (idx : Fin 6) (hcomp : IntMem H (F - ((Y' : ℤ) - (g idx : ℤ)))) : xY idx = 0 := by
        by_contra hne0
        have hvpos : 1 ≤ xY idx := Nat.pos_of_ne_zero hne0
        let y : Fin 6 → ℕ := fun j => if j = idx then xY j - 1 else xY j
        have hy : weightedDegree g y + g idx = Y' := by
          rw [← hxY]
          have h1 : weightedDegree g xY = ∑ j ∈ Finset.univ.erase idx, xY j * g j + xY idx * g idx := by
            rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx), add_comm]
          have h2 : weightedDegree g y = ∑ j ∈ Finset.univ.erase idx, xY j * g j + (xY idx - 1) * g idx := by
            rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx), add_comm]
            congr 1
            · apply Finset.sum_congr rfl; intro j hj; simp [y, Finset.ne_of_mem_erase hj]
            · simp [y]
          rw [h1, h2]
          have hsub1 := Nat.sub_add_cancel hvpos
          calc ∑ j ∈ Finset.univ.erase idx, xY j * g j + (xY idx - 1) * g idx + g idx
              = ∑ j ∈ Finset.univ.erase idx, xY j * g j + ((xY idx - 1) + 1) * g idx := by ring
            _ = ∑ j ∈ Finset.univ.erase idx, xY j * g j + xY idx * g idx := by rw [hsub1]
        have hYsub : IntMem H ((Y' : ℤ) - (g idx : ℤ)) := by
          refine ⟨weightedDegree g y, ?_, by omega⟩
          rw [← hS.generates]; exact (mem_closure_iff_weightedDegree g).mpr ⟨y, rfl⟩
        exact (hS.symmetric _).mp hYsub hcomp
      have hxY0 : xY 0 = 0 := hY_excl 0 (by
        refine ⟨(M' - 1) * g 5 + 1 * g 1, pair_lin_mem hS 5 1 _ _, ?_⟩
        have _hc0 : ((M' - 1 : ℕ) : ℤ) = (M' : ℤ) - 1 := by omega
        have hM'z : (M' : ℤ) * g 5 = (ht0 : ℤ) := by
          have : M' * g 5 = ht0 := by omega
          exact_mod_cast this
        push_cast; rw [_hc0]; linarith only [hY'_eq, hM'z, hs0, hs1, hs2])
      have hxY2 : xY 2 = 0 := hY_excl 2 (by
        refine ⟨(M' - 1) * g 5 + 1 * g 3, pair_lin_mem hS 5 3 _ _, ?_⟩
        have _hc0 : ((M' - 1 : ℕ) : ℤ) = (M' : ℤ) - 1 := by omega
        have hM'z : (M' : ℤ) * g 5 = (ht0 : ℤ) := by
          have : M' * g 5 = ht0 := by omega
          exact_mod_cast this
        push_cast; rw [_hc0]; linarith only [hY'_eq, hM'z, hs0, hs1, hs2])
      have hxY4 : xY 4 = 0 := hY_excl 4 (by refine ⟨ht0, ht0_mem, by linarith⟩)
      have hxY5 : xY 5 = 0 := hY_excl 5 (by
        refine ⟨(a + (t₀ - 1)) * g 0 + (b - (t₀ - 1)) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
        have _hc0 : ((t₀ - 1 : ℕ) : ℤ) = (t₀ : ℤ) - 1 := by omega
        have _hc1 : ((b - (t₀ - 1) : ℕ) : ℤ) = (b : ℤ) - (t₀ : ℤ) + 1 := by omega
        push_cast; rw [_hc0, _hc1]; simp only [hs0, hs2] at hh0 hY'_eq hht0_z ⊢; ring_nf at hh0 hY'_eq hht0_z ⊢; linarith only [hh0, hY'_eq, hht0_z])
      set u₀ := xY 1
      set v₀ := xY 3
      have hY_uv : Y' = u₀ * g 1 + v₀ * g 3 := by
        rw [← hxY, weightedDegree_fin6, hxY0, hxY2, hxY4, hxY5]; ring
      have hα_uv : ((u₀ + 1 : ℕ) : ℤ) * g 1 + ((v₀ + 1 : ℕ) : ℤ) * g 3 = (h : ℤ) - (α : ℤ) * δ := by
        have hY_uv' : (Y' : ℤ) = (u₀ : ℤ) * g 1 + (v₀ : ℤ) * g 3 := by exact_mod_cast hY_uv
        have hα_z : (α : ℤ) = (sp : ℤ) - 1 - t₀ := by omega
        unfold Hstar at hHs
        push_cast; rw [hα_z, hsp]; linarith only [hY_uv', hY'_eq, hht0_z, hHs, hs0, hs1, hs2]
      -- Note: `H_*(h) - g 1 - g 3 = F - (h - g 4) ∉ H`!
      have hHsub_nc13 : ¬ IntMem H (Hstar g F h + (δ : ℤ) - g 1 - g 3) := by
        have : Hstar g F h + (δ : ℤ) - g 1 - g 3 = F - ((h : ℤ) - g 4) := by
          unfold Hstar; linarith only [hs0, hs1, hs2]
        rw [this]; exact (hS.symmetric _).mp (hvert 4)
      by_cases hα0 : α = 0
      · apply hno_cross 0 1 (by decide) 1 (by decide) 3 (by decide)
        refine ⟨u₀ * g 1 + v₀ * g 3, pair_lin_mem hS 1 3 _ _, ?_⟩
        rw [hα0] at hα_uv; push_cast at hα_uv ⊢; linarith
      · have hα_lt : α < sp - 1 := by omega
        have hb_gt_α : α < b := by omega
        have hd_gt_α : α < d := by omega
        by_cases h1 : u₀ + 1 ≤ b - α ∧ v₀ + 1 ≤ d - α
        · -- Substitute `(u₀ + 1) g₁ = (c + α) g₂ + (d - α - (v₀ + 1)) g₃` into `h = a g₀ + b g₁` -> edge `(0, 2)` in `h`!
          apply hno_cross 0 1 (by decide) 0 (by decide) 2 (by decide)
          refine ⟨(a - 1) * g 0 + (b - (u₀ + 1)) * g 1 + (c + α - 1) * g 2 + (d - α - (v₀ + 1)) * g 3,
            by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (a - 1) (b - (u₀ + 1)) (c + α - 1) (d - α - (v₀ + 1)) 0 0, ?_⟩
          have _hc0 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
          have _hc1 : ((b - (u₀ + 1) : ℕ) : ℤ) = (b : ℤ) - u₀ - 1 := by omega
          have _hc2 : ((c + α - 1 : ℕ) : ℤ) = (c : ℤ) + α - 1 := by omega
          have _hc3 : ((d - α - (v₀ + 1) : ℕ) : ℤ) = (d : ℤ) - α - v₀ - 1 := by omega
          push_cast at hα_uv ⊢; simp only [_hc0, _hc1, _hc2, _hc3, hs0, hs1] at hh0 hh1 hα_uv ⊢; ring_nf at hh0 hh1 hα_uv ⊢; linarith only [hh0, hh1, hα_uv]
        · by_cases h2 : b - α < u₀ + 1
          · -- Substitute `(a + α) g₀` into `H_*(h) = μ g₀ + (ν + 1) g₁` -> edge `(1, 3)` in `H_*(h)`!
            apply hHsub_nc13
            refine ⟨(μ - (a + α)) * g 0 + (ν + (u₀ + 1 - (b - α))) * g 1 + v₀ * g 3,
              by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (μ - (a + α)) (ν + (u₀ + 1 - (b - α))) 0 v₀ 0 0, ?_⟩
            have _hc0 : ((μ - (a + α) : ℕ) : ℤ) = (μ : ℤ) - a - α := by omega
            have _hc1 : ((u₀ + 1 - (b - α) : ℕ) : ℤ) = (u₀ : ℤ) + 1 - ((b : ℤ) - α) := by omega
            push_cast at hHstar_0 hα_uv ⊢; simp only [_hc0, _hc1, hs0] at hh0 hHstar_0 hα_uv ⊢; ring_nf at hh0 hHstar_0 hα_uv ⊢; linarith only [hh0, hHstar_0, hα_uv]
          · have h3 : d - α < v₀ + 1 := by omega
            -- Substitute `(c + α) g₂` into `H_*(h) = γ g₂ + (η + 1) g₃` -> edge `(1, 3)` in `H_*(h)`!
            apply hHsub_nc13
            refine ⟨u₀ * g 1 + (γ - (c + α)) * g 2 + (η + (v₀ + 1 - (d - α))) * g 3,
              by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 u₀ (γ - (c + α)) (η + (v₀ + 1 - (d - α))) 0 0, ?_⟩
            have _hc0 : ((γ - (c + α) : ℕ) : ℤ) = (γ : ℤ) - c - α := by omega
            have _hc1 : ((v₀ + 1 - (d - α) : ℕ) : ℤ) = (v₀ : ℤ) + 1 - ((d : ℤ) - α) := by omega
            push_cast at hHstar_1 hα_uv ⊢; simp only [_hc0, _hc1, hs1] at hh1 hHstar_1 hα_uv ⊢; ring_nf at hh1 hHstar_1 hα_uv ⊢; linarith only [hh1, hHstar_1, hα_uv]

/-- Third-pair no-wrap when pairs `0` and `1` already shift linearly by `s` (`s ≥ 1` or `s ≤ -2`). -/
private theorem third_pair_linear_shift {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (hNowrap : Nowrap6Hyp)
    {h : ℕ} (hh : h ∈ B123 g) {s : ℤ} (hHs : Hstar g F h - (h : ℤ) = s * (δ : ℤ))
    (hs_range : 1 ≤ s ∨ s ≤ -2)
    {a b c d ξ ζ μ ν γ η α β w25 w05 w03 : ℕ}
    (hrep0 : IsUnwrappedRep6 g 0 h a b) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hrep1 : IsUnwrappedRep6 g 1 h c d) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hrep2 : IsUnwrappedRep6 g 2 h ξ ζ) (hξ1 : 1 ≤ ξ) (hζ1 : 1 ≤ ζ)
    (hw25 : (w25 : ℤ) = W25 g F h) (hrepW25 : IsUnwrappedRep6 g 0 w25 μ ν)
    (hw05 : (w05 : ℤ) = W05 g F h) (hrepW05 : IsUnwrappedRep6 g 1 w05 γ η)
    (hw03 : (w03 : ℤ) = W03 g F h) (hrepW03 : IsUnwrappedRep6 g 2 w03 α β)
    (hlin0 : (μ + 1 : ℤ) = (a : ℤ) - s ∧ (ν : ℤ) = (b : ℤ) + s)
    (hlin1 : (γ + 1 : ℤ) = (c : ℤ) - s ∧ (η : ℤ) = (d : ℤ) + s) :
    (α + 1 : ℤ) = (ξ : ℤ) - s ∧ (β : ℤ) = (ζ : ℤ) + s := by
  rcases hs_range with hs_pos | hs_neg
  · exact third_pair_linear_shift_pos hS hNowrap hh hHs hs_pos
      hrep0 ha1 hb1 hrep1 hc1 hd1 hrep2 hξ1 hζ1 hw25 hrepW25 hw05 hrepW05 hw03 hrepW03 hlin0 hlin1
  · exact third_pair_linear_shift_neg hS hNowrap hh hHs hs_neg
      hrep0 ha1 hb1 hrep1 hc1 hd1 hrep2 hξ1 hζ1 hw25 hrepW25 hw05 hrepW05 hw03 hrepW03 hlin0 hlin1

/-- Permuted `B123` invariance under `symPerm σ false`. -/
private theorem mem_B123_perm {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (σ : Equiv.Perm (Fin 3)) {h : ℕ} (hh : h ∈ B123 g) :
    h ∈ B123 (g ∘ symPerm σ false) := by
  let g' := g ∘ symPerm σ false
  have hS' := sixConstantStep_perm hS σ
  obtain ⟨_, hvert, hno_cross⟩ := B123_spec hS hh
  -- Also extract intra-pair edges of `h ∈ B123 g` (each `{2i, 2i+1}` is a connected component of size 2!)
  have hintra (i : Fin 3) :
      IntMem H ((h : ℤ) - (g ⟨2 * i.val, by omega⟩ : ℤ) - (g ⟨2 * i.val + 1, by omega⟩ : ℤ)) := by
    have hpart : matchedPair i ∈ compPartition g h := by
      rw [show compPartition g h = {matchedPair 0, matchedPair 1, matchedPair 2} from hh]
      fin_cases i <;> simp
    obtain ⟨C, hC⟩ := (mem_compPartition_iff g h _).mp hpart
    have h0m : (⟨2 * i.val, by omega⟩ : Fin 6) ∈ compVertices g h C := by
      rw [hC]; simp [matchedPair, matchedPairK]
    have h1m : (⟨2 * i.val + 1, by omega⟩ : Fin 6) ∈ compVertices g h C := by
      rw [hC]; simp [matchedPair, matchedPairK]
    obtain ⟨hf0, hC0⟩ := (compVertices_mem_iff g h C _).mp h0m
    obtain ⟨hf1, hC1⟩ := (compVertices_mem_iff g h C _).mp h1m
    have hreach : (GeneratorGraph.graph g h).Reachable ⟨_, hf0⟩ ⟨_, hf1⟩ :=
      SimpleGraph.ConnectedComponent.exact (hC0.trans hC1.symm)
    obtain ⟨w⟩ := hreach
    have hne' : (⟨2 * i.val, by omega⟩ : Fin 6) ≠ ⟨2 * i.val + 1, by omega⟩ := by
      fin_cases i <;> decide
    have hne01 : (⟨⟨2 * i.val, by omega⟩, hf0⟩ : GeneratorGraph.Vertex g h) ≠ ⟨⟨2 * i.val + 1, by omega⟩, hf1⟩ :=
      fun hEq => hne' (congrArg Subtype.val hEq)
    have hex_adj : ∃ y : GeneratorGraph.Vertex g h,
        (GeneratorGraph.graph g h).Adj ⟨⟨2 * i.val, by omega⟩, hf0⟩ y := by
      generalize hv0 : (⟨⟨2 * i.val, by omega⟩, hf0⟩ : GeneratorGraph.Vertex g h) = v0 at w hne01
      generalize hv1 : (⟨⟨2 * i.val + 1, by omega⟩, hf1⟩ : GeneratorGraph.Vertex g h) = v1 at w hne01
      cases w with
      | nil => exact (hne01 rfl).elim
      | cons hadj _ => exact ⟨_, hadj⟩
    obtain ⟨y, hadj⟩ := hex_adj
    have hy_in : y.val ∈ matchedPair i := by
      rw [← hC, compVertices_mem_iff]
      exact ⟨y.property, (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans hC0⟩
    simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hy_in
    have hy_eq : y.val = ⟨2 * i.val + 1, by omega⟩ := by
      rcases hy_in with hy0 | hy1
      · exact (hadj.1 (Subtype.ext hy0.symm)).elim
      · exact hy1
    have hadj2 := hadj.2
    rw [hy_eq] at hadj2
    exact (signedFace_pair_iff hS h hne').mp hadj2
  apply mem_B123_of_edges hS'
  · intro u; exact hvert (symPerm σ false u)
  · intro i
    have h0 : symPerm σ false ⟨2 * i.val, by omega⟩ = ⟨2 * (σ i).val, by omega⟩ := by
      fin_cases i <;> simp [symPerm]
    have h1 : symPerm σ false ⟨2 * i.val + 1, by omega⟩ = ⟨2 * (σ i).val + 1, by omega⟩ := by
      fin_cases i <;> simp [symPerm]
    simpa [g', h0, h1] using hintra (σ i)
  · intro i j hij u hu v hv
    have hu' : symPerm σ false u ∈ matchedPair (σ i) := by
      simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl
      · left; fin_cases i <;> simp [symPerm]
      · right; fin_cases i <;> simp [symPerm]
    have hv' : symPerm σ false v ∈ matchedPair (σ j) := by
      simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl
      · left; fin_cases j <;> simp [symPerm]
      · right; fin_cases j <;> simp [symPerm]
    exact hno_cross (σ i) (σ j) (fun hEq => hij (σ.injective hEq)) _ hu' _ hv'

/-- Lemma 5.1 (Single Line, Self-Line Involution, and No Third-Pair Wrap). -/
theorem lemma_5_1_o12_line {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (hNowrap : Nowrap6Hyp)
    (hCor23 : Cor23B123Hyp H g F) :
    (∀ h₁ ∈ B123 g, ∀ h₂ ∈ B123 g, h₁ % δ = h₂ % δ) ∧
    (∀ h ∈ B123 g,
      (∀ i j : Fin 3, i ≠ j →
        ¬ IntMem H (Hstar g F h - g ⟨2 * i.val, by omega⟩ - g ⟨2 * j.val, by omega⟩) ∧
        ¬ IntMem H (Hstar g F h - g ⟨2 * i.val, by omega⟩ - g ⟨2 * j.val + 1, by omega⟩)) ∧
      ∃ s : ℤ, Hstar g F h - (h : ℤ) = s * (δ : ℤ)) ∧
    (∀ h ∈ B123 g, ∀ s : ℤ, Hstar g F h - (h : ℤ) = s * (δ : ℤ) →
      (1 ≤ s ∨ s ≤ -2) →
      ∀ (a b c d ξ ζ μ ν γ η α β w25 w05 w03 : ℕ),
        IsUnwrappedRep6 g 0 h a b → IsUnwrappedRep6 g 1 h c d → IsUnwrappedRep6 g 2 h ξ ζ →
        (w25 : ℤ) = W25 g F h → IsUnwrappedRep6 g 0 w25 μ ν →
        (w05 : ℤ) = W05 g F h → IsUnwrappedRep6 g 1 w05 γ η →
        (w03 : ℤ) = W03 g F h → IsUnwrappedRep6 g 2 w03 α β →
        ((μ + 1 : ℤ) = (a : ℤ) - s ∧ (ν : ℤ) = (b : ℤ) + s ∧
         (γ + 1 : ℤ) = (c : ℤ) - s ∧ (η : ℤ) = (d : ℤ) + s ∧
         (α + 1 : ℤ) = (ξ : ℤ) - s ∧ (β : ℤ) = (ζ : ℤ) + s)) := by
  have hs0 : (g 1 : ℤ) = (g 0 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step0 hS
  have hs1 : (g 3 : ℤ) = (g 2 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step1 hS
  have hs2 : (g 5 : ℤ) = (g 4 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step2 hS
  -- Helper: two distinct elements `h₁, h₂ ∈ B123 g` are strictly incomparable on every pair `i`
  have hB123_incomp {h₁ h₂ : ℕ} (hh1 : h₁ ∈ B123 g) (hh2 : h₂ ∈ B123 g) (hne : h₁ ≠ h₂)
      (i : Fin 3) {a₁ b₁ a₂ b₂ : ℕ}
      (hr1 : IsUnwrappedRep6 g i h₁ a₁ b₁) (hr2 : IsUnwrappedRep6 g i h₂ a₂ b₂) :
      (a₂ < a₁ ∧ b₁ < b₂) ∨ (a₁ < a₂ ∧ b₂ < b₁) := by
    let j : Fin 3 := if i = 0 then 1 else 0
    have hij : i ≠ j := by fin_cases i <;> decide
    obtain ⟨_, hv1, hnc1⟩ := B123_spec hS hh1
    obtain ⟨_, hv2, hnc2⟩ := B123_spec hS hh2
    have hnot1 : ¬ (a₂ ≤ a₁ ∧ b₂ ≤ b₁) := by
      rintro ⟨hla, hlb⟩
      have hlt : a₂ < a₁ ∨ b₂ < b₁ := by
        by_contra hEq; apply hne
        have : a₁ = a₂ := by omega
        have : b₁ = b₂ := by omega
        rw [← hr1.2.2, ← hr2.2.2, ‹a₁ = a₂›, ‹b₁ = b₂›]
      rcases hlt with h | h
      · have hsum := intMem_add (hv2 ⟨2 * j.val, by omega⟩)
          (intMem_of_nat (pair_lin_mem hS ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩
            (a₁ - a₂ - 1) (b₁ - b₂)))
        apply hnc1 i j hij ⟨2 * i.val, by omega⟩ (by simp [matchedPair, matchedPairK])
          ⟨2 * j.val, by omega⟩ (by simp [matchedPair, matchedPairK])
        convert hsum using 1
        have e1 : (a₁ : ℤ) * g ⟨2 * i.val, by omega⟩ + (b₁ : ℤ) * g ⟨2 * i.val + 1, by omega⟩ = h₁ := by
          exact_mod_cast hr1.2.2
        have e2 : (a₂ : ℤ) * g ⟨2 * i.val, by omega⟩ + (b₂ : ℤ) * g ⟨2 * i.val + 1, by omega⟩ = h₂ := by
          exact_mod_cast hr2.2.2
        have _hc0 : ((a₁ - a₂ - 1 : ℕ) : ℤ) = (a₁ : ℤ) - a₂ - 1 := by omega
        have _hc1 : ((b₁ - b₂ : ℕ) : ℤ) = (b₁ : ℤ) - b₂ := by omega
        push_cast; rw [_hc0, _hc1]; linarith
      · have hsum := intMem_add (hv2 ⟨2 * j.val, by omega⟩)
          (intMem_of_nat (pair_lin_mem hS ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩
            (a₁ - a₂) (b₁ - b₂ - 1)))
        apply hnc1 i j hij ⟨2 * i.val + 1, by omega⟩ (by simp [matchedPair, matchedPairK])
          ⟨2 * j.val, by omega⟩ (by simp [matchedPair, matchedPairK])
        convert hsum using 1
        have e1 : (a₁ : ℤ) * g ⟨2 * i.val, by omega⟩ + (b₁ : ℤ) * g ⟨2 * i.val + 1, by omega⟩ = h₁ := by
          exact_mod_cast hr1.2.2
        have e2 : (a₂ : ℤ) * g ⟨2 * i.val, by omega⟩ + (b₂ : ℤ) * g ⟨2 * i.val + 1, by omega⟩ = h₂ := by
          exact_mod_cast hr2.2.2
        have _hc0 : ((a₁ - a₂ : ℕ) : ℤ) = (a₁ : ℤ) - a₂ := by omega
        have _hc1 : ((b₁ - b₂ - 1 : ℕ) : ℤ) = (b₁ : ℤ) - b₂ - 1 := by omega
        push_cast; rw [_hc0, _hc1]; linarith
    have hnot2 : ¬ (a₁ ≤ a₂ ∧ b₁ ≤ b₂) := by
      rintro ⟨hla, hlb⟩
      have hlt : a₁ < a₂ ∨ b₁ < b₂ := by
        by_contra hEq; apply hne
        have : a₁ = a₂ := by omega
        have : b₁ = b₂ := by omega
        rw [← hr1.2.2, ← hr2.2.2, ‹a₁ = a₂›, ‹b₁ = b₂›]
      rcases hlt with h | h
      · have hsum := intMem_add (hv1 ⟨2 * j.val, by omega⟩)
          (intMem_of_nat (pair_lin_mem hS ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩
            (a₂ - a₁ - 1) (b₂ - b₁)))
        apply hnc2 i j hij ⟨2 * i.val, by omega⟩ (by simp [matchedPair, matchedPairK])
          ⟨2 * j.val, by omega⟩ (by simp [matchedPair, matchedPairK])
        convert hsum using 1
        have e1 : (a₁ : ℤ) * g ⟨2 * i.val, by omega⟩ + (b₁ : ℤ) * g ⟨2 * i.val + 1, by omega⟩ = h₁ := by
          exact_mod_cast hr1.2.2
        have e2 : (a₂ : ℤ) * g ⟨2 * i.val, by omega⟩ + (b₂ : ℤ) * g ⟨2 * i.val + 1, by omega⟩ = h₂ := by
          exact_mod_cast hr2.2.2
        have _hc0 : ((a₂ - a₁ - 1 : ℕ) : ℤ) = (a₂ : ℤ) - a₁ - 1 := by omega
        have _hc1 : ((b₂ - b₁ : ℕ) : ℤ) = (b₂ : ℤ) - b₁ := by omega
        push_cast; rw [_hc0, _hc1]; linarith
      · have hsum := intMem_add (hv1 ⟨2 * j.val, by omega⟩)
          (intMem_of_nat (pair_lin_mem hS ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩
            (a₂ - a₁) (b₂ - b₁ - 1)))
        apply hnc2 i j hij ⟨2 * i.val + 1, by omega⟩ (by simp [matchedPair, matchedPairK])
          ⟨2 * j.val, by omega⟩ (by simp [matchedPair, matchedPairK])
        convert hsum using 1
        have e1 : (a₁ : ℤ) * g ⟨2 * i.val, by omega⟩ + (b₁ : ℤ) * g ⟨2 * i.val + 1, by omega⟩ = h₁ := by
          exact_mod_cast hr1.2.2
        have e2 : (a₂ : ℤ) * g ⟨2 * i.val, by omega⟩ + (b₂ : ℤ) * g ⟨2 * i.val + 1, by omega⟩ = h₂ := by
          exact_mod_cast hr2.2.2
        have _hc0 : ((a₂ - a₁ : ℕ) : ℤ) = (a₂ : ℤ) - a₁ := by omega
        have _hc1 : ((b₂ - b₁ - 1 : ℕ) : ℤ) = (b₂ : ℤ) - b₁ - 1 := by omega
        push_cast; rw [_hc0, _hc1]; linarith
    omega
  -- Helper for Part (2)+(3): given `h ∈ B123 g` and its unwrapped reps + complement reps,
  -- obtain `s` and two pairs shifting linearly (or `H*(h) = h`).
  have hHstar_two_pairs : ∀ h ∈ B123 g,
      ∀ (a b c d ξ ζ μ ν γ η α β w25 w05 w03 : ℕ),
        IsUnwrappedRep6 g 0 h a b → 1 ≤ a → 1 ≤ b →
        IsUnwrappedRep6 g 1 h c d → 1 ≤ c → 1 ≤ d →
        IsUnwrappedRep6 g 2 h ξ ζ → 1 ≤ ξ → 1 ≤ ζ →
        (w25 : ℤ) = W25 g F h → IsUnwrappedRep6 g 0 w25 μ ν →
        (w05 : ℤ) = W05 g F h → IsUnwrappedRep6 g 1 w05 γ η →
        (w03 : ℤ) = W03 g F h → IsUnwrappedRep6 g 2 w03 α β →
        ∃ s : ℤ, Hstar g F h - (h : ℤ) = s * (δ : ℤ) ∧
          (s = 0 ∨
           (((μ + 1 : ℤ) = (a : ℤ) - s ∧ (ν : ℤ) = (b : ℤ) + s) ∧
            ((γ + 1 : ℤ) = (c : ℤ) - s ∧ (η : ℤ) = (d : ℤ) + s)) ∨
           (((μ + 1 : ℤ) = (a : ℤ) - s ∧ (ν : ℤ) = (b : ℤ) + s) ∧
            ((α + 1 : ℤ) = (ξ : ℤ) - s ∧ (β : ℤ) = (ζ : ℤ) + s)) ∨
           (((γ + 1 : ℤ) = (c : ℤ) - s ∧ (η : ℤ) = (d : ℤ) + s) ∧
            ((α + 1 : ℤ) = (ξ : ℤ) - s ∧ (β : ℤ) = (ζ : ℤ) + s))) := by
    intro h hh a b c d ξ ζ μ ν γ η α β w25 w05 w03
      hr0 ha1 hb1 hr1 hc1 hd1 hr2 hξ1 hζ1 hw25 hrW25 hw05 hrW05 hw03 hrW03
    set h' : ℕ := w25 + g 0
    have hh'_eq : (h' : ℤ) = Hstar g F h := by
      have : (h' : ℤ) = (w25 : ℤ) + (g 0 : ℤ) := Nat.cast_add _ _
      rw [this, hw25]; unfold W25 Hstar; ring
    by_cases hEq : h = h'
    · refine ⟨0, ?_, Or.inl rfl⟩
      rw [← hh'_eq, hEq]; simp
    · have hh'_0 : (μ + 1) * g 0 + ν * g 1 = h' := by
        have hw : μ * g 0 + ν * g 1 = w25 := hrW25.2.2
        dsimp [h']; linarith
      have hh'_1 : (γ + 1) * g 2 + η * g 3 = h' := by
        have hw : (γ : ℤ) * g 2 + (η : ℤ) * g 3 = (w05 : ℤ) := by exact_mod_cast hrW05.2.2
        rw [hw05] at hw
        have hZ : (((γ + 1) * g 2 + η * g 3 : ℕ) : ℤ) = (h' : ℤ) := by
          rw [hh'_eq]; unfold Hstar W05 at *; push_cast; linarith
        exact_mod_cast hZ
      have hh'_2 : (α + 1) * g 4 + β * g 5 = h' := by
        have hw : (α : ℤ) * g 4 + (β : ℤ) * g 5 = (w03 : ℤ) := by exact_mod_cast hrW03.2.2
        rw [hw03] at hw
        have hZ : (((α + 1) * g 4 + β * g 5 : ℕ) : ℤ) = (h' : ℤ) := by
          rw [hh'_eq]; unfold Hstar W03 at *; push_cast; linarith
        exact_mod_cast hZ
      have hor0 := pair_incomparable_B123_Hstar hS hh hh'_eq hEq 0 hr0 hh'_0
      have hor1 := pair_incomparable_B123_Hstar hS hh hh'_eq hEq 1 hr1 hh'_1
      have hor2 := pair_incomparable_B123_Hstar hS hh hh'_eq hEq 2 hr2 hh'_2
      obtain ⟨_, _, hnc⟩ := B123_spec hS hh
      have hno_up := Hstar_no_nonPureUP hS hh
      have run_pair (i j : Fin 3) (hij : i ≠ j) {p q r t p' q' r' t' : ℕ}
          (hpq : IsUnwrappedRep6 g i h p q) (hrt : IsUnwrappedRep6 g j h r t)
          (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hr1' : 1 ≤ r) (ht1 : 1 ≤ t)
          (hq'_lt : q' < cHi6 g i) (hpq' : p' * g ⟨2 * i.val, by omega⟩ + q' * g ⟨2 * i.val + 1, by omega⟩ = h')
          (ht'_lt : t' < cHi6 g j) (hrt' : r' * g ⟨2 * j.val, by omega⟩ + t' * g ⟨2 * j.val + 1, by omega⟩ = h')
          (hp'1 : 1 ≤ p') (hr'1 : 1 ≤ r')
          (hsame : (p' < p ∧ q < q' ∧ r' < r ∧ t < t') ∨ (p < p' ∧ q' < q ∧ r < r' ∧ t' < t)) :
          ∃ s : ℤ, Hstar g F h - (h : ℤ) = s * (δ : ℤ) ∧
            ((p' : ℤ) = (p : ℤ) - s ∧ (q' : ℤ) = (q : ℤ) + s) ∧
            ((r' : ℤ) = (r : ℤ) - s ∧ (t' : ℤ) = (t : ℤ) + s) := by
        obtain ⟨s, hs, ha', hb', hc', hd'⟩ := same_orient_lock_pairs hS hij hpq hrt hq'_lt hpq' ht'_lt hrt'
          hp1 hq1 hr1' ht1 hp'1 hr'1 (hnc i j hij)
          (by rw [hh'_eq]; exact (hno_up i j hij).1)
          (by rw [hh'_eq]; exact (hno_up i j hij).2)
          (by rw [hh'_eq]; intro hm; exact (hno_up j i hij.symm).2 (by convert hm using 1; ring)) hsame
        exact ⟨s, by rw [← hh'_eq]; exact hs, ⟨ha', hb'⟩, ⟨hc', hd'⟩⟩
      -- Pigeonhole on the 3 orientation signs `(hor0, hor1, hor2)`
      rcases hor0 with h0L | h0R <;> rcases hor1 with h1L | h1R
      · obtain ⟨s, hs, h0s, h1s⟩ := run_pair 0 1 (by decide) hr0 hr1 ha1 hb1 hc1 hd1
          hrW25.2.1 hh'_0 hrW05.2.1 hh'_1 (by omega) (by omega)
          (Or.inl ⟨h0L.1, h0L.2, h1L.1, h1L.2⟩)
        exact ⟨s, hs, Or.inr (Or.inl ⟨by push_cast at h0s ⊢; exact h0s, by push_cast at h1s ⊢; exact h1s⟩)⟩
      · rcases hor2 with h2L | h2R
        · obtain ⟨s, hs, h0s, h2s⟩ := run_pair 0 2 (by decide) hr0 hr2 ha1 hb1 hξ1 hζ1
            hrW25.2.1 hh'_0 hrW03.2.1 hh'_2 (by omega) (by omega)
            (Or.inl ⟨h0L.1, h0L.2, h2L.1, h2L.2⟩)
          exact ⟨s, hs, Or.inr (Or.inr (Or.inl ⟨by push_cast at h0s ⊢; exact h0s, by push_cast at h2s ⊢; exact h2s⟩))⟩
        · obtain ⟨s, hs, h1s, h2s⟩ := run_pair 1 2 (by decide) hr1 hr2 hc1 hd1 hξ1 hζ1
            hrW05.2.1 hh'_1 hrW03.2.1 hh'_2 (by omega) (by omega)
            (Or.inr ⟨h1R.1, h1R.2, h2R.1, h2R.2⟩)
          exact ⟨s, hs, Or.inr (Or.inr (Or.inr ⟨by push_cast at h1s ⊢; exact h1s, by push_cast at h2s ⊢; exact h2s⟩))⟩
      · rcases hor2 with h2L | h2R
        · obtain ⟨s, hs, h1s, h2s⟩ := run_pair 1 2 (by decide) hr1 hr2 hc1 hd1 hξ1 hζ1
            hrW05.2.1 hh'_1 hrW03.2.1 hh'_2 (by omega) (by omega)
            (Or.inl ⟨h1L.1, h1L.2, h2L.1, h2L.2⟩)
          exact ⟨s, hs, Or.inr (Or.inr (Or.inr ⟨by push_cast at h1s ⊢; exact h1s, by push_cast at h2s ⊢; exact h2s⟩))⟩
        · obtain ⟨s, hs, h0s, h2s⟩ := run_pair 0 2 (by decide) hr0 hr2 ha1 hb1 hξ1 hζ1
            hrW25.2.1 hh'_0 hrW03.2.1 hh'_2 (by omega) (by omega)
            (Or.inr ⟨h0R.1, h0R.2, h2R.1, h2R.2⟩)
          exact ⟨s, hs, Or.inr (Or.inr (Or.inl ⟨by push_cast at h0s ⊢; exact h0s, by push_cast at h2s ⊢; exact h2s⟩))⟩
      · obtain ⟨s, hs, h0s, h1s⟩ := run_pair 0 1 (by decide) hr0 hr1 ha1 hb1 hc1 hd1
          hrW25.2.1 hh'_0 hrW05.2.1 hh'_1 (by omega) (by omega)
          (Or.inr ⟨h0R.1, h0R.2, h1R.1, h1R.2⟩)
        exact ⟨s, hs, Or.inr (Or.inl ⟨by push_cast at h0s ⊢; exact h0s, by push_cast at h1s ⊢; exact h1s⟩)⟩
  -- Assemble the three parts of Lemma 5.1!
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): `∀ h₁ ∈ B123 g, ∀ h₂ ∈ B123 g, h₁ % δ = h₂ % δ`
    intro h₁ hh1 h₂ hh2
    by_cases hEq : h₁ = h₂
    · rw [hEq]
    · obtain ⟨a₁, b₁, ha1, hb1, hr0_1⟩ := B123_unwrapped_reps hS hNowrap hh1 0
      obtain ⟨c₁, d₁, hc1, hd1, hr1_1⟩ := B123_unwrapped_reps hS hNowrap hh1 1
      obtain ⟨ξ₁, ζ₁, hξ1, hζ1, hr2_1⟩ := B123_unwrapped_reps hS hNowrap hh1 2
      obtain ⟨a₂, b₂, ha2, hb2, hr0_2⟩ := B123_unwrapped_reps hS hNowrap hh2 0
      obtain ⟨c₂, d₂, hc2, hd2, hr1_2⟩ := B123_unwrapped_reps hS hNowrap hh2 1
      obtain ⟨ξ₂, ζ₂, hξ2, hζ2, hr2_2⟩ := B123_unwrapped_reps hS hNowrap hh2 2
      have hor0 := hB123_incomp hh1 hh2 hEq 0 hr0_1 hr0_2
      have hor1 := hB123_incomp hh1 hh2 hEq 1 hr1_1 hr1_2
      have hor2 := hB123_incomp hh1 hh2 hEq 2 hr2_1 hr2_2
      obtain ⟨_, _, hnc1⟩ := B123_spec hS hh1
      obtain ⟨_, _, hnc2⟩ := B123_spec hS hh2
      have hmod_of_diff (s : ℤ) (hs : (h₂ : ℤ) - (h₁ : ℤ) = s * (δ : ℤ)) : h₁ % δ = h₂ % δ := by
        have h1 : ((h₂ : ℤ) % (δ : ℤ)) = ((h₁ : ℤ) % (δ : ℤ)) := by
          have : (h₂ : ℤ) = (h₁ : ℤ) + s * (δ : ℤ) := by linarith
          rw [this, Int.add_mul_emod_self_right]
        have h2 : ((h₂ % δ : ℕ) : ℤ) = ((h₁ % δ : ℕ) : ℤ) := by
          simpa [Int.natCast_emod] using h1
        exact_mod_cast h2.symm
      have lock_ij (i j : Fin 3) (hij : i ≠ j) {p q r t p' q' r' t' : ℕ}
          (hpq : IsUnwrappedRep6 g i h₁ p q) (hrt : IsUnwrappedRep6 g j h₁ r t)
          (hpq' : IsUnwrappedRep6 g i h₂ p' q') (hrt' : IsUnwrappedRep6 g j h₂ r' t')
          (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hr1' : 1 ≤ r) (ht1 : 1 ≤ t) (hp'1 : 1 ≤ p') (hr'1 : 1 ≤ r')
          (hsame : (p' < p ∧ q < q' ∧ r' < r ∧ t < t') ∨ (p < p' ∧ q' < q ∧ r < r' ∧ t' < t)) :
          h₁ % δ = h₂ % δ := by
        obtain ⟨s, hs, _⟩ := same_orient_lock_pairs hS hij hpq hrt hpq'.2.1 hpq'.2.2 hrt'.2.1 hrt'.2.2
          hp1 hq1 hr1' ht1 hp'1 hr'1 (hnc1 i j hij)
          (hnc2 i j hij ⟨2 * i.val, by omega⟩ (by simp [matchedPair, matchedPairK]) ⟨2 * j.val, by omega⟩ (by simp [matchedPair, matchedPairK]))
          (hnc2 i j hij ⟨2 * i.val, by omega⟩ (by simp [matchedPair, matchedPairK]) ⟨2 * j.val + 1, by omega⟩ (by simp [matchedPair, matchedPairK]))
          (hnc2 i j hij ⟨2 * i.val + 1, by omega⟩ (by simp [matchedPair, matchedPairK]) ⟨2 * j.val, by omega⟩ (by simp [matchedPair, matchedPairK]))
          hsame
        exact hmod_of_diff s hs
      rcases hor0 with h0L | h0R <;> rcases hor1 with h1L | h1R
      · exact lock_ij 0 1 (by decide) hr0_1 hr1_1 hr0_2 hr1_2 ha1 hb1 hc1 hd1 ha2 hc2
          (Or.inl ⟨h0L.1, h0L.2, h1L.1, h1L.2⟩)
      · rcases hor2 with h2L | h2R
        · exact lock_ij 0 2 (by decide) hr0_1 hr2_1 hr0_2 hr2_2 ha1 hb1 hξ1 hζ1 ha2 hξ2
            (Or.inl ⟨h0L.1, h0L.2, h2L.1, h2L.2⟩)
        · exact lock_ij 1 2 (by decide) hr1_1 hr2_1 hr1_2 hr2_2 hc1 hd1 hξ1 hζ1 hc2 hξ2
            (Or.inr ⟨h1R.1, h1R.2, h2R.1, h2R.2⟩)
      · rcases hor2 with h2L | h2R
        · exact lock_ij 1 2 (by decide) hr1_1 hr2_1 hr1_2 hr2_2 hc1 hd1 hξ1 hζ1 hc2 hξ2
            (Or.inl ⟨h1L.1, h1L.2, h2L.1, h2L.2⟩)
        · exact lock_ij 0 2 (by decide) hr0_1 hr2_1 hr0_2 hr2_2 ha1 hb1 hξ1 hζ1 ha2 hξ2
            (Or.inr ⟨h0R.1, h0R.2, h2R.1, h2R.2⟩)
      · exact lock_ij 0 1 (by decide) hr0_1 hr1_1 hr0_2 hr1_2 ha1 hb1 hc1 hd1 ha2 hc2
          (Or.inr ⟨h0R.1, h0R.2, h1R.1, h1R.2⟩)
  · -- Part (2): non-pure-UP cross-edges vanish and `∃ s, H*(h) - h = s δ`
    intro h hh
    refine ⟨Hstar_no_nonPureUP hS hh, ?_⟩
    obtain ⟨a, b, ha1, hb1, hr0⟩ := B123_unwrapped_reps hS hNowrap hh 0
    obtain ⟨c, d, hc1, hd1, hr1⟩ := B123_unwrapped_reps hS hNowrap hh 1
    obtain ⟨ξ, ζ, hξ1, hζ1, hr2⟩ := B123_unwrapped_reps hS hNowrap hh 2
    obtain ⟨⟨w03, hw03, α, β, hrW03⟩, ⟨w05, hw05, γ, η, hrW05⟩, ⟨w25, hw25, μ, ν, hrW25⟩⟩ := hCor23 h hh
    obtain ⟨s, hs, _⟩ := hHstar_two_pairs h hh a b c d ξ ζ μ ν γ η α β w25 w05 w03
      hr0 ha1 hb1 hr1 hc1 hd1 hr2 hξ1 hζ1 hw25 hrW25 hw05 hrW05 hw03 hrW03
    exact ⟨s, hs⟩
  · -- Part (3): when `s ≥ 1 ∨ s ≤ -2`, all three pairs shift linearly
    intro h hh s hHs hs_range a b c d ξ ζ μ ν γ η α β w25 w05 w03
      hr0 hr1 hr2 hw25 hrW25 hw05 hrW05 hw03 hrW03
    obtain ⟨a', b', ha'1, hb'1, hr0'⟩ := B123_unwrapped_reps hS hNowrap hh 0
    obtain ⟨c', d', hc'1, hd'1, hr1'⟩ := B123_unwrapped_reps hS hNowrap hh 1
    obtain ⟨ξ', ζ', hξ'1, hζ'1, hr2'⟩ := B123_unwrapped_reps hS hNowrap hh 2
    obtain ⟨rfl, rfl⟩ := unwrapped_unique hS 0 hr0 hr0'
    obtain ⟨rfl, rfl⟩ := unwrapped_unique hS 1 hr1 hr1'
    obtain ⟨rfl, rfl⟩ := unwrapped_unique hS 2 hr2 hr2'
    obtain ⟨s', hs', hcases⟩ := hHstar_two_pairs h hh a b c d ξ ζ μ ν γ η α β w25 w05 w03
      hr0 ha'1 hb'1 hr1 hc'1 hd'1 hr2 hξ'1 hζ'1 hw25 hrW25 hw05 hrW05 hw03 hrW03
    have hs_eq : s' = s := by
      have hδ0 : (δ : ℤ) ≠ 0 := by have := hS.hδ; omega
      exact mul_right_cancel₀ hδ0 (hs'.symm.trans hHs)
    subst hs_eq
    rcases hcases with hs0' | ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
    · omega
    · have h2 := third_pair_linear_shift hS hNowrap hh hHs hs_range hr0 ha'1 hb'1 hr1 hc'1 hd'1
        hr2 hξ'1 hζ'1 hw25 hrW25 hw05 hrW05 hw03 hrW03 h0 h1
      exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
    · -- Permute pairs `(1 ↔ 2)` so pairs `0` and `2` become `0` and `1`!
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
      let g' := g ∘ symPerm σ false
      have hS' := sixConstantStep_perm hS σ
      have hh' := mem_B123_perm hS σ hh
      have hp0 : symPerm σ false 0 = 0 := by decide
      have hp1 : symPerm σ false 1 = 1 := by decide
      have hp2 : symPerm σ false 2 = 4 := by decide
      have hp3 : symPerm σ false 3 = 5 := by decide
      have hp4 : symPerm σ false 4 = 2 := by decide
      have hp5 : symPerm σ false 5 = 3 := by decide
      have hHstar' : Hstar g' F h = Hstar g F h := by
        unfold Hstar; simp [g', hp0, hp2, hp5]; linarith
      have hW25' : W25 g' F h = W25 g F h := by
        unfold W25; simp [g', hp2, hp5]; linarith
      have hW05' : W05 g' F h = W03 g F h := by
        unfold W05 W03; simp [g', hp0, hp5]
      have hW03' : W03 g' F h = W05 g F h := by
        unfold W03 W05; simp [g', hp0, hp3]
      have hr0_g' : IsUnwrappedRep6 g' 0 h a b := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [cLo6, cLo, pairGcd, g', hp0, hp1] using hr0.1
        · simpa [cHi6, cHi, pairGcd, g', hp0, hp1] using hr0.2.1
        · simpa [g', hp0, hp1] using hr0.2.2
      have hr1_g' : IsUnwrappedRep6 g' 1 h ξ ζ := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [cLo6, cLo, pairGcd, g', hp2, hp3] using hr2.1
        · simpa [cHi6, cHi, pairGcd, g', hp2, hp3] using hr2.2.1
        · simpa [g', hp2, hp3] using hr2.2.2
      have hr2_g' : IsUnwrappedRep6 g' 2 h c d := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [cLo6, cLo, pairGcd, g', hp4, hp5] using hr1.1
        · simpa [cHi6, cHi, pairGcd, g', hp4, hp5] using hr1.2.1
        · simpa [g', hp4, hp5] using hr1.2.2
      have hrW25_g' : IsUnwrappedRep6 g' 0 w25 μ ν := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [cLo6, cLo, pairGcd, g', hp0, hp1] using hrW25.1
        · simpa [cHi6, cHi, pairGcd, g', hp0, hp1] using hrW25.2.1
        · simpa [g', hp0, hp1] using hrW25.2.2
      have hrW05_g' : IsUnwrappedRep6 g' 1 w03 α β := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [cLo6, cLo, pairGcd, g', hp2, hp3] using hrW03.1
        · simpa [cHi6, cHi, pairGcd, g', hp2, hp3] using hrW03.2.1
        · simpa [g', hp2, hp3] using hrW03.2.2
      have hrW03_g' : IsUnwrappedRep6 g' 2 w05 γ η := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [cLo6, cLo, pairGcd, g', hp4, hp5] using hrW05.1
        · simpa [cHi6, cHi, pairGcd, g', hp4, hp5] using hrW05.2.1
        · simpa [g', hp4, hp5] using hrW05.2.2
      have h1 := third_pair_linear_shift hS' hNowrap hh' (by rw [hHstar']; exact hHs) hs_range
        hr0_g' ha'1 hb'1 hr1_g' hξ'1 hζ'1 hr2_g' hc'1 hd'1
        (by rw [hW25']; exact hw25) hrW25_g'
        (by rw [hW05']; exact hw03) hrW05_g'
        (by rw [hW03']; exact hw05) hrW03_g' h0 h2
      exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
    · -- Permute pairs `(0 ↔ 2)` so pairs `1` and `2` become `1` and `0`!
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
      let g' := g ∘ symPerm σ false
      have hS' := sixConstantStep_perm hS σ
      have hh' := mem_B123_perm hS σ hh
      have hp0 : symPerm σ false 0 = 4 := by decide
      have hp1 : symPerm σ false 1 = 5 := by decide
      have hp2 : symPerm σ false 2 = 2 := by decide
      have hp3 : symPerm σ false 3 = 3 := by decide
      have hp4 : symPerm σ false 4 = 0 := by decide
      have hp5 : symPerm σ false 5 = 1 := by decide
      have hHstar' : Hstar g' F h = Hstar g F h := by
        unfold Hstar; simp [g', hp0, hp2, hp5]; linarith
      have hW25' : W25 g' F h = W03 g F h := by
        unfold W25 W03; simp [g', hp2, hp5]; linarith
      have hW05' : W05 g' F h = W05 g F h := by
        unfold W05; simp [g', hp0, hp5]; linarith
      have hW03' : W03 g' F h = W25 g F h := by
        unfold W03 W25; simp [g', hp0, hp3]; linarith
      have hr0_g' : IsUnwrappedRep6 g' 0 h ξ ζ := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [cLo6, cLo, pairGcd, g', hp0, hp1] using hr2.1
        · simpa [cHi6, cHi, pairGcd, g', hp0, hp1] using hr2.2.1
        · simpa [g', hp0, hp1] using hr2.2.2
      have hr1_g' : IsUnwrappedRep6 g' 1 h c d := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [cLo6, cLo, pairGcd, g', hp2, hp3] using hr1.1
        · simpa [cHi6, cHi, pairGcd, g', hp2, hp3] using hr1.2.1
        · simpa [g', hp2, hp3] using hr1.2.2
      have hr2_g' : IsUnwrappedRep6 g' 2 h a b := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [cLo6, cLo, pairGcd, g', hp4, hp5] using hr0.1
        · simpa [cHi6, cHi, pairGcd, g', hp4, hp5] using hr0.2.1
        · simpa [g', hp4, hp5] using hr0.2.2
      have hrW25_g' : IsUnwrappedRep6 g' 0 w03 α β := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [cLo6, cLo, pairGcd, g', hp0, hp1] using hrW03.1
        · simpa [cHi6, cHi, pairGcd, g', hp0, hp1] using hrW03.2.1
        · simpa [g', hp0, hp1] using hrW03.2.2
      have hrW05_g' : IsUnwrappedRep6 g' 1 w05 γ η := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [cLo6, cLo, pairGcd, g', hp2, hp3] using hrW05.1
        · simpa [cHi6, cHi, pairGcd, g', hp2, hp3] using hrW05.2.1
        · simpa [g', hp2, hp3] using hrW05.2.2
      have hrW03_g' : IsUnwrappedRep6 g' 2 w25 μ ν := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [cLo6, cLo, pairGcd, g', hp4, hp5] using hrW25.1
        · simpa [cHi6, cHi, pairGcd, g', hp4, hp5] using hrW25.2.1
        · simpa [g', hp4, hp5] using hrW25.2.2
      have h0 := third_pair_linear_shift hS' hNowrap hh' (by rw [hHstar']; exact hHs) hs_range
        hr0_g' hξ'1 hζ'1 hr1_g' hc'1 hd'1 hr2_g' ha'1 hb'1
        (by rw [hW25']; exact hw03) hrW25_g'
        (by rw [hW05']; exact hw05) hrW05_g'
        (by rw [hW03']; exact hw25) hrW03_g' h2 h1
      exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩

/-! ### Theorem 5.2: Exact Sharp Three-Pair Bound (`M₃(H) ≤ 3`, single contiguous walk, center lock) -/

/-- Stepping inside `[h, H*(h)]` stays in `B123 g` (both upward `s ≥ 1` and downward `s ≤ -2`). -/
private theorem step_mem_B123_up {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (hNowrap : Nowrap6Hyp)
    (hCor23 : Cor23B123Hyp H g F)
    {h : ℕ} (hh : h ∈ B123 g) {s : ℕ} (hs1 : 1 ≤ s)
    (hHs : Hstar g F h - (h : ℤ) = (s : ℤ) * (δ : ℤ))
    {t : ℕ} (ht1 : 1 ≤ t) (hts : t ≤ s) :
    h + t * δ ∈ B123 g := by
  have h51 := lemma_5_1_o12_line hS hNowrap hCor23
  obtain ⟨a, b, ha1, hb1, hr0⟩ := B123_unwrapped_reps hS hNowrap hh 0
  obtain ⟨c, d, hc1, hd1, hr1⟩ := B123_unwrapped_reps hS hNowrap hh 1
  obtain ⟨ξ, ζ, hξ1, hζ1, hr2⟩ := B123_unwrapped_reps hS hNowrap hh 2
  obtain ⟨⟨w03, hw03, α, β, hrW03⟩, ⟨w05, hw05, γ, η, hrW05⟩, ⟨w25, hw25, μ, ν, hrW25⟩⟩ := hCor23 h hh
  have hlin := h51.2.2 h hh (s : ℤ) hHs (Or.inl (by omega))
    a b c d ξ ζ μ ν γ η α β w25 w05 w03 hr0 hr1 hr2 hw25 hrW25 hw05 hrW05 hw03 hrW03
  have hs0 : (g 1 : ℤ) = (g 0 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step0 hS
  have hs1' : (g 3 : ℤ) = (g 2 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step1 hS
  have hs2 : (g 5 : ℤ) = (g 4 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step2 hS
  have hh0 : (a : ℤ) * g 0 + (b : ℤ) * g 1 = h := by exact_mod_cast hr0.2.2
  have hh1 : (c : ℤ) * g 2 + (d : ℤ) * g 3 = h := by exact_mod_cast hr1.2.2
  have hh2 : (ξ : ℤ) * g 4 + (ζ : ℤ) * g 5 = h := by exact_mod_cast hr2.2.2
  have hw25_eq : (μ : ℤ) * g 0 + (ν : ℤ) * g 1 = F - h + g 2 + g 5 := by
    have h1 : (μ : ℤ) * g 0 + (ν : ℤ) * g 1 = w25 := by exact_mod_cast hrW25.2.2
    rw [h1, hw25]; rfl
  have hw05_eq : (γ : ℤ) * g 2 + (η : ℤ) * g 3 = F - h + g 0 + g 5 := by
    have h1 : (γ : ℤ) * g 2 + (η : ℤ) * g 3 = w05 := by exact_mod_cast hrW05.2.2
    rw [h1, hw05]; rfl
  have hw03_eq : (α : ℤ) * g 4 + (β : ℤ) * g 5 = F - h + g 0 + g 3 := by
    have h1 : (α : ℤ) * g 4 + (β : ℤ) * g 5 = w03 := by exact_mod_cast hrW03.2.2
    rw [h1, hw03]; rfl
  have ha_gt : t < a := by omega
  have hc_gt : t < c := by omega
  have hξ_gt : t < ξ := by omega
  have hν_ge : t + 1 ≤ ν := by omega
  have hη_ge : t + 1 ≤ η := by omega
  have hβ_ge : t + 1 ≤ β := by omega
  have hintra : ∀ i : Fin 3,
      IntMem H (((h + t * δ : ℕ) : ℤ) - (g ⟨2 * i.val, by omega⟩ : ℤ) -
        (g ⟨2 * i.val + 1, by omega⟩ : ℤ)) := by
    intro i; fin_cases i
    · refine ⟨(a - t - 1) * g 0 + (b + t - 1) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
      have _hc0 : ((a - t - 1 : ℕ) : ℤ) = (a : ℤ) - t - 1 := by omega
      have _hc1 : ((b + t - 1 : ℕ) : ℤ) = (b : ℤ) + t - 1 := by omega
      change (((a - t - 1) * g 0 + (b + t - 1) * g 1 : ℕ) : ℤ) = ((h + t * δ : ℕ) : ℤ) - g 0 - g 1
      push_cast; rw [_hc0, _hc1, ← hh0, hs0]; ring
    · refine ⟨(c - t - 1) * g 2 + (d + t - 1) * g 3, pair_lin_mem hS 2 3 _ _, ?_⟩
      have _hc0 : ((c - t - 1 : ℕ) : ℤ) = (c : ℤ) - t - 1 := by omega
      have _hc1 : ((d + t - 1 : ℕ) : ℤ) = (d : ℤ) + t - 1 := by omega
      change (((c - t - 1) * g 2 + (d + t - 1) * g 3 : ℕ) : ℤ) = ((h + t * δ : ℕ) : ℤ) - g 2 - g 3
      push_cast; rw [_hc0, _hc1, ← hh1, hs1']; ring
    · refine ⟨(ξ - t - 1) * g 4 + (ζ + t - 1) * g 5, pair_lin_mem hS 4 5 _ _, ?_⟩
      have _hc0 : ((ξ - t - 1 : ℕ) : ℤ) = (ξ : ℤ) - t - 1 := by omega
      have _hc1 : ((ζ + t - 1 : ℕ) : ℤ) = (ζ : ℤ) + t - 1 := by omega
      change (((ξ - t - 1) * g 4 + (ζ + t - 1) * g 5 : ℕ) : ℤ) = ((h + t * δ : ℕ) : ℤ) - g 4 - g 5
      push_cast; rw [_hc0, _hc1, ← hh2, hs2]; ring
  have hvert : ∀ u : Fin 6, IntMem H (((h + t * δ : ℕ) : ℤ) - (g u : ℤ)) := by
    intro u
    fin_cases u
    · change IntMem H (((h + t * δ : ℕ) : ℤ) - g 0)
      have h01 : IntMem H (((h + t * δ : ℕ) : ℤ) - g 0 - g 1) := hintra 0
      convert intMem_add h01 (intMem_of_nat (g_mem hS 1)) using 1; ring
    · change IntMem H (((h + t * δ : ℕ) : ℤ) - g 1)
      have h01 : IntMem H (((h + t * δ : ℕ) : ℤ) - g 0 - g 1) := hintra 0
      convert intMem_add h01 (intMem_of_nat (g_mem hS 0)) using 1; ring
    · change IntMem H (((h + t * δ : ℕ) : ℤ) - g 2)
      have h23 : IntMem H (((h + t * δ : ℕ) : ℤ) - g 2 - g 3) := hintra 1
      convert intMem_add h23 (intMem_of_nat (g_mem hS 3)) using 1; ring
    · change IntMem H (((h + t * δ : ℕ) : ℤ) - g 3)
      have h23 : IntMem H (((h + t * δ : ℕ) : ℤ) - g 2 - g 3) := hintra 1
      convert intMem_add h23 (intMem_of_nat (g_mem hS 2)) using 1; ring
    · change IntMem H (((h + t * δ : ℕ) : ℤ) - g 4)
      have h45 : IntMem H (((h + t * δ : ℕ) : ℤ) - g 4 - g 5) := hintra 2
      convert intMem_add h45 (intMem_of_nat (g_mem hS 5)) using 1; ring
    · change IntMem H (((h + t * δ : ℕ) : ℤ) - g 5)
      have h45 : IntMem H (((h + t * δ : ℕ) : ℤ) - g 4 - g 5) := hintra 2
      convert intMem_add h45 (intMem_of_nat (g_mem hS 4)) using 1; ring
  apply mem_B123_of_edges hS hvert hintra
  intro i j hij u hu v hv
  suffices hcomp : IntMem H (F - (((h + t * δ : ℕ) : ℤ) - (g u : ℤ) - (g v : ℤ))) from
    fun hm => (hS.symmetric _).mp hm hcomp
  have hshift_03 (k : ℕ) (hk : k ≤ β) : IntMem H (F - h + g 0 + g 3 - (k : ℤ) * δ) := by
    refine ⟨(α + k) * g 4 + (β - k) * g 5, pair_lin_mem hS 4 5 _ _, ?_⟩
    have _hc0 : ((β - k : ℕ) : ℤ) = (β : ℤ) - k := by omega
    push_cast; rw [_hc0, ← hw03_eq, hs2]; ring
  have hshift_05 (k : ℕ) (hk : k ≤ η) : IntMem H (F - h + g 0 + g 5 - (k : ℤ) * δ) := by
    refine ⟨(γ + k) * g 2 + (η - k) * g 3, pair_lin_mem hS 2 3 _ _, ?_⟩
    have _hc0 : ((η - k : ℕ) : ℤ) = (η : ℤ) - k := by omega
    push_cast; rw [_hc0, ← hw05_eq, hs1']; ring
  have hshift_25 (k : ℕ) (hk : k ≤ ν) : IntMem H (F - h + g 2 + g 5 - (k : ℤ) * δ) := by
    refine ⟨(μ + k) * g 0 + (ν - k) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
    have _hc0 : ((ν - k : ℕ) : ℤ) = (ν : ℤ) - k := by omega
    push_cast; rw [_hc0, ← hw25_eq, hs0]; ring
  have htm1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu hv <;>
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  all_goals
    first
    | (convert hshift_03 (t + 1) (by omega) using 1; push_cast; linarith only [hs0, hs1', hs2])
    | (convert hshift_03 t (by omega) using 1; push_cast; linarith only [hs0, hs1', hs2])
    | (convert hshift_03 (t - 1) (by omega) using 1; push_cast; rw [htm1]; linarith only [hs0, hs1', hs2])
    | (convert hshift_05 (t + 1) (by omega) using 1; push_cast; linarith only [hs0, hs1', hs2])
    | (convert hshift_05 t (by omega) using 1; push_cast; linarith only [hs0, hs1', hs2])
    | (convert hshift_05 (t - 1) (by omega) using 1; push_cast; rw [htm1]; linarith only [hs0, hs1', hs2])
    | (convert hshift_25 (t + 1) (by omega) using 1; push_cast; linarith only [hs0, hs1', hs2])
    | (convert hshift_25 t (by omega) using 1; push_cast; linarith only [hs0, hs1', hs2])
    | (convert hshift_25 (t - 1) (by omega) using 1; push_cast; rw [htm1]; linarith only [hs0, hs1', hs2])

set_option maxHeartbeats 400000 in
/-- Downward stepping: if `H*(h) = h - s' δ` (`s' ≥ 2`) and `1 ≤ t ≤ s' - 1`, then
`t * δ ≤ h` and `h - t * δ ∈ B123 g`. -/
private theorem step_mem_B123_dn {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (hNowrap : Nowrap6Hyp)
    (hCor23 : Cor23B123Hyp H g F)
    {h : ℕ} (hh : h ∈ B123 g) {sp : ℕ} (hsp2 : 2 ≤ sp)
    (hHs : Hstar g F h - (h : ℤ) = -(sp : ℤ) * (δ : ℤ))
    {t : ℕ} (ht1 : 1 ≤ t) (htle : t ≤ sp - 1) :
    t * δ ≤ h ∧ h - t * δ ∈ B123 g := by
  have h51 := lemma_5_1_o12_line hS hNowrap hCor23
  obtain ⟨a, b, ha1, hb1, hr0⟩ := B123_unwrapped_reps hS hNowrap hh 0
  obtain ⟨c, d, hc1, hd1, hr1⟩ := B123_unwrapped_reps hS hNowrap hh 1
  obtain ⟨ξ, ζ, hξ1, hζ1, hr2⟩ := B123_unwrapped_reps hS hNowrap hh 2
  obtain ⟨⟨w03, hw03, α, β, hrW03⟩, ⟨w05, hw05, γ, η, hrW05⟩, ⟨w25, hw25, μ, ν, hrW25⟩⟩ := hCor23 h hh
  have hlin := h51.2.2 h hh (-(sp : ℤ)) hHs (Or.inr (by omega))
    a b c d ξ ζ μ ν γ η α β w25 w05 w03 hr0 hr1 hr2 hw25 hrW25 hw05 hrW05 hw03 hrW03
  have hs0 : (g 1 : ℤ) = (g 0 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step0 hS
  have hs1' : (g 3 : ℤ) = (g 2 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step1 hS
  have hs2 : (g 5 : ℤ) = (g 4 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step2 hS
  have hh0 : (a : ℤ) * g 0 + (b : ℤ) * g 1 = h := by exact_mod_cast hr0.2.2
  have hh1 : (c : ℤ) * g 2 + (d : ℤ) * g 3 = h := by exact_mod_cast hr1.2.2
  have hh2 : (ξ : ℤ) * g 4 + (ζ : ℤ) * g 5 = h := by exact_mod_cast hr2.2.2
  have hw25_eq : (μ : ℤ) * g 0 + (ν : ℤ) * g 1 = F - h + g 2 + g 5 := by
    have h1 : (μ : ℤ) * g 0 + (ν : ℤ) * g 1 = w25 := by exact_mod_cast hrW25.2.2
    rw [h1, hw25]; rfl
  have hw05_eq : (γ : ℤ) * g 2 + (η : ℤ) * g 3 = F - h + g 0 + g 5 := by
    have h1 : (γ : ℤ) * g 2 + (η : ℤ) * g 3 = w05 := by exact_mod_cast hrW05.2.2
    rw [h1, hw05]; rfl
  have hw03_eq : (α : ℤ) * g 4 + (β : ℤ) * g 5 = F - h + g 0 + g 3 := by
    have h1 : (α : ℤ) * g 4 + (β : ℤ) * g 5 = w03 := by exact_mod_cast hrW03.2.2
    rw [h1, hw03]; rfl
  have hb_gt : t < b := by omega
  have hd_gt : t < d := by omega
  have hζ_gt : t < ζ := by omega
  have hμ_ge : t + 1 ≤ μ := by omega
  have hγ_ge : t + 1 ≤ γ := by omega
  have hα_ge : t + 1 ≤ α := by omega
  have hle_h : t * δ ≤ h := by
    have hEq : ((a + t : ℕ) : ℤ) * g 0 + ((b - t : ℕ) : ℤ) * g 1 = (h : ℤ) - (t : ℤ) * δ := by
      have _hc0 : ((b - t : ℕ) : ℤ) = (b : ℤ) - t := by omega
      push_cast; rw [_hc0, ← hh0, hs0]; ring
    have hnn : (0 : ℤ) ≤ ((a + t : ℕ) : ℤ) * g 0 + ((b - t : ℕ) : ℤ) * g 1 := by positivity
    omega
  refine ⟨hle_h, ?_⟩
  have hsub_z : ((h - t * δ : ℕ) : ℤ) = (h : ℤ) - (t : ℤ) * δ := by omega
  have hintra : ∀ i : Fin 3,
      IntMem H (((h - t * δ : ℕ) : ℤ) - (g ⟨2 * i.val, by omega⟩ : ℤ) -
        (g ⟨2 * i.val + 1, by omega⟩ : ℤ)) := by
    intro i; fin_cases i
    · refine ⟨(a + t - 1) * g 0 + (b - t - 1) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
      have _hc0 : ((a + t - 1 : ℕ) : ℤ) = (a : ℤ) + t - 1 := by omega
      have _hc1 : ((b - t - 1 : ℕ) : ℤ) = (b : ℤ) - t - 1 := by omega
      change (((a + t - 1) * g 0 + (b - t - 1) * g 1 : ℕ) : ℤ) = ((h - t * δ : ℕ) : ℤ) - g 0 - g 1
      push_cast; rw [_hc0, _hc1, hsub_z, ← hh0, hs0]; ring
    · refine ⟨(c + t - 1) * g 2 + (d - t - 1) * g 3, pair_lin_mem hS 2 3 _ _, ?_⟩
      have _hc0 : ((c + t - 1 : ℕ) : ℤ) = (c : ℤ) + t - 1 := by omega
      have _hc1 : ((d - t - 1 : ℕ) : ℤ) = (d : ℤ) - t - 1 := by omega
      change (((c + t - 1) * g 2 + (d - t - 1) * g 3 : ℕ) : ℤ) = ((h - t * δ : ℕ) : ℤ) - g 2 - g 3
      push_cast; rw [_hc0, _hc1, hsub_z, ← hh1, hs1']; ring
    · refine ⟨(ξ + t - 1) * g 4 + (ζ - t - 1) * g 5, pair_lin_mem hS 4 5 _ _, ?_⟩
      have _hc0 : ((ξ + t - 1 : ℕ) : ℤ) = (ξ : ℤ) + t - 1 := by omega
      have _hc1 : ((ζ - t - 1 : ℕ) : ℤ) = (ζ : ℤ) - t - 1 := by omega
      change (((ξ + t - 1) * g 4 + (ζ - t - 1) * g 5 : ℕ) : ℤ) = ((h - t * δ : ℕ) : ℤ) - g 4 - g 5
      push_cast; rw [_hc0, _hc1, hsub_z, ← hh2, hs2]; ring
  have hvert : ∀ u : Fin 6, IntMem H (((h - t * δ : ℕ) : ℤ) - (g u : ℤ)) := by
    intro u; fin_cases u
    · change IntMem H (((h - t * δ : ℕ) : ℤ) - g 0)
      have h01 : IntMem H (((h - t * δ : ℕ) : ℤ) - g 0 - g 1) := hintra 0
      convert intMem_add h01 (intMem_of_nat (g_mem hS 1)) using 1; ring
    · change IntMem H (((h - t * δ : ℕ) : ℤ) - g 1)
      have h01 : IntMem H (((h - t * δ : ℕ) : ℤ) - g 0 - g 1) := hintra 0
      convert intMem_add h01 (intMem_of_nat (g_mem hS 0)) using 1; ring
    · change IntMem H (((h - t * δ : ℕ) : ℤ) - g 2)
      have h23 : IntMem H (((h - t * δ : ℕ) : ℤ) - g 2 - g 3) := hintra 1
      convert intMem_add h23 (intMem_of_nat (g_mem hS 3)) using 1; ring
    · change IntMem H (((h - t * δ : ℕ) : ℤ) - g 3)
      have h23 : IntMem H (((h - t * δ : ℕ) : ℤ) - g 2 - g 3) := hintra 1
      convert intMem_add h23 (intMem_of_nat (g_mem hS 2)) using 1; ring
    · change IntMem H (((h - t * δ : ℕ) : ℤ) - g 4)
      have h45 : IntMem H (((h - t * δ : ℕ) : ℤ) - g 4 - g 5) := hintra 2
      convert intMem_add h45 (intMem_of_nat (g_mem hS 5)) using 1; ring
    · change IntMem H (((h - t * δ : ℕ) : ℤ) - g 5)
      have h45 : IntMem H (((h - t * δ : ℕ) : ℤ) - g 4 - g 5) := hintra 2
      convert intMem_add h45 (intMem_of_nat (g_mem hS 4)) using 1; ring
  apply mem_B123_of_edges hS hvert hintra
  intro i j hij u hu v hv
  suffices hcomp : IntMem H (F - (((h - t * δ : ℕ) : ℤ) - (g u : ℤ) - (g v : ℤ))) from
    fun hm => (hS.symmetric _).mp hm hcomp
  have hshift_03 (k : ℕ) (hk : k ≤ α) : IntMem H (F - h + g 0 + g 3 + (k : ℤ) * δ) := by
    refine ⟨(α - k) * g 4 + (β + k) * g 5, pair_lin_mem hS 4 5 _ _, ?_⟩
    have _hc0 : ((α - k : ℕ) : ℤ) = (α : ℤ) - k := by omega
    push_cast; rw [_hc0, ← hw03_eq, hs2]; ring
  have hshift_05 (k : ℕ) (hk : k ≤ γ) : IntMem H (F - h + g 0 + g 5 + (k : ℤ) * δ) := by
    refine ⟨(γ - k) * g 2 + (η + k) * g 3, pair_lin_mem hS 2 3 _ _, ?_⟩
    have _hc0 : ((γ - k : ℕ) : ℤ) = (γ : ℤ) - k := by omega
    push_cast; rw [_hc0, ← hw05_eq, hs1']; ring
  have hshift_25 (k : ℕ) (hk : k ≤ μ) : IntMem H (F - h + g 2 + g 5 + (k : ℤ) * δ) := by
    refine ⟨(μ - k) * g 0 + (ν + k) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
    have _hc0 : ((μ - k : ℕ) : ℤ) = (μ : ℤ) - k := by omega
    push_cast; rw [_hc0, ← hw25_eq, hs0]; ring
  have htm1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu hv <;>
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  all_goals
    first
    | (convert hshift_03 (t + 1) (by omega) using 1; push_cast; rw [hsub_z]; linarith only [hs0, hs1', hs2])
    | (convert hshift_03 t (by omega) using 1; push_cast; rw [hsub_z]; linarith only [hs0, hs1', hs2])
    | (convert hshift_03 (t - 1) (by omega) using 1; push_cast; rw [htm1]; rw [hsub_z]; linarith only [hs0, hs1', hs2])
    | (convert hshift_05 (t + 1) (by omega) using 1; push_cast; rw [hsub_z]; linarith only [hs0, hs1', hs2])
    | (convert hshift_05 t (by omega) using 1; push_cast; rw [hsub_z]; linarith only [hs0, hs1', hs2])
    | (convert hshift_05 (t - 1) (by omega) using 1; push_cast; rw [htm1]; rw [hsub_z]; linarith only [hs0, hs1', hs2])
    | (convert hshift_25 (t + 1) (by omega) using 1; push_cast; rw [hsub_z]; linarith only [hs0, hs1', hs2])
    | (convert hshift_25 t (by omega) using 1; push_cast; rw [hsub_z]; linarith only [hs0, hs1', hs2])
    | (convert hshift_25 (t - 1) (by omega) using 1; push_cast; rw [htm1]; rw [hsub_z]; linarith only [hs0, hs1', hs2])

/-- Linear shift of unwrapped pair representations along a contiguous `B123` walk. -/
private theorem walk_B123_linear {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (hNowrap : Nowrap6Hyp)
    {h₁ K : ℕ} (hwalk : IsContiguousWalk (B123 g) δ h₁ K) (i : Fin 3)
    {a₁ b₁ : ℕ} (hrep1 : IsUnwrappedRep6 g i h₁ a₁ b₁) :
    ∀ r < K, IsUnwrappedRep6 g i (h₁ + r * δ) (a₁ - r) (b₁ + r) ∧ r < a₁ ∧ 1 ≤ b₁ := by
  have h1_mem : h₁ ∈ B123 g := by simpa using hwalk.2 0 hwalk.1
  obtain ⟨a₁', b₁', ha1, hb1, hrep1'⟩ := B123_unwrapped_reps hS hNowrap h1_mem i
  obtain ⟨rfl, rfl⟩ := unwrapped_unique hS i hrep1 hrep1'
  intro r hr
  induction r with
  | zero =>
    simpa using ⟨hrep1, ha1, hb1⟩
  | succ r ih =>
    obtain ⟨hrepr, hra, _⟩ := ih (by omega)
    have hr_mem : h₁ + r * δ ∈ B123 g := hwalk.2 r (by omega)
    have hr1_mem : h₁ + (r + 1) * δ ∈ B123 g := hwalk.2 (r + 1) hr
    obtain ⟨ar, br, har1, hbr1, hrepr'⟩ := B123_unwrapped_reps hS hNowrap hr_mem i
    obtain ⟨har_eq, hbr_eq⟩ := unwrapped_unique hS i hrepr hrepr'
    have har_ge1 : 1 ≤ a₁ - r := by omega
    have hstep_i : g ⟨2 * i.val + 1, by omega⟩ = g ⟨2 * i.val, by omega⟩ + δ := hS.step i
    have hnext_eq : (a₁ - (r + 1)) * g ⟨2 * i.val, by omega⟩ +
        (b₁ + (r + 1)) * g ⟨2 * i.val + 1, by omega⟩ = h₁ + (r + 1) * δ := by
      have heq := hrepr.2.2
      have hsub : a₁ - r = (a₁ - (r + 1)) + 1 := by omega
      rw [hsub] at heq
      have : ((a₁ - (r + 1) + 1) * g ⟨2 * i.val, by omega⟩ + (b₁ + r) * g ⟨2 * i.val + 1, by omega⟩) + δ =
          (h₁ + r * δ) + δ := congrArg (· + δ) heq
      have hring : (a₁ - (r + 1) + 1) * g ⟨2 * i.val, by omega⟩ +
          (b₁ + r) * g ⟨2 * i.val + 1, by omega⟩ + δ =
          (a₁ - (r + 1)) * g ⟨2 * i.val, by omega⟩ + (b₁ + (r + 1)) * g ⟨2 * i.val + 1, by omega⟩ := by
        rw [hstep_i]; ring
      have hring2 : h₁ + r * δ + δ = h₁ + (r + 1) * δ := by ring
      omega
    obtain ⟨hh1_mem, hvert1, hnc1⟩ := B123_spec hS hr1_mem
    have hout1 : ∃ v : Fin 6, v ∉ matchedPair i ∧ IntMem H (((h₁ + (r + 1) * δ : ℕ) : ℤ) - (g v : ℤ)) := by
      fin_cases i
      · exact ⟨2, by decide, hvert1 2⟩
      · exact ⟨0, by decide, hvert1 0⟩
      · exact ⟨0, by decide, hvert1 0⟩
    have hnc1' : ∀ u ∈ matchedPair i, ∀ v : Fin 6, v ∉ matchedPair i →
        ¬ IntMem H (((h₁ + (r + 1) * δ : ℕ) : ℤ) - (g u : ℤ) - (g v : ℤ)) := by
      intro u hu v hv
      let j : Fin 3 := ⟨v.val / 2, by omega⟩
      have hvj : v ∈ matchedPair j := by fin_cases v <;> simp [j, matchedPair, matchedPairK]
      have hij : i ≠ j := fun hEq => hv (hEq ▸ hvj)
      exact hnc1 i j hij u hu v hvj
    have hu_next := nowrap_pair hS hNowrap i hh1_mem hnc1' hout1 _ _ hnext_eq
    obtain ⟨an, bn, han1, _, hrn'⟩ := B123_unwrapped_reps hS hNowrap hr1_mem i
    obtain ⟨han_eq, _⟩ := unwrapped_unique hS i hu_next hrn'
    exact ⟨hu_next, by omega, hb1⟩

/-- Helper for `BB` top-end contradiction when `ξK = 1` and `aK ≥ 2`. -/
private theorem B123_BB_top_contra {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (hNowrap : Nowrap6Hyp)
    (hK : 2 ≤ K) (hwalk : IsContiguousWalk (B123 g) δ h₁ K)
    {aK bK ξK ζK : ℕ}
    (hrK0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrK2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) ξK ζK)
    (hξK1 : ξK = 1) (haK2 : 2 ≤ aK)
    (hcenter : Hstar g F h₁ = ((h₁ + (K - 1) * δ : ℕ) : ℤ) ∨
               Hstar g F h₁ = ((h₁ + (K - 1) * δ : ℕ) : ℤ) - (δ : ℤ))
    (h0_no_cross : ∀ i j : Fin 3, i ≠ j → ∀ u ∈ matchedPair i, ∀ v ∈ matchedPair j,
      ¬ IntMem H ((h₁ : ℤ) - (δ : ℤ) - (g u : ℤ) - (g v : ℤ)))
    (hK1_no_cross : ∀ i j : Fin 3, i ≠ j → ∀ u ∈ matchedPair i, ∀ v ∈ matchedPair j,
      ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - (g u : ℤ) - (g v : ℤ))) :
    False := by
  have hs0 : (g 1 : ℤ) = (g 0 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step0 hS
  have hs1 : (g 3 : ℤ) = (g 2 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step1 hS
  have hs2 : (g 5 : ℤ) = (g 4 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step2 hS
  set hK1 : ℕ := h₁ + K * δ
  have hK1_step : h₁ + (K - 1) * δ + δ = hK1 := by
    dsimp [hK1]
    calc h₁ + (K - 1) * δ + δ = h₁ + ((K - 1) + 1) * δ := by ring
      _ = h₁ + K * δ := by rw [Nat.sub_add_cancel (by omega)]
  have hhK1_0 : (aK - 1) * g 0 + (bK + 1) * g 1 = hK1 := by
    have h0 : aK * g 0 + bK * g 1 = h₁ + (K - 1) * δ := hrK0.2.2
    have hstep := g_step0 hS
    have ha_eq : aK = (aK - 1) + 1 := by omega
    have h0' : ((aK - 1) + 1) * g 0 + bK * g 1 = h₁ + (K - 1) * δ := by rwa [← ha_eq]
    calc (aK - 1) * g 0 + (bK + 1) * g 1
        = ((aK - 1) + 1) * g 0 + bK * g 1 + δ := by rw [hstep]; ring
      _ = h₁ + (K - 1) * δ + δ := by rw [h0']
      _ = hK1 := hK1_step
  have hhK1_2 : 0 * g 4 + (ζK + 1) * g 5 = hK1 := by
    have h2 : ξK * g 4 + ζK * g 5 = h₁ + (K - 1) * δ := hrK2.2.2
    rw [hξK1] at h2
    have hstep := g_step2 hS
    calc 0 * g 4 + (ζK + 1) * g 5
        = 1 * g 4 + ζK * g 5 + δ := by rw [hstep]; ring
      _ = h₁ + (K - 1) * δ + δ := by rw [h2]
      _ = hK1 := hK1_step
  have hhK1_mem : hK1 ∈ H := hhK1_0 ▸ pair_lin_mem hS 0 1 _ _
  have hhK2_mem : hK1 + δ ∈ H := by
    have : hK1 + δ = (aK - 2) * g 0 + (bK + 2) * g 1 := by
      have hstep := g_step0 hS
      have hsub : aK - 1 = (aK - 2) + 1 := by omega
      have h0' : ((aK - 2) + 1) * g 0 + (bK + 1) * g 1 = hK1 := by rwa [← hsub]
      rw [← h0', hstep]; ring
    rw [this]; exact pair_lin_mem hS 0 1 _ _
  have hnc2 : ∀ u ∈ matchedPair 2, ∀ v : Fin 6, v ∉ matchedPair 2 →
      ¬ IntMem H ((hK1 : ℤ) - (g u : ℤ) - (g v : ℤ)) := by
    intro u hu v hv
    let j : Fin 3 := ⟨v.val / 2, by omega⟩
    have hvj : v ∈ matchedPair j := by fin_cases v <;> simp [j, matchedPair, matchedPairK]
    have hij : (2 : Fin 3) ≠ j := fun hEq => hv (hEq ▸ hvj)
    exact hK1_no_cross 2 j hij u hu v hvj
  have hout2 : ∃ v : Fin 6, v ∉ matchedPair 2 ∧ IntMem H ((hK1 : ℤ) - (g v : ℤ)) := by
    refine ⟨0, by decide, ⟨(aK - 2) * g 0 + (bK + 1) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩⟩
    have hsub : aK - 1 = (aK - 2) + 1 := by omega
    have hnat : (aK - 2) * g 0 + (bK + 1) * g 1 + g 0 = hK1 := by
      have h0' : ((aK - 2) + 1) * g 0 + (bK + 1) * g 1 = hK1 := by rwa [← hsub]
      linarith
    omega
  have hno_g4 : ¬ IntMem H ((hK1 : ℤ) - (g 4 : ℤ)) := by
    intro h4
    obtain ⟨m, hm, hmEq⟩ := h4
    obtain ⟨x, hx⟩ := mem_H_weightedDegree hS hm
    have hx0 : ∀ v : Fin 6, v ∉ matchedPair 2 → x v = 0 := by
      intro v hv
      by_contra hne0
      have hvpos : 1 ≤ x v := Nat.pos_of_ne_zero hne0
      let y : Fin 6 → ℕ := fun j => if j = v then x j - 1 else x j
      have hy : weightedDegree g y + g v = m := by
        rw [← hx]
        have h1' : weightedDegree g x = ∑ j ∈ Finset.univ.erase v, x j * g j + x v * g v := by
          rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_comm]
        have h2' : weightedDegree g y = ∑ j ∈ Finset.univ.erase v, x j * g j + (x v - 1) * g v := by
          rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_comm]
          congr 1
          · apply Finset.sum_congr rfl; intro j hj; simp [y, Finset.ne_of_mem_erase hj]
          · simp [y]
        rw [h1', h2']
        have hsub1 := Nat.sub_add_cancel hvpos
        calc ∑ j ∈ Finset.univ.erase v, x j * g j + (x v - 1) * g v + g v
            = ∑ j ∈ Finset.univ.erase v, x j * g j + ((x v - 1) + 1) * g v := by ring
          _ = ∑ j ∈ Finset.univ.erase v, x j * g j + x v * g v := by rw [hsub1]
      have hmem_sub : m - g v ∈ H := by
        have : m - g v = weightedDegree g y := by omega
        rw [this, ← hS.generates]; exact (mem_closure_iff_weightedDegree g).mpr ⟨y, rfl⟩
      exact hnc2 4 (by decide) v hv ⟨m - g v, hmem_sub, by omega⟩
    have hrep4 : (x 4 + 1) * g 4 + x 5 * g 5 = hK1 := by
      rw [weightedDegree_fin6] at hx
      have h0 := hx0 0 (by decide); have h1 := hx0 1 (by decide)
      have h2 := hx0 2 (by decide); have h3 := hx0 3 (by decide)
      simp only [h0, h1, h2, h3, zero_mul, zero_add] at hx
      have hm_nat : m + g 4 = hK1 := by omega
      linarith
    have hu1 := nowrap_pair hS hNowrap 2 hhK1_mem hnc2 hout2 0 (ζK + 1) hhK1_2
    have hu2 := nowrap_pair hS hNowrap 2 hhK1_mem hnc2 hout2 (x 4 + 1) (x 5) hrep4
    have := (unwrapped_unique hS 2 hu1 hu2).1
    omega
  obtain ⟨Y, hY_mem, hY_eq⟩ := hS.symmetric.complement_of_gap hno_g4
  obtain ⟨xY, hxY⟩ := mem_H_weightedDegree hS hY_mem
  have hY_excl (idx : Fin 6) (hcomp : IntMem H (F - ((Y : ℤ) - (g idx : ℤ)))) : xY idx = 0 := by
    by_contra hne0
    have hvpos : 1 ≤ xY idx := Nat.pos_of_ne_zero hne0
    let y : Fin 6 → ℕ := fun j => if j = idx then xY j - 1 else xY j
    have hy : weightedDegree g y + g idx = Y := by
      rw [← hxY]
      have h1' : weightedDegree g xY = ∑ j ∈ Finset.univ.erase idx, xY j * g j + xY idx * g idx := by
        rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx), add_comm]
      have h2' : weightedDegree g y = ∑ j ∈ Finset.univ.erase idx, xY j * g j + (xY idx - 1) * g idx := by
        rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx), add_comm]
        congr 1
        · apply Finset.sum_congr rfl; intro j hj; simp [y, Finset.ne_of_mem_erase hj]
        · simp [y]
      rw [h1', h2']
      have hsub1 := Nat.sub_add_cancel hvpos
      calc ∑ j ∈ Finset.univ.erase idx, xY j * g j + (xY idx - 1) * g idx + g idx
          = ∑ j ∈ Finset.univ.erase idx, xY j * g j + ((xY idx - 1) + 1) * g idx := by ring
        _ = ∑ j ∈ Finset.univ.erase idx, xY j * g j + xY idx * g idx := by rw [hsub1]
    have hYsub : IntMem H ((Y : ℤ) - (g idx : ℤ)) := by
      refine ⟨weightedDegree g y, ?_, by omega⟩
      rw [← hS.generates]; exact (mem_closure_iff_weightedDegree g).mpr ⟨y, rfl⟩
    exact (hS.symmetric _).mp hYsub hcomp
  have hhK1_z : (hK1 : ℤ) = ((ζK + 1 : ℕ) : ℤ) * g 5 := by
    have : (ζK + 1) * g 5 = hK1 := by omega
    exact_mod_cast this.symm
  have hxY0 : xY 0 = 0 := hY_excl 0 (by
    refine ⟨ζK * g 5 + 1 * g 1, pair_lin_mem hS 5 1 _ _, ?_⟩
    push_cast at hhK1_z ⊢; linarith only [hY_eq, hhK1_z, hs0, hs2])
  have hxY2 : xY 2 = 0 := hY_excl 2 (by
    refine ⟨ζK * g 5 + 1 * g 3, pair_lin_mem hS 5 3 _ _, ?_⟩
    push_cast at hhK1_z ⊢; linarith only [hY_eq, hhK1_z, hs1, hs2])
  have hxY4 : xY 4 = 0 := hY_excl 4 (by refine ⟨hK1, hhK1_mem, by linarith⟩)
  have hxY5 : xY 5 = 0 := hY_excl 5 (by refine ⟨hK1 + δ, hhK2_mem, by push_cast; linarith⟩)
  have hY_13 : (Y : ℤ) = (xY 1 : ℤ) * g 1 + (xY 3 : ℤ) * g 3 := by
    have : Y = xY 1 * g 1 + xY 3 * g 3 := by
      rw [← hxY, weightedDegree_fin6, hxY0, hxY2, hxY4, hxY5]; ring
    exact_mod_cast this
  -- `Y = H*(hK) - g 1 - g 3` and `H*(hK) ∈ {h₁, h₁ - δ}` -> forbidden edge `(1, 3)` in `h₁` or `h₀`!
  have hKsub_z : ((h₁ + (K - 1) * δ : ℕ) : ℤ) = (hK1 : ℤ) - (δ : ℤ) := by
    have : h₁ + (K - 1) * δ + δ = hK1 := by
      dsimp [hK1]; calc h₁ + (K - 1) * δ + δ = h₁ + ((K - 1) + 1) * δ := by ring
        _ = h₁ + K * δ := by rw [Nat.sub_add_cancel (by omega)]
    omega
  rcases hcenter with hce | hce
  · -- `H*(hK) = h₁`: edge `(1, 3)` in `h₁ ∈ B123 g`!
    have h1_mem : h₁ ∈ B123 g := by simpa using hwalk.2 0 hwalk.1
    apply (B123_spec hS h1_mem).2.2 0 1 (by decide) 1 (by decide) 3 (by decide)
    refine ⟨Y, hY_mem, ?_⟩
    unfold Hstar at hce; linarith
  · -- `H*(hK) = h₁ - δ`: edge `(1, 3)` in `h₀`!
    apply h0_no_cross 0 1 (by decide) 1 (by decide) 3 (by decide)
    refine ⟨Y, hY_mem, ?_⟩
    unfold Hstar at hce; linarith

/-- Helper for `BB` bottom-end contradiction when `ζ₁ = 1` and `b₁ ≥ 2`. -/
private theorem B123_BB_bot_contra {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (hNowrap : Nowrap6Hyp)
    (hK : 2 ≤ K) (hwalk : IsContiguousWalk (B123 g) δ h₁ K)
    {a₁ b₁ ξ₁ ζ₁ : ℕ}
    (hr1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁)
    (hr1_2 : IsUnwrappedRep6 g 2 h₁ ξ₁ ζ₁)
    (hζ1_1 : ζ₁ = 1) (hb1_2 : 2 ≤ b₁)
    (hcenter : Hstar g F h₁ = ((h₁ + (K - 1) * δ : ℕ) : ℤ) ∨
               Hstar g F h₁ = ((h₁ + (K - 1) * δ : ℕ) : ℤ) - (δ : ℤ))
    (h0_no_cross : ∀ i j : Fin 3, i ≠ j → ∀ u ∈ matchedPair i, ∀ v ∈ matchedPair j,
      ¬ IntMem H ((h₁ : ℤ) - (δ : ℤ) - (g u : ℤ) - (g v : ℤ)))
    (hK1_no_cross : ∀ i j : Fin 3, i ≠ j → ∀ u ∈ matchedPair i, ∀ v ∈ matchedPair j,
      ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - (g u : ℤ) - (g v : ℤ))) :
    False := by
  have hs0 : (g 1 : ℤ) = (g 0 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step0 hS
  have hs1 : (g 3 : ℤ) = (g 2 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step1 hS
  have hs2 : (g 5 : ℤ) = (g 4 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step2 hS
  have hδ_le_h1 : δ ≤ h₁ := by
    have h0 : a₁ * g 0 + b₁ * g 1 = h₁ := hr1_0.2.2
    have hstep := g_step0 hS
    have : g 1 ≤ b₁ * g 1 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  set h₀ : ℕ := h₁ - δ
  have hh0_z : (h₀ : ℤ) = (h₁ : ℤ) - (δ : ℤ) := by omega
  have hh0_0 : (a₁ + 1) * g 0 + (b₁ - 1) * g 1 = h₀ := by
    have h0 : a₁ * g 0 + b₁ * g 1 = h₁ := hr1_0.2.2
    have hstep := g_step0 hS
    have hbsub : b₁ = (b₁ - 1) + 1 := by omega
    have h0' : a₁ * g 0 + ((b₁ - 1) + 1) * g 1 = h₁ := by rwa [← hbsub]
    have : (a₁ + 1) * g 0 + (b₁ - 1) * g 1 + δ = h₁ := by rw [← h0', hstep]; ring
    omega
  have hh0_2 : (ξ₁ + 1) * g 4 + 0 * g 5 = h₀ := by
    have h2 : ξ₁ * g 4 + ζ₁ * g 5 = h₁ := hr1_2.2.2
    rw [hζ1_1] at h2
    have hstep := g_step2 hS
    have : (ξ₁ + 1) * g 4 + 0 * g 5 + δ = h₁ := by rw [← h2, hstep]; ring
    omega
  have hh0_mem : h₀ ∈ H := hh0_0 ▸ pair_lin_mem hS 0 1 _ _
  have hhm1_mem : IntMem H ((h₀ : ℤ) - (δ : ℤ)) := by
    refine ⟨(a₁ + 2) * g 0 + (b₁ - 2) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
    have hstep := g_step0 hS
    have hsub : b₁ - 1 = (b₁ - 2) + 1 := by omega
    have h0' : (a₁ + 1) * g 0 + ((b₁ - 2) + 1) * g 1 = h₀ := by rwa [← hsub]
    have hnat : (a₁ + 2) * g 0 + (b₁ - 2) * g 1 + δ = h₀ := by rw [← h0', hstep]; ring
    omega
  have hnc2 : ∀ u ∈ matchedPair 2, ∀ v : Fin 6, v ∉ matchedPair 2 →
      ¬ IntMem H ((h₀ : ℤ) - (g u : ℤ) - (g v : ℤ)) := by
    intro u hu v hv
    let j : Fin 3 := ⟨v.val / 2, by omega⟩
    have hvj : v ∈ matchedPair j := by fin_cases v <;> simp [j, matchedPair, matchedPairK]
    have hij : (2 : Fin 3) ≠ j := fun hEq => hv (hEq ▸ hvj)
    rw [hh0_z]; exact h0_no_cross 2 j hij u hu v hvj
  have hout2 : ∃ v : Fin 6, v ∉ matchedPair 2 ∧ IntMem H ((h₀ : ℤ) - (g v : ℤ)) := by
    refine ⟨1, by decide, ⟨(a₁ + 1) * g 0 + (b₁ - 2) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩⟩
    have hsub : b₁ - 1 = (b₁ - 2) + 1 := by omega
    have h0' : (a₁ + 1) * g 0 + ((b₁ - 2) + 1) * g 1 = h₀ := by rwa [← hsub]
    have hnat : (a₁ + 1) * g 0 + (b₁ - 2) * g 1 + g 1 = h₀ := by linarith
    omega
  have hno_g5 : ¬ IntMem H ((h₀ : ℤ) - (g 5 : ℤ)) := by
    intro h5
    obtain ⟨m, hm, hmEq⟩ := h5
    obtain ⟨x, hx⟩ := mem_H_weightedDegree hS hm
    have hx0 : ∀ v : Fin 6, v ∉ matchedPair 2 → x v = 0 := by
      intro v hv
      by_contra hne0
      have hvpos : 1 ≤ x v := Nat.pos_of_ne_zero hne0
      let y : Fin 6 → ℕ := fun j => if j = v then x j - 1 else x j
      have hy : weightedDegree g y + g v = m := by
        rw [← hx]
        have h1' : weightedDegree g x = ∑ j ∈ Finset.univ.erase v, x j * g j + x v * g v := by
          rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_comm]
        have h2' : weightedDegree g y = ∑ j ∈ Finset.univ.erase v, x j * g j + (x v - 1) * g v := by
          rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_comm]
          congr 1
          · apply Finset.sum_congr rfl; intro j hj; simp [y, Finset.ne_of_mem_erase hj]
          · simp [y]
        rw [h1', h2']
        have hsub1 := Nat.sub_add_cancel hvpos
        calc ∑ j ∈ Finset.univ.erase v, x j * g j + (x v - 1) * g v + g v
            = ∑ j ∈ Finset.univ.erase v, x j * g j + ((x v - 1) + 1) * g v := by ring
          _ = ∑ j ∈ Finset.univ.erase v, x j * g j + x v * g v := by rw [hsub1]
      have hmem_sub : m - g v ∈ H := by
        have : m - g v = weightedDegree g y := by omega
        rw [this, ← hS.generates]; exact (mem_closure_iff_weightedDegree g).mpr ⟨y, rfl⟩
      exact hnc2 5 (by decide) v hv ⟨m - g v, hmem_sub, by omega⟩
    have hrep5 : x 4 * g 4 + (x 5 + 1) * g 5 = h₀ := by
      rw [weightedDegree_fin6] at hx
      have h0 := hx0 0 (by decide); have h1 := hx0 1 (by decide)
      have h2 := hx0 2 (by decide); have h3 := hx0 3 (by decide)
      simp only [h0, h1, h2, h3, zero_mul, zero_add] at hx
      have hm_nat : m + g 5 = h₀ := by omega
      linarith
    have hu1 := nowrap_pair hS hNowrap 2 hh0_mem hnc2 hout2 (ξ₁ + 1) 0 hh0_2
    have hu2 := nowrap_pair hS hNowrap 2 hh0_mem hnc2 hout2 (x 4) (x 5 + 1) hrep5
    have := (unwrapped_unique hS 2 hu1 hu2).2
    omega
  obtain ⟨Y, hY_mem, hY_eq⟩ := hS.symmetric.complement_of_gap hno_g5
  obtain ⟨xY, hxY⟩ := mem_H_weightedDegree hS hY_mem
  have hY_excl (idx : Fin 6) (hcomp : IntMem H (F - ((Y : ℤ) - (g idx : ℤ)))) : xY idx = 0 := by
    by_contra hne0
    have hvpos : 1 ≤ xY idx := Nat.pos_of_ne_zero hne0
    let y : Fin 6 → ℕ := fun j => if j = idx then xY j - 1 else xY j
    have hy : weightedDegree g y + g idx = Y := by
      rw [← hxY]
      have h1' : weightedDegree g xY = ∑ j ∈ Finset.univ.erase idx, xY j * g j + xY idx * g idx := by
        rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx), add_comm]
      have h2' : weightedDegree g y = ∑ j ∈ Finset.univ.erase idx, xY j * g j + (xY idx - 1) * g idx := by
        rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx), add_comm]
        congr 1
        · apply Finset.sum_congr rfl; intro j hj; simp [y, Finset.ne_of_mem_erase hj]
        · simp [y]
      rw [h1', h2']
      have hsub1 := Nat.sub_add_cancel hvpos
      calc ∑ j ∈ Finset.univ.erase idx, xY j * g j + (xY idx - 1) * g idx + g idx
          = ∑ j ∈ Finset.univ.erase idx, xY j * g j + ((xY idx - 1) + 1) * g idx := by ring
        _ = ∑ j ∈ Finset.univ.erase idx, xY j * g j + xY idx * g idx := by rw [hsub1]
    have hYsub : IntMem H ((Y : ℤ) - (g idx : ℤ)) := by
      refine ⟨weightedDegree g y, ?_, by omega⟩
      rw [← hS.generates]; exact (mem_closure_iff_weightedDegree g).mpr ⟨y, rfl⟩
    exact (hS.symmetric _).mp hYsub hcomp
  have hh0_z2 : (h₀ : ℤ) = ((ξ₁ + 1 : ℕ) : ℤ) * g 4 := by
    have : (ξ₁ + 1) * g 4 = h₀ := by omega
    exact_mod_cast this.symm
  have hxY1 : xY 1 = 0 := hY_excl 1 (by
    refine ⟨ξ₁ * g 4 + 1 * g 0, pair_lin_mem hS 4 0 _ _, ?_⟩
    push_cast at hh0_z2 ⊢; linarith only [hY_eq, hh0_z2, hs0, hs2])
  have hxY3 : xY 3 = 0 := hY_excl 3 (by
    refine ⟨ξ₁ * g 4 + 1 * g 2, pair_lin_mem hS 4 2 _ _, ?_⟩
    push_cast at hh0_z2 ⊢; linarith only [hY_eq, hh0_z2, hs1, hs2])
  have hxY4 : xY 4 = 0 := hY_excl 4 (by convert hhm1_mem using 1; linarith)
  have hxY5 : xY 5 = 0 := hY_excl 5 (by refine ⟨h₀, hh0_mem, by linarith⟩)
  -- `Y = H*(h₁) + δ - g 0 - g 2` and `H*(h₁) + δ ∈ {h_{K+1}, hK}` -> forbidden edge `(0, 2)` in `h_{K+1}` or `hK`!
  have hKsub_z : ((h₁ + (K - 1) * δ : ℕ) : ℤ) + (δ : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) := by
    have : h₁ + (K - 1) * δ + δ = h₁ + K * δ := by
      calc h₁ + (K - 1) * δ + δ = h₁ + ((K - 1) + 1) * δ := by ring
        _ = h₁ + K * δ := by rw [Nat.sub_add_cancel (by omega)]
    exact_mod_cast this
  rcases hcenter with hce | hce
  · -- `H*(h₁) + δ = h_{K+1}`: edge `(0, 2)` in `h_{K+1}`!
    apply hK1_no_cross 0 1 (by decide) 0 (by decide) 2 (by decide)
    refine ⟨Y, hY_mem, ?_⟩
    unfold Hstar at hce; linarith
  · -- `H*(h₁) + δ = hK`: edge `(0, 2)` in `hK ∈ B123 g`!
    have hK_mem : h₁ + (K - 1) * δ ∈ B123 g := hwalk.2 (K - 1) (by omega)
    apply (B123_spec hS hK_mem).2.2 0 1 (by decide) 0 (by decide) 2 (by decide)
    refine ⟨Y, hY_mem, ?_⟩
    unfold Hstar at hce; linarith

set_option maxHeartbeats 800000 in
/-- Theorem 5.2 (upper bound, single contiguous walk, and exact center lock):
`M₃(H) ≤ 3`, and whenever `B₁₂₃` is nonempty it forms a single contiguous step-`δ`
walk `h₁, ..., h_K` (`1 ≤ K ≤ 3`) with `H*(h₁) ∈ {h_K, h_K - δ}`. -/
theorem theorem_5_2_o12_sharp_upper {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (hNowrap : Nowrap6Hyp)
    (hCor23 : Cor23B123Hyp H g F) (hAxis : AxisB123Hyp g δ) :
    M3 g ≤ 3 ∧
    ((B123 g).Nonempty →
      ∃ h₁ K : ℕ, 1 ≤ K ∧ K ≤ 3 ∧ M3 g = K ∧
        B123 g = {h : ℕ | ∃ r < K, h = h₁ + r * δ} ∧
        (Hstar g F h₁ = ((h₁ + (K - 1) * δ : ℕ) : ℤ) ∨
         Hstar g F h₁ = ((h₁ + (K - 1) * δ : ℕ) : ℤ) - (δ : ℤ))) := by
  -- First show `B123 g` is finite (bounded above by `cLo6 g 0 * g 0 + cHi6 g 0 * g 1`).
  have hfin : (B123 g).Finite := by
    apply (Set.finite_Iio (cLo6 g 0 * g 0 + cHi6 g 0 * g 1)).subset
    intro h hh
    obtain ⟨a, b, _, _, hr0⟩ := B123_unwrapped_reps hS hNowrap hh 0
    have h1 : a * g 0 < cLo6 g 0 * g 0 := Nat.mul_lt_mul_of_pos_right hr0.1 (g_pos hS 0)
    have h2 : b * g 1 < cHi6 g 0 * g 1 := Nat.mul_lt_mul_of_pos_right hr0.2.1 (g_pos hS 1)
    have hEq : a * g 0 + b * g 1 = h := hr0.2.2
    show h < cLo6 g 0 * g 0 + cHi6 g 0 * g 1
    omega
  by_cases hne : (B123 g).Nonempty
  · -- Nonempty case: extract min `h₁` and max `hK` of `B123 g`
    let Sfin : Finset ℕ := hfin.toFinset
    have hSfin_ne : Sfin.Nonempty := by
      obtain ⟨x, hx⟩ := hne; exact ⟨x, hfin.mem_toFinset.mpr hx⟩
    set h₁ : ℕ := Sfin.min' hSfin_ne
    set hK : ℕ := Sfin.max' hSfin_ne
    have hh1_mem : h₁ ∈ B123 g := hfin.mem_toFinset.mp (Sfin.min'_mem hSfin_ne)
    have hhK_mem : hK ∈ B123 g := hfin.mem_toFinset.mp (Sfin.max'_mem hSfin_ne)
    have hmin : ∀ h ∈ B123 g, h₁ ≤ h := fun h hh => Sfin.min'_le h (hfin.mem_toFinset.mpr hh)
    have hmax : ∀ h ∈ B123 g, h ≤ hK := fun h hh => Sfin.le_max' h (hfin.mem_toFinset.mpr hh)
    have h51 := lemma_5_1_o12_line hS hNowrap hCor23
    have hδ_pos : 0 < δ := hS.hδ
    have hdvd_diff : δ ∣ hK - h₁ := by
      have hmod := h51.1 h₁ hh1_mem hK hhK_mem
      have hle : h₁ ≤ hK := hmin hK hhK_mem
      have : (hK - h₁) % δ = 0 := by
        have h1 : h₁ = δ * (h₁ / δ) + h₁ % δ := (Nat.div_add_mod h₁ δ).symm
        have h2 : hK = δ * (hK / δ) + hK % δ := (Nat.div_add_mod hK δ).symm
        rw [← hmod] at h2
        have : hK - h₁ = δ * (hK / δ - h₁ / δ) := by
          have : h₁ / δ ≤ hK / δ := Nat.div_le_div_right hle
          zify [hle, this] at h1 h2 ⊢; linarith
        rw [this, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero this
    set K : ℕ := (hK - h₁) / δ + 1
    have hK_ge1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
    have hhK_eq : hK = h₁ + (K - 1) * δ := by
      have hle : h₁ ≤ hK := hmin hK hhK_mem
      have hmul : (hK - h₁) / δ * δ = hK - h₁ := Nat.div_mul_cancel hdvd_diff
      have hK1 : K - 1 = (hK - h₁) / δ := Nat.add_sub_cancel _ 1
      rw [hK1, hmul]; omega
    -- Center lock: `H*(h₁) ∈ {hK, hK - δ}`
    obtain ⟨s₁, hs1_eq⟩ := (h51.2.1 h₁ hh1_mem).2
    have hcenter : Hstar g F h₁ = (hK : ℤ) ∨ Hstar g F h₁ = (hK : ℤ) - (δ : ℤ) := by
      have hnot_hi : ¬ ((hK : ℤ) + (δ : ℤ) ≤ Hstar g F h₁) := by
        intro hge
        have hs1_geK : (K : ℤ) ≤ s₁ := by
          have hhK_z : (hK : ℤ) = (h₁ : ℤ) + ((K - 1 : ℕ) : ℤ) * δ := by exact_mod_cast hhK_eq
          have hK1z : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
          have hδz : (0 : ℤ) < (δ : ℤ) := by exact_mod_cast hδ_pos
          nlinarith only [hge, hhK_z, hs1_eq, hK1z, hδz]
        have hmem_K : h₁ + K * δ ∈ B123 g :=
          step_mem_B123_up hS hNowrap hCor23 hh1_mem (s := s₁.toNat) (by omega)
            (by rw [Int.toNat_of_nonneg (by omega)]; exact hs1_eq) (by omega) (by omega)
        have hle := hmax (h₁ + K * δ) hmem_K
        rw [hhK_eq] at hle
        have hstepK : (K - 1) * δ + δ = K * δ := by
          calc (K - 1) * δ + δ = ((K - 1) + 1) * δ := by ring
            _ = K * δ := by rw [Nat.sub_add_cancel hK_ge1]
        omega
      have hnot_lo : ¬ (Hstar g F h₁ ≤ (hK : ℤ) - 2 * (δ : ℤ)) := by
        intro hle
        have hHstar_K : Hstar g F hK - (hK : ℤ) = -(((K - 1 : ℕ) : ℤ) - s₁ + ((K - 1 : ℕ) : ℤ)) * (δ : ℤ) := by
          have hhK_z : (hK : ℤ) = (h₁ : ℤ) + ((K - 1 : ℕ) : ℤ) * δ := by exact_mod_cast hhK_eq
          have hsym_H : Hstar g F hK + (hK : ℤ) = Hstar g F h₁ + (h₁ : ℤ) := by unfold Hstar; ring
          linarith only [hhK_z, hsym_H, hs1_eq]
        have hsp_ge : (K : ℤ) + 1 ≤ ((K - 1 : ℕ) : ℤ) - s₁ + ((K - 1 : ℕ) : ℤ) := by
          have hhK_z : (hK : ℤ) = (h₁ : ℤ) + ((K - 1 : ℕ) : ℤ) * δ := by exact_mod_cast hhK_eq
          have hK1z : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
          have hδz : (0 : ℤ) < (δ : ℤ) := by exact_mod_cast hδ_pos
          nlinarith only [hle, hhK_z, hs1_eq, hK1z, hδz]
        set sp : ℕ := (((K - 1 : ℕ) : ℤ) - s₁ + ((K - 1 : ℕ) : ℤ)).toNat
        have hsp_z : (sp : ℤ) = ((K - 1 : ℕ) : ℤ) - s₁ + ((K - 1 : ℕ) : ℤ) :=
          Int.toNat_of_nonneg (by omega)
        obtain ⟨hle_hK, hmem_0⟩ := step_mem_B123_dn hS hNowrap hCor23 hhK_mem (sp := sp) (by omega)
          (by rw [hsp_z]; exact hHstar_K) (t := K) (by omega) (by omega)
        have hmin0 := hmin (hK - K * δ) hmem_0
        rw [hhK_eq] at hmin0 hle_hK
        have hstepK : (K - 1) * δ + δ = K * δ := by
          calc (K - 1) * δ + δ = ((K - 1) + 1) * δ := by ring
            _ = K * δ := by rw [Nat.sub_add_cancel hK_ge1]
        omega
      have hhK_z : (hK : ℤ) = (h₁ : ℤ) + ((K - 1 : ℕ) : ℤ) * δ := by exact_mod_cast hhK_eq
      have hdiff_s : Hstar g F h₁ - (hK : ℤ) = (s₁ - ((K - 1 : ℕ) : ℤ)) * (δ : ℤ) := by linarith
      have hδz : (0 : ℤ) < (δ : ℤ) := by exact_mod_cast hδ_pos
      have hsd_le : s₁ - ((K - 1 : ℕ) : ℤ) ≤ 0 := by nlinarith only [hnot_hi, hdiff_s, hδz]
      have hsd_ge : -1 ≤ s₁ - ((K - 1 : ℕ) : ℤ) := by nlinarith only [hnot_lo, hdiff_s, hδz]
      have hcases : s₁ - ((K - 1 : ℕ) : ℤ) = 0 ∨ s₁ - ((K - 1 : ℕ) : ℤ) = -1 := by omega
      rcases hcases with h0 | hm1
      · left; rw [h0] at hdiff_s; linarith
      · right; rw [hm1] at hdiff_s; linarith
    -- Exact set equality `B123 g = {h₁ + r * δ | r < K}`
    have hset_eq : B123 g = {h : ℕ | ∃ r < K, h = h₁ + r * δ} := by
      ext h
      constructor
      · intro hh
        have hlo := hmin h hh
        have hhi := hmax h hh
        have hmod := h51.1 h₁ hh1_mem h hh
        have hdvd : δ ∣ h - h₁ := by
          have : (h - h₁) % δ = 0 := by
            have e1 : h₁ = δ * (h₁ / δ) + h₁ % δ := (Nat.div_add_mod h₁ δ).symm
            have e2 : h = δ * (h / δ) + h % δ := (Nat.div_add_mod h δ).symm
            rw [← hmod] at e2
            have : h - h₁ = δ * (h / δ - h₁ / δ) := by
              have : h₁ / δ ≤ h / δ := Nat.div_le_div_right hlo
              zify [hlo, this] at e1 e2 ⊢; linarith
            rw [this, Nat.mul_mod_right]
          exact Nat.dvd_of_mod_eq_zero this
        refine ⟨(h - h₁) / δ, ?_, ?_⟩
        · have h1 := Nat.div_mul_cancel hdvd
          have h2 : h₁ + (h - h₁) / δ * δ ≤ h₁ + (K - 1) * δ := by omega
          have h3 : (h - h₁) / δ ≤ K - 1 := by nlinarith only [h2, hδ_pos]
          omega
        · have h1 := Nat.div_mul_cancel hdvd; omega
      · rintro ⟨r, hr, rfl⟩
        by_cases hr0 : r = 0
        · simpa [hr0] using hh1_mem
        · by_cases hrK : r = K - 1
          · rwa [hrK, ← hhK_eq]
          · -- `1 ≤ r ≤ K - 2`, so `K ≥ 3` and `s₁ ≥ K - 2 ≥ r`
            have hhK_z : (hK : ℤ) = (h₁ : ℤ) + ((K - 1 : ℕ) : ℤ) * δ := by exact_mod_cast hhK_eq
            have hs1_ge : (K - 2 : ℤ) ≤ s₁ := by
              have hK1z : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
              have hδz : (0 : ℤ) < (δ : ℤ) := by exact_mod_cast hδ_pos
              rcases hcenter with hc | hc <;> nlinarith only [hc, hhK_z, hs1_eq, hK1z, hδz]
            exact step_mem_B123_up hS hNowrap hCor23 hh1_mem (s := s₁.toNat) (by omega)
              (by rw [Int.toNat_of_nonneg (by omega)]; exact hs1_eq) (by omega) (by omega)
    have hwalk : IsContiguousWalk (B123 g) δ h₁ K := by
      refine ⟨hK_ge1, fun r hr => ?_⟩
      rw [hset_eq]; exact ⟨r, hr, rfl⟩
    -- Prove `K ≤ 3` by contradiction (`4 ≤ K`)
    have hK_le3 : K ≤ 3 := by
      by_contra hK_gt
      have hK4 : 4 ≤ K := by omega
      have hs0 : (g 1 : ℤ) = (g 0 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step0 hS
      have hs1' : (g 3 : ℤ) = (g 2 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step1 hS
      have hs2 : (g 5 : ℤ) = (g 4 : ℤ) + (δ : ℤ) := by exact_mod_cast g_step2 hS
      obtain ⟨a₁, b₁, ha1, hb1, hr1_0⟩ := B123_unwrapped_reps hS hNowrap hh1_mem 0
      obtain ⟨c₁, d₁, hc1, hd1, hr1_1⟩ := B123_unwrapped_reps hS hNowrap hh1_mem 1
      obtain ⟨ξ₁, ζ₁, hξ1, hζ1, hr1_2⟩ := B123_unwrapped_reps hS hNowrap hh1_mem 2
      have hlin0 := walk_B123_linear hS hNowrap hwalk 0 hr1_0 (K - 1) (by omega)
      have hlin1 := walk_B123_linear hS hNowrap hwalk 1 hr1_1 (K - 1) (by omega)
      have hlin2 := walk_B123_linear hS hNowrap hwalk 2 hr1_2 (K - 1) (by omega)
      set aK := a₁ - (K - 1); set bK := b₁ + (K - 1)
      set cK := c₁ - (K - 1); set dK := d₁ + (K - 1)
      set ξK := ξ₁ - (K - 1); set ζK := ζ₁ + (K - 1)
      have hrK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK := hlin0.1
      have hrK_1 : IsUnwrappedRep6 g 1 (h₁ + (K - 1) * δ) cK dK := hlin1.1
      have hrK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) ξK ζK := hlin2.1
      have haK1 : 1 ≤ aK := by omega
      have hcK1 : 1 ≤ cK := by omega
      have hξK1 : 1 ≤ ξK := by omega
      have ha1_ge : K ≤ a₁ := by omega
      have hc1_ge : K ≤ c₁ := by omega
      have hξ1_ge : K ≤ ξ₁ := by omega
      have hbK_ge : K ≤ bK := by omega
      have hdK_ge : K ≤ dK := by omega
      have hζK_ge : K ≤ ζK := by omega
      -- Mixed & wrong-parity cross-edges automatically vanish at `h₀` and `h_{K+1}`!
      obtain ⟨_, _, hnc1⟩ := B123_spec hS hh1_mem
      obtain ⟨_, _, hncK⟩ := B123_spec hS (hhK_eq ▸ hhK_mem)
      have h0_no_dn_mix : ∀ i j : Fin 3, i ≠ j →
          ¬ IntMem H ((h₁ : ℤ) - (δ : ℤ) - (g ⟨2 * i.val, by omega⟩ : ℤ) - (g ⟨2 * j.val, by omega⟩ : ℤ)) ∧
          ¬ IntMem H ((h₁ : ℤ) - (δ : ℤ) - (g ⟨2 * i.val, by omega⟩ : ℤ) - (g ⟨2 * j.val + 1, by omega⟩ : ℤ)) := by
        intro i j hij
        have hsi : (g ⟨2 * i.val + 1, by omega⟩ : ℤ) = (g ⟨2 * i.val, by omega⟩ : ℤ) + δ := by
          exact_mod_cast hS.step i
        have hsj : (g ⟨2 * j.val + 1, by omega⟩ : ℤ) = (g ⟨2 * j.val, by omega⟩ : ℤ) + δ := by
          exact_mod_cast hS.step j
        constructor
        · intro hm; apply hnc1 i j hij ⟨2 * i.val, by omega⟩ (by simp [matchedPair, matchedPairK])
            ⟨2 * j.val + 1, by omega⟩ (by simp [matchedPair, matchedPairK])
          convert hm using 1; linarith
        · intro hm; apply hnc1 i j hij ⟨2 * i.val + 1, by omega⟩ (by simp [matchedPair, matchedPairK])
            ⟨2 * j.val + 1, by omega⟩ (by simp [matchedPair, matchedPairK])
          convert hm using 1; linarith
      have hK1_no_up_mix : ∀ i j : Fin 3, i ≠ j →
          ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - (g ⟨2 * i.val + 1, by omega⟩ : ℤ) - (g ⟨2 * j.val + 1, by omega⟩ : ℤ)) ∧
          ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - (g ⟨2 * i.val, by omega⟩ : ℤ) - (g ⟨2 * j.val + 1, by omega⟩ : ℤ)) := by
        intro i j hij
        have hsi : (g ⟨2 * i.val + 1, by omega⟩ : ℤ) = (g ⟨2 * i.val, by omega⟩ : ℤ) + δ := by
          exact_mod_cast hS.step i
        have hsj : (g ⟨2 * j.val + 1, by omega⟩ : ℤ) = (g ⟨2 * j.val, by omega⟩ : ℤ) + δ := by
          exact_mod_cast hS.step j
        have hKeq : ((h₁ + K * δ : ℕ) : ℤ) - (δ : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by
          have : h₁ + (K - 1) * δ + δ = h₁ + K * δ := by
            calc h₁ + (K - 1) * δ + δ = h₁ + ((K - 1) + 1) * δ := by ring
              _ = h₁ + K * δ := by rw [Nat.sub_add_cancel (by omega)]
          omega
        constructor
        · intro hm; apply hncK i j hij ⟨2 * i.val, by omega⟩ (by simp [matchedPair, matchedPairK])
            ⟨2 * j.val + 1, by omega⟩ (by simp [matchedPair, matchedPairK])
          convert hm using 1; linarith
        · intro hm; apply hncK i j hij ⟨2 * i.val, by omega⟩ (by simp [matchedPair, matchedPairK])
            ⟨2 * j.val, by omega⟩ (by simp [matchedPair, matchedPairK])
          convert hm using 1; linarith
      -- Branch 1: `h_{K+1}` has a pure-DN cross-edge
      by_cases hK1_ce : ∃ i j : Fin 3, i ≠ j ∧
          IntMem H (((h₁ + K * δ : ℕ) : ℤ) - (g ⟨2 * i.val, by omega⟩ : ℤ) - (g ⟨2 * j.val, by omega⟩ : ℤ))
      · obtain ⟨i, j, hij, hm⟩ := hK1_ce
        obtain ⟨m, hm_mem, hm_eq⟩ := hm
        obtain ⟨x, hx⟩ := mem_H_weightedDegree hS hm_mem
        -- Any odd generator in `x` creates a forbidden mixed cross-edge with `g_{2i}` or `g_{2j}`!
        have hx_odd_zero (k : Fin 3) : x ⟨2 * k.val + 1, by omega⟩ = 0 := by
          by_contra hne0
          have hvpos : 1 ≤ x ⟨2 * k.val + 1, by omega⟩ := Nat.pos_of_ne_zero hne0
          let u : Fin 6 := ⟨2 * k.val + 1, by omega⟩
          let y : Fin 6 → ℕ := fun t => if t = u then x t - 1 else x t
          have hy : weightedDegree g y + g u = m := by
            rw [← hx]
            have e1 : weightedDegree g x = ∑ t ∈ Finset.univ.erase u, x t * g t + x u * g u := by
              rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), add_comm]
            have e2 : weightedDegree g y = ∑ t ∈ Finset.univ.erase u, x t * g t + (x u - 1) * g u := by
              rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), add_comm]
              congr 1
              · apply Finset.sum_congr rfl; intro t ht; simp [y, Finset.ne_of_mem_erase ht]
              · simp [y]
            rw [e1, e2]
            have hsub1 := Nat.sub_add_cancel hvpos
            calc ∑ t ∈ Finset.univ.erase u, x t * g t + (x u - 1) * g u + g u
                = ∑ t ∈ Finset.univ.erase u, x t * g t + ((x u - 1) + 1) * g u := by ring
              _ = ∑ t ∈ Finset.univ.erase u, x t * g t + x u * g u := by rw [hsub1]
          have hy_mem : weightedDegree g y ∈ H := by
            rw [← hS.generates]; exact (mem_closure_iff_weightedDegree g).mpr ⟨y, rfl⟩
          by_cases hki : k = i
          · -- `u = 2i+1` pairs with `2j` (`j ≠ k`)
            apply (hK1_no_up_mix j k (hki ▸ hij.symm)).2
            refine ⟨weightedDegree g y + g ⟨2 * i.val, by omega⟩, H.add_mem hy_mem (g_mem hS _), ?_⟩
            dsimp [u] at hy; push_cast; omega
          · -- `u = 2k+1` pairs with `2i` (`i ≠ k`)
            apply (hK1_no_up_mix i k (Ne.symm hki)).2
            refine ⟨weightedDegree g y + g ⟨2 * j.val, by omega⟩, H.add_mem hy_mem (g_mem hS _), ?_⟩
            dsimp [u] at hy; push_cast; omega
        set p' := x 0 + (if i = 0 ∨ j = 0 then 1 else 0)
        set v' := x 2 + (if i = 1 ∨ j = 1 then 1 else 0)
        set s' := x 4 + (if i = 2 ∨ j = 2 then 1 else 0)
        have hSDN : p' * g 0 + v' * g 2 + s' * g 4 = h₁ + K * δ := by
          have h1 : x 1 = 0 := hx_odd_zero 0
          have h3 : x 3 = 0 := hx_odd_zero 1
          have h5 : x 5 = 0 := hx_odd_zero 2
          rw [weightedDegree_fin6] at hx
          simp only [h1, h3, h5, zero_mul, add_zero] at hx
          have hm_nat : m + g ⟨2 * i.val, by omega⟩ + g ⟨2 * j.val, by omega⟩ = h₁ + K * δ := by omega
          fin_cases i <;> fin_cases j <;> simp at hij
          · have hm' : m + g 0 + g 2 = h₁ + K * δ := hm_nat; simp [p', v', s']; linarith
          · have hm' : m + g 0 + g 4 = h₁ + K * δ := hm_nat; simp [p', v', s']; linarith
          · have hm' : m + g 2 + g 0 = h₁ + K * δ := hm_nat; simp [p', v', s']; linarith
          · have hm' : m + g 2 + g 4 = h₁ + K * δ := hm_nat; simp [p', v', s']; linarith
          · have hm' : m + g 4 + g 0 = h₁ + K * δ := hm_nat; simp [p', v', s']; linarith
          · have hm' : m + g 4 + g 2 = h₁ + K * δ := hm_nat; simp [p', v', s']; linarith
        have hax := (hAxis (by omega) hwalk).2 aK bK ξK ζK p' v' s' hrK_0 hrK_2 hSDN
        have hp'le : p' ≤ aK := hax.1
        have hs'le : s' ≤ ξK := hax.2.1
        have hv'le : v' ≤ cK := hax.2.2 cK dK hrK_1
        -- Derive `F ∈ H`!
        apply hS.symmetric.greatest_gap.1
        have hK0z : (aK : ℤ) * g 0 + (bK : ℤ) * g 1 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrK_0.2.2
        have hK1z : (cK : ℤ) * g 2 + (dK : ℤ) * g 3 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrK_1.2.2
        have hK2z : (ξK : ℤ) * g 4 + (ζK : ℤ) * g 5 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrK_2.2.2
        have hSDNz : (p' : ℤ) * g 0 + (v' : ℤ) * g 2 + (s' : ℤ) * g 4 = ((h₁ + K * δ : ℕ) : ℤ) := by exact_mod_cast hSDN
        have hKeq : ((h₁ + K * δ : ℕ) : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) + δ := by
          have : h₁ + (K - 1) * δ + δ = h₁ + K * δ := by
            calc h₁ + (K - 1) * δ + δ = h₁ + ((K - 1) + 1) * δ := by ring
              _ = h₁ + K * δ := by rw [Nat.sub_add_cancel (by omega)]
          exact_mod_cast this.symm
        have hhK_z : (hK : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hhK_eq
        rcases hcenter with hce | hce
        · refine ⟨(aK - p' + (K - 4)) * g 0 + (bK - 1 - (K - 4)) * g 1 + (cK - v') * g 2 +
              (dK - 1) * g 3 + (ξK - s') * g 4 + (ζK - 1) * g 5,
            linComb_mem hS _ _ _ _ _ _, ?_⟩
          have _hc0 : ((aK - p' : ℕ) : ℤ) = (aK : ℤ) - p' := by omega
          have _hc7 : ((K - 4 : ℕ) : ℤ) = (K : ℤ) - 4 := by omega
          have _hc1 : ((bK - 1 - (K - 4) : ℕ) : ℤ) = (bK : ℤ) - 1 - ((K : ℤ) - 4) := by omega
          have _hc2 : ((cK - v' : ℕ) : ℤ) = (cK : ℤ) - v' := by omega
          have _hc3 : ((dK - 1 : ℕ) : ℤ) = (dK : ℤ) - 1 := by omega
          have _hc4 : ((ξK - s' : ℕ) : ℤ) = (ξK : ℤ) - s' := by omega
          have _hc5 : ((ζK - 1 : ℕ) : ℤ) = (ζK : ℤ) - 1 := by omega
          have _hc6 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
          unfold Hstar at hce; rw [hhK_z] at hce; push_cast at hK0z hK1z hK2z hSDNz hce ⊢; simp only [_hc0, _hc7, _hc1, _hc2, _hc3, _hc4, _hc5]; simp only [_hc6] at hK0z hK1z hK2z hce; simp only [hs0, hs1', hs2] at hK0z hK1z hK2z hce ⊢; ring_nf at hK0z hK1z hK2z hSDNz hce ⊢; linarith only [hK0z, hK1z, hK2z, hSDNz, hce]
        · refine ⟨(aK - p' + (K - 3)) * g 0 + (bK - 1 - (K - 3)) * g 1 + (cK - v') * g 2 +
              (dK - 1) * g 3 + (ξK - s') * g 4 + (ζK - 1) * g 5,
            linComb_mem hS _ _ _ _ _ _, ?_⟩
          have _hc0 : ((aK - p' : ℕ) : ℤ) = (aK : ℤ) - p' := by omega
          have _hc7 : ((K - 3 : ℕ) : ℤ) = (K : ℤ) - 3 := by omega
          have _hc1 : ((bK - 1 - (K - 3) : ℕ) : ℤ) = (bK : ℤ) - 1 - ((K : ℤ) - 3) := by omega
          have _hc2 : ((cK - v' : ℕ) : ℤ) = (cK : ℤ) - v' := by omega
          have _hc3 : ((dK - 1 : ℕ) : ℤ) = (dK : ℤ) - 1 := by omega
          have _hc4 : ((ξK - s' : ℕ) : ℤ) = (ξK : ℤ) - s' := by omega
          have _hc5 : ((ζK - 1 : ℕ) : ℤ) = (ζK : ℤ) - 1 := by omega
          have _hc6 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
          unfold Hstar at hce; rw [hhK_z] at hce; push_cast at hK0z hK1z hK2z hSDNz hce ⊢; simp only [_hc0, _hc7, _hc1, _hc2, _hc3, _hc4, _hc5]; simp only [_hc6] at hK0z hK1z hK2z hce; simp only [hs0, hs1', hs2] at hK0z hK1z hK2z hce ⊢; ring_nf at hK0z hK1z hK2z hSDNz hce ⊢; linarith only [hK0z, hK1z, hK2z, hSDNz, hce]
      -- Branch 2: `h₀` has a pure-UP cross-edge
      · by_cases h0_ce : ∃ i j : Fin 3, i ≠ j ∧
            IntMem H ((h₁ : ℤ) - (δ : ℤ) - (g ⟨2 * i.val + 1, by omega⟩ : ℤ) - (g ⟨2 * j.val + 1, by omega⟩ : ℤ))
        · obtain ⟨i, j, hij, hm⟩ := h0_ce
          obtain ⟨m, hm_mem, hm_eq⟩ := hm
          obtain ⟨x, hx⟩ := mem_H_weightedDegree hS hm_mem
          have hx_even_zero (k : Fin 3) : x ⟨2 * k.val, by omega⟩ = 0 := by
            by_contra hne0
            have hvpos : 1 ≤ x ⟨2 * k.val, by omega⟩ := Nat.pos_of_ne_zero hne0
            let u : Fin 6 := ⟨2 * k.val, by omega⟩
            let y : Fin 6 → ℕ := fun t => if t = u then x t - 1 else x t
            have hy : weightedDegree g y + g u = m := by
              rw [← hx]
              have e1 : weightedDegree g x = ∑ t ∈ Finset.univ.erase u, x t * g t + x u * g u := by
                rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), add_comm]
              have e2 : weightedDegree g y = ∑ t ∈ Finset.univ.erase u, x t * g t + (x u - 1) * g u := by
                rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), add_comm]
                congr 1
                · apply Finset.sum_congr rfl; intro t ht; simp [y, Finset.ne_of_mem_erase ht]
                · simp [y]
              rw [e1, e2]
              have hsub1 := Nat.sub_add_cancel hvpos
              calc ∑ t ∈ Finset.univ.erase u, x t * g t + (x u - 1) * g u + g u
                  = ∑ t ∈ Finset.univ.erase u, x t * g t + ((x u - 1) + 1) * g u := by ring
                _ = ∑ t ∈ Finset.univ.erase u, x t * g t + x u * g u := by rw [hsub1]
            have hy_mem : weightedDegree g y ∈ H := by
              rw [← hS.generates]; exact (mem_closure_iff_weightedDegree g).mpr ⟨y, rfl⟩
            by_cases hki : k = i
            · apply (h0_no_dn_mix k j (hki ▸ hij)).2
              refine ⟨weightedDegree g y + g ⟨2 * i.val + 1, by omega⟩, H.add_mem hy_mem (g_mem hS _), ?_⟩
              dsimp [u] at hy; push_cast; omega
            · apply (h0_no_dn_mix k i hki).2
              refine ⟨weightedDegree g y + g ⟨2 * j.val + 1, by omega⟩, H.add_mem hy_mem (g_mem hS _), ?_⟩
              dsimp [u] at hy; push_cast; omega
          set p := x 1 + (if i = 0 ∨ j = 0 then 1 else 0)
          set v := x 3 + (if i = 1 ∨ j = 1 then 1 else 0)
          set s := x 5 + (if i = 2 ∨ j = 2 then 1 else 0)
          have hSUP : ((p * g 1 + v * g 3 + s * g 5 : ℕ) : ℤ) = (h₁ : ℤ) - (δ : ℤ) := by
            have h0 : x 0 = 0 := hx_even_zero 0
            have h2 : x 2 = 0 := hx_even_zero 1
            have h4 : x 4 = 0 := hx_even_zero 2
            rw [weightedDegree_fin6] at hx
            simp only [h0, h2, h4, zero_mul, zero_add] at hx
            have hx_z : (m : ℤ) = (x 1 : ℤ) * g 1 + (x 3 : ℤ) * g 3 + (x 5 : ℤ) * g 5 := by
              have : m = x 1 * g 1 + x 3 * g 3 + x 5 * g 5 := by linarith
              exact_mod_cast this
            fin_cases i <;> fin_cases j <;> simp at hij
            · have hm' : (m : ℤ) = (h₁ : ℤ) - δ - g 1 - g 3 := hm_eq; simp [p, v, s]; push_cast; linarith only [hx_z, hm']
            · have hm' : (m : ℤ) = (h₁ : ℤ) - δ - g 1 - g 5 := hm_eq; simp [p, v, s]; push_cast; linarith only [hx_z, hm']
            · have hm' : (m : ℤ) = (h₁ : ℤ) - δ - g 3 - g 1 := hm_eq; simp [p, v, s]; push_cast; linarith only [hx_z, hm']
            · have hm' : (m : ℤ) = (h₁ : ℤ) - δ - g 3 - g 5 := hm_eq; simp [p, v, s]; push_cast; linarith only [hx_z, hm']
            · have hm' : (m : ℤ) = (h₁ : ℤ) - δ - g 5 - g 1 := hm_eq; simp [p, v, s]; push_cast; linarith only [hx_z, hm']
            · have hm' : (m : ℤ) = (h₁ : ℤ) - δ - g 5 - g 3 := hm_eq; simp [p, v, s]; push_cast; linarith only [hx_z, hm']
          have hax := (hAxis (by omega) hwalk).1 a₁ b₁ ξ₁ ζ₁ p v s hr1_0 hr1_2 hSUP
          have hple : p ≤ b₁ := hax.1
          have hsle : s ≤ ζ₁ := hax.2.1
          have hvle : v ≤ d₁ := hax.2.2 c₁ d₁ hr1_1
          apply hS.symmetric.greatest_gap.1
          have h10z : (a₁ : ℤ) * g 0 + (b₁ : ℤ) * g 1 = (h₁ : ℤ) := by exact_mod_cast hr1_0.2.2
          have h11z : (c₁ : ℤ) * g 2 + (d₁ : ℤ) * g 3 = (h₁ : ℤ) := by exact_mod_cast hr1_1.2.2
          have h12z : (ξ₁ : ℤ) * g 4 + (ζ₁ : ℤ) * g 5 = (h₁ : ℤ) := by exact_mod_cast hr1_2.2.2
          have hhK_z : (hK : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hhK_eq
          rcases hcenter with hce | hce
          · refine ⟨(a₁ - 1 - (K - 3)) * g 0 + (b₁ - p + (K - 3)) * g 1 + (c₁ - 1) * g 2 +
                (d₁ - v) * g 3 + (ξ₁ - 1) * g 4 + (ζ₁ - s) * g 5,
              linComb_mem hS _ _ _ _ _ _, ?_⟩
            have _hc0 : ((a₁ - 1 - (K - 3) : ℕ) : ℤ) = (a₁ : ℤ) - 1 - ((K : ℤ) - 3) := by omega
            have _hc1 : ((b₁ - p : ℕ) : ℤ) = (b₁ : ℤ) - p := by omega
            have _hc7 : ((K - 3 : ℕ) : ℤ) = (K : ℤ) - 3 := by omega
            have _hc2 : ((c₁ - 1 : ℕ) : ℤ) = (c₁ : ℤ) - 1 := by omega
            have _hc3 : ((d₁ - v : ℕ) : ℤ) = (d₁ : ℤ) - v := by omega
            have _hc4 : ((ξ₁ - 1 : ℕ) : ℤ) = (ξ₁ : ℤ) - 1 := by omega
            have _hc5 : ((ζ₁ - s : ℕ) : ℤ) = (ζ₁ : ℤ) - s := by omega
            have _hc6 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
            unfold Hstar at hce; rw [hhK_z] at hce; push_cast at hSUP hce ⊢; simp only [_hc0, _hc1, _hc7, _hc2, _hc3, _hc4, _hc5]; simp only [_hc6] at hce; simp only [hs0, hs1', hs2] at h10z h11z h12z hSUP hce ⊢; ring_nf at h10z h11z h12z hSUP hce ⊢; linarith only [h10z, h11z, h12z, hSUP, hce]
          · refine ⟨(a₁ - 1 - (K - 4)) * g 0 + (b₁ - p + (K - 4)) * g 1 + (c₁ - 1) * g 2 +
                (d₁ - v) * g 3 + (ξ₁ - 1) * g 4 + (ζ₁ - s) * g 5,
              linComb_mem hS _ _ _ _ _ _, ?_⟩
            have _hc0 : ((a₁ - 1 - (K - 4) : ℕ) : ℤ) = (a₁ : ℤ) - 1 - ((K : ℤ) - 4) := by omega
            have _hc1 : ((b₁ - p : ℕ) : ℤ) = (b₁ : ℤ) - p := by omega
            have _hc7 : ((K - 4 : ℕ) : ℤ) = (K : ℤ) - 4 := by omega
            have _hc2 : ((c₁ - 1 : ℕ) : ℤ) = (c₁ : ℤ) - 1 := by omega
            have _hc3 : ((d₁ - v : ℕ) : ℤ) = (d₁ : ℤ) - v := by omega
            have _hc4 : ((ξ₁ - 1 : ℕ) : ℤ) = (ξ₁ : ℤ) - 1 := by omega
            have _hc5 : ((ζ₁ - s : ℕ) : ℤ) = (ζ₁ : ℤ) - s := by omega
            have _hc6 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
            unfold Hstar at hce; rw [hhK_z] at hce; push_cast at hSUP hce ⊢; simp only [_hc0, _hc1, _hc7, _hc2, _hc3, _hc4, _hc5]; simp only [_hc6] at hce; simp only [hs0, hs1', hs2] at h10z h11z h12z hSUP hce ⊢; ring_nf at h10z h11z h12z hSUP hce ⊢; linarith only [h10z, h11z, h12z, hSUP, hce]
        -- Branch 3: Neither `h₀` nor `h_{K+1}` has ANY cross-edge (`BB`)!
        · push Not at hK1_ce h0_ce
          have h0_no_cross : ∀ i j : Fin 3, i ≠ j → ∀ u ∈ matchedPair i, ∀ v ∈ matchedPair j,
              ¬ IntMem H ((h₁ : ℤ) - (δ : ℤ) - (g u : ℤ) - (g v : ℤ)) := by
            intro i j hij u hu v hv
            simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact (h0_no_dn_mix i j hij).1
            · exact (h0_no_dn_mix i j hij).2
            · convert (h0_no_dn_mix j i hij.symm).2 using 1; ring
            · exact h0_ce i j hij
          have hK1_no_cross : ∀ i j : Fin 3, i ≠ j → ∀ u ∈ matchedPair i, ∀ v ∈ matchedPair j,
              ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - (g u : ℤ) - (g v : ℤ)) := by
            intro i j hij u hu v hv
            simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact hK1_ce i j hij
            · exact (hK1_no_up_mix i j hij).2
            · convert (hK1_no_up_mix j i hij.symm).2 using 1; ring
            · exact (hK1_no_up_mix i j hij).1
          -- Maximality forces at least one of `aK, cK, ξK` to be `1`, and at least one of `b₁, d₁, ζ₁` to be `1`!
          have htop_bd : aK = 1 ∨ cK = 1 ∨ ξK = 1 := by
            by_contra hge2
            push Not at hge2
            have haK2 : 2 ≤ aK := by omega
            have hcK2 : 2 ≤ cK := by omega
            have hξK2 : 2 ≤ ξK := by omega
            have hK1_mem : h₁ + K * δ ∈ B123 g := by
              have hKeq : ((h₁ + K * δ : ℕ) : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) + δ := by
                have : h₁ + (K - 1) * δ + δ = h₁ + K * δ := by
                  calc h₁ + (K - 1) * δ + δ = h₁ + ((K - 1) + 1) * δ := by ring
                    _ = h₁ + K * δ := by rw [Nat.sub_add_cancel (by omega)]
                exact_mod_cast this.symm
              have hK0z : (aK : ℤ) * g 0 + (bK : ℤ) * g 1 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrK_0.2.2
              have hK1z : (cK : ℤ) * g 2 + (dK : ℤ) * g 3 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrK_1.2.2
              have hK2z : (ξK : ℤ) * g 4 + (ζK : ℤ) * g 5 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrK_2.2.2
              have hintra : ∀ i : Fin 3, IntMem H (((h₁ + K * δ : ℕ) : ℤ) -
                  (g ⟨2 * i.val, by omega⟩ : ℤ) - (g ⟨2 * i.val + 1, by omega⟩ : ℤ)) := by
                intro i; fin_cases i
                · refine ⟨(aK - 2) * g 0 + bK * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
                  have _hc0 : ((aK - 2 : ℕ) : ℤ) = (aK : ℤ) - 2 := by omega
                  change (((aK - 2) * g 0 + bK * g 1 : ℕ) : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) - g 0 - g 1
                  rw [hKeq, ← hK0z]; push_cast; rw [_hc0, hs0]; ring
                · refine ⟨(cK - 2) * g 2 + dK * g 3, pair_lin_mem hS 2 3 _ _, ?_⟩
                  have _hc0 : ((cK - 2 : ℕ) : ℤ) = (cK : ℤ) - 2 := by omega
                  change (((cK - 2) * g 2 + dK * g 3 : ℕ) : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) - g 2 - g 3
                  rw [hKeq, ← hK1z]; push_cast; rw [_hc0, hs1']; ring
                · refine ⟨(ξK - 2) * g 4 + ζK * g 5, pair_lin_mem hS 4 5 _ _, ?_⟩
                  have _hc0 : ((ξK - 2 : ℕ) : ℤ) = (ξK : ℤ) - 2 := by omega
                  change (((ξK - 2) * g 4 + ζK * g 5 : ℕ) : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) - g 4 - g 5
                  rw [hKeq, ← hK2z]; push_cast; rw [_hc0, hs2]; ring
              have hvert : ∀ u : Fin 6, IntMem H (((h₁ + K * δ : ℕ) : ℤ) - (g u : ℤ)) := by
                intro u; fin_cases u
                · change IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 0)
                  have h01 : IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 0 - g 1) := hintra 0
                  convert intMem_add h01 (intMem_of_nat (g_mem hS 1)) using 1; ring
                · change IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 1)
                  have h01 : IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 0 - g 1) := hintra 0
                  convert intMem_add h01 (intMem_of_nat (g_mem hS 0)) using 1; ring
                · change IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 2)
                  have h23 : IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 2 - g 3) := hintra 1
                  convert intMem_add h23 (intMem_of_nat (g_mem hS 3)) using 1; ring
                · change IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 3)
                  have h23 : IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 2 - g 3) := hintra 1
                  convert intMem_add h23 (intMem_of_nat (g_mem hS 2)) using 1; ring
                · change IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 4)
                  have h45 : IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 4 - g 5) := hintra 2
                  convert intMem_add h45 (intMem_of_nat (g_mem hS 5)) using 1; ring
                · change IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 5)
                  have h45 : IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 4 - g 5) := hintra 2
                  convert intMem_add h45 (intMem_of_nat (g_mem hS 4)) using 1; ring
              exact mem_B123_of_edges hS hvert hintra hK1_no_cross
            have hle := hmax (h₁ + K * δ) hK1_mem
            rw [hhK_eq] at hle
            have hstepK : (K - 1) * δ + δ = K * δ := by
              calc (K - 1) * δ + δ = ((K - 1) + 1) * δ := by ring
                _ = K * δ := by rw [Nat.sub_add_cancel hK_ge1]
            omega
          have hbot_bd : b₁ = 1 ∨ d₁ = 1 ∨ ζ₁ = 1 := by
            by_contra hge2
            push Not at hge2
            have hb1_2 : 2 ≤ b₁ := by omega
            have hd1_2 : 2 ≤ d₁ := by omega
            have hζ1_2 : 2 ≤ ζ₁ := by omega
            have hδ_le_h1 : δ ≤ h₁ := by
              have h0 : a₁ * g 0 + b₁ * g 1 = h₁ := hr1_0.2.2
              have hstep := g_step0 hS
              have : g 1 ≤ b₁ * g 1 := Nat.le_mul_of_pos_left _ (by omega)
              omega
            have h0_mem : h₁ - δ ∈ B123 g := by
              have h0z : ((h₁ - δ : ℕ) : ℤ) = (h₁ : ℤ) - δ := by omega
              have h10z : (a₁ : ℤ) * g 0 + (b₁ : ℤ) * g 1 = (h₁ : ℤ) := by exact_mod_cast hr1_0.2.2
              have h11z : (c₁ : ℤ) * g 2 + (d₁ : ℤ) * g 3 = (h₁ : ℤ) := by exact_mod_cast hr1_1.2.2
              have h12z : (ξ₁ : ℤ) * g 4 + (ζ₁ : ℤ) * g 5 = (h₁ : ℤ) := by exact_mod_cast hr1_2.2.2
              have hintra : ∀ i : Fin 3, IntMem H (((h₁ - δ : ℕ) : ℤ) -
                  (g ⟨2 * i.val, by omega⟩ : ℤ) - (g ⟨2 * i.val + 1, by omega⟩ : ℤ)) := by
                intro i; fin_cases i
                · refine ⟨a₁ * g 0 + (b₁ - 2) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
                  have _hc0 : ((b₁ - 2 : ℕ) : ℤ) = (b₁ : ℤ) - 2 := by omega
                  change ((a₁ * g 0 + (b₁ - 2) * g 1 : ℕ) : ℤ) = ((h₁ - δ : ℕ) : ℤ) - g 0 - g 1
                  push_cast; rw [_hc0, h0z, ← h10z, hs0]; ring
                · refine ⟨c₁ * g 2 + (d₁ - 2) * g 3, pair_lin_mem hS 2 3 _ _, ?_⟩
                  have _hc0 : ((d₁ - 2 : ℕ) : ℤ) = (d₁ : ℤ) - 2 := by omega
                  change ((c₁ * g 2 + (d₁ - 2) * g 3 : ℕ) : ℤ) = ((h₁ - δ : ℕ) : ℤ) - g 2 - g 3
                  push_cast; rw [_hc0, h0z, ← h11z, hs1']; ring
                · refine ⟨ξ₁ * g 4 + (ζ₁ - 2) * g 5, pair_lin_mem hS 4 5 _ _, ?_⟩
                  have _hc0 : ((ζ₁ - 2 : ℕ) : ℤ) = (ζ₁ : ℤ) - 2 := by omega
                  change ((ξ₁ * g 4 + (ζ₁ - 2) * g 5 : ℕ) : ℤ) = ((h₁ - δ : ℕ) : ℤ) - g 4 - g 5
                  push_cast; rw [_hc0, h0z, ← h12z, hs2]; ring
              have hvert : ∀ u : Fin 6, IntMem H (((h₁ - δ : ℕ) : ℤ) - (g u : ℤ)) := by
                intro u; fin_cases u
                · change IntMem H (((h₁ - δ : ℕ) : ℤ) - g 0)
                  have h01 : IntMem H (((h₁ - δ : ℕ) : ℤ) - g 0 - g 1) := hintra 0
                  convert intMem_add h01 (intMem_of_nat (g_mem hS 1)) using 1; ring
                · change IntMem H (((h₁ - δ : ℕ) : ℤ) - g 1)
                  have h01 : IntMem H (((h₁ - δ : ℕ) : ℤ) - g 0 - g 1) := hintra 0
                  convert intMem_add h01 (intMem_of_nat (g_mem hS 0)) using 1; ring
                · change IntMem H (((h₁ - δ : ℕ) : ℤ) - g 2)
                  have h23 : IntMem H (((h₁ - δ : ℕ) : ℤ) - g 2 - g 3) := hintra 1
                  convert intMem_add h23 (intMem_of_nat (g_mem hS 3)) using 1; ring
                · change IntMem H (((h₁ - δ : ℕ) : ℤ) - g 3)
                  have h23 : IntMem H (((h₁ - δ : ℕ) : ℤ) - g 2 - g 3) := hintra 1
                  convert intMem_add h23 (intMem_of_nat (g_mem hS 2)) using 1; ring
                · change IntMem H (((h₁ - δ : ℕ) : ℤ) - g 4)
                  have h45 : IntMem H (((h₁ - δ : ℕ) : ℤ) - g 4 - g 5) := hintra 2
                  convert intMem_add h45 (intMem_of_nat (g_mem hS 5)) using 1; ring
                · change IntMem H (((h₁ - δ : ℕ) : ℤ) - g 5)
                  have h45 : IntMem H (((h₁ - δ : ℕ) : ℤ) - g 4 - g 5) := hintra 2
                  convert intMem_add h45 (intMem_of_nat (g_mem hS 4)) using 1; ring
              apply mem_B123_of_edges hS hvert hintra
              intro i j hij u hu v hv; rw [h0z]; exact h0_no_cross i j hij u hu v hv
            have hle := hmin (h₁ - δ) h0_mem
            omega
          have hfin3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
          -- Helper to apply `B123_BB_top_contra` under any pair permutation `σ`
          have run_top (σ : Equiv.Perm (Fin 3))
              (hξ_eq : (match σ 2 with | 0 => aK | 1 => cK | 2 => ξK) = 1)
              (ha_ge : 2 ≤ (match σ 0 with | 0 => aK | 1 => cK | 2 => ξK)) : False := by
            let g' := g ∘ symPerm σ false
            have hS' := sixConstantStep_perm hS σ
            have hwalk' : IsContiguousWalk (B123 g') δ h₁ K :=
              ⟨hwalk.1, fun r hr => mem_B123_perm hS σ (hwalk.2 r hr)⟩
            have hHstar' : Hstar g' F h₁ = Hstar g F h₁ := by
              have hsum : (∑ t : Fin 3, (g' ⟨2 * t.val, by omega⟩ : ℤ)) =
                  ∑ t : Fin 3, (g ⟨2 * t.val, by omega⟩ : ℤ) := by
                have hpt (t : Fin 3) : g' ⟨2 * t.val, by omega⟩ = g ⟨2 * (σ t).val, by omega⟩ := by
                  have ht : symPerm σ false ⟨2 * t.val, by omega⟩ = ⟨2 * (σ t).val, by omega⟩ := by
                    fin_cases t <;> simp [symPerm]
                  simp [g', ht]
                simp_rw [hpt]
                exact Equiv.sum_comp σ (fun t : Fin 3 => (g ⟨2 * t.val, by omega⟩ : ℤ))
              simp only [Fin.sum_univ_three] at hsum
              change (g' 0 : ℤ) + g' 2 + g' 4 = g 0 + g 2 + g 4 at hsum
              have hs2' : (g' 5 : ℤ) = (g' 4 : ℤ) + δ := by exact_mod_cast g_step2 hS'
              unfold Hstar; linarith only [hsum, hs2, hs2']
            have hnc0' : ∀ i j : Fin 3, i ≠ j → ∀ u ∈ matchedPair i, ∀ v ∈ matchedPair j,
                ¬ IntMem H ((h₁ : ℤ) - (δ : ℤ) - (g' u : ℤ) - (g' v : ℤ)) := by
              intro i j hij u hu v hv
              have hu' : symPerm σ false u ∈ matchedPair (σ i) := by
                simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
                rcases hu with rfl | rfl
                · left; fin_cases i <;> simp [symPerm]
                · right; fin_cases i <;> simp [symPerm]
              have hv' : symPerm σ false v ∈ matchedPair (σ j) := by
                simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
                rcases hv with rfl | rfl
                · left; fin_cases j <;> simp [symPerm]
                · right; fin_cases j <;> simp [symPerm]
              exact h0_no_cross (σ i) (σ j) (fun hEq => hij (σ.injective hEq)) _ hu' _ hv'
            have hncK1' : ∀ i j : Fin 3, i ≠ j → ∀ u ∈ matchedPair i, ∀ v ∈ matchedPair j,
                ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - (g' u : ℤ) - (g' v : ℤ)) := by
              intro i j hij u hu v hv
              have hu' : symPerm σ false u ∈ matchedPair (σ i) := by
                simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
                rcases hu with rfl | rfl
                · left; fin_cases i <;> simp [symPerm]
                · right; fin_cases i <;> simp [symPerm]
              have hv' : symPerm σ false v ∈ matchedPair (σ j) := by
                simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
                rcases hv with rfl | rfl
                · left; fin_cases j <;> simp [symPerm]
                · right; fin_cases j <;> simp [symPerm]
              exact hK1_no_cross (σ i) (σ j) (fun hEq => hij (σ.injective hEq)) _ hu' _ hv'
            have hrep_pull (idx : Fin 3) {p q : ℕ}
                (hr : IsUnwrappedRep6 g (σ idx) (h₁ + (K - 1) * δ) p q) :
                IsUnwrappedRep6 g' idx (h₁ + (K - 1) * δ) p q := by
              have e0 : symPerm σ false ⟨2 * idx.val, by omega⟩ = ⟨2 * (σ idx).val, by omega⟩ := by
                fin_cases idx <;> simp [symPerm]
              have e1 : symPerm σ false ⟨2 * idx.val + 1, by omega⟩ = ⟨2 * (σ idx).val + 1, by omega⟩ := by
                fin_cases idx <;> simp [symPerm]
              refine ⟨?_, ?_, ?_⟩
              · simpa [cLo6, cLo, pairGcd, g', e0, e1] using hr.1
              · simpa [cHi6, cHi, pairGcd, g', e0, e1] using hr.2.1
              · simpa [g', e0, e1] using hr.2.2
            have hr0' : ∃ p q, p = (match σ 0 with | 0 => aK | 1 => cK | 2 => ξK) ∧
                IsUnwrappedRep6 g' 0 (h₁ + (K - 1) * δ) p q := by
              rcases hfin3 (σ 0) with h0 | h0 | h0
              · exact ⟨aK, bK, by rw [h0], hrep_pull 0 (h0.symm ▸ hrK_0)⟩
              · exact ⟨cK, dK, by rw [h0], hrep_pull 0 (h0.symm ▸ hrK_1)⟩
              · exact ⟨ξK, ζK, by rw [h0], hrep_pull 0 (h0.symm ▸ hrK_2)⟩
            have hr2' : ∃ p q, p = (match σ 2 with | 0 => aK | 1 => cK | 2 => ξK) ∧
                IsUnwrappedRep6 g' 2 (h₁ + (K - 1) * δ) p q := by
              rcases hfin3 (σ 2) with h2 | h2 | h2
              · exact ⟨aK, bK, by rw [h2], hrep_pull 2 (h2.symm ▸ hrK_0)⟩
              · exact ⟨cK, dK, by rw [h2], hrep_pull 2 (h2.symm ▸ hrK_1)⟩
              · exact ⟨ξK, ζK, by rw [h2], hrep_pull 2 (h2.symm ▸ hrK_2)⟩
            obtain ⟨p0, q0, hp0, hrr0⟩ := hr0'
            obtain ⟨p2, q2, hp2, hrr2⟩ := hr2'
            exact B123_BB_top_contra hS' hNowrap (by omega) hwalk' hrr0 hrr2
              (hp2.trans hξ_eq) (hp0 ▸ ha_ge)
              (by rw [hHstar', ← hhK_eq]; exact hcenter) hnc0' hncK1'
          have run_bot (σ : Equiv.Perm (Fin 3))
              (hζ_eq : (match σ 2 with | 0 => b₁ | 1 => d₁ | 2 => ζ₁) = 1)
              (hb_ge : 2 ≤ (match σ 0 with | 0 => b₁ | 1 => d₁ | 2 => ζ₁)) : False := by
            let g' := g ∘ symPerm σ false
            have hS' := sixConstantStep_perm hS σ
            have hwalk' : IsContiguousWalk (B123 g') δ h₁ K :=
              ⟨hwalk.1, fun r hr => mem_B123_perm hS σ (hwalk.2 r hr)⟩
            have hHstar' : Hstar g' F h₁ = Hstar g F h₁ := by
              have hsum : (∑ t : Fin 3, (g' ⟨2 * t.val, by omega⟩ : ℤ)) =
                  ∑ t : Fin 3, (g ⟨2 * t.val, by omega⟩ : ℤ) := by
                have hpt (t : Fin 3) : g' ⟨2 * t.val, by omega⟩ = g ⟨2 * (σ t).val, by omega⟩ := by
                  have ht : symPerm σ false ⟨2 * t.val, by omega⟩ = ⟨2 * (σ t).val, by omega⟩ := by
                    fin_cases t <;> simp [symPerm]
                  simp [g', ht]
                simp_rw [hpt]
                exact Equiv.sum_comp σ (fun t : Fin 3 => (g ⟨2 * t.val, by omega⟩ : ℤ))
              simp only [Fin.sum_univ_three] at hsum
              change (g' 0 : ℤ) + g' 2 + g' 4 = g 0 + g 2 + g 4 at hsum
              have hs2' : (g' 5 : ℤ) = (g' 4 : ℤ) + δ := by exact_mod_cast g_step2 hS'
              unfold Hstar; linarith only [hsum, hs2, hs2']
            have hnc0' : ∀ i j : Fin 3, i ≠ j → ∀ u ∈ matchedPair i, ∀ v ∈ matchedPair j,
                ¬ IntMem H ((h₁ : ℤ) - (δ : ℤ) - (g' u : ℤ) - (g' v : ℤ)) := by
              intro i j hij u hu v hv
              have hu' : symPerm σ false u ∈ matchedPair (σ i) := by
                simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
                rcases hu with rfl | rfl
                · left; fin_cases i <;> simp [symPerm]
                · right; fin_cases i <;> simp [symPerm]
              have hv' : symPerm σ false v ∈ matchedPair (σ j) := by
                simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
                rcases hv with rfl | rfl
                · left; fin_cases j <;> simp [symPerm]
                · right; fin_cases j <;> simp [symPerm]
              exact h0_no_cross (σ i) (σ j) (fun hEq => hij (σ.injective hEq)) _ hu' _ hv'
            have hncK1' : ∀ i j : Fin 3, i ≠ j → ∀ u ∈ matchedPair i, ∀ v ∈ matchedPair j,
                ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - (g' u : ℤ) - (g' v : ℤ)) := by
              intro i j hij u hu v hv
              have hu' : symPerm σ false u ∈ matchedPair (σ i) := by
                simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
                rcases hu with rfl | rfl
                · left; fin_cases i <;> simp [symPerm]
                · right; fin_cases i <;> simp [symPerm]
              have hv' : symPerm σ false v ∈ matchedPair (σ j) := by
                simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
                rcases hv with rfl | rfl
                · left; fin_cases j <;> simp [symPerm]
                · right; fin_cases j <;> simp [symPerm]
              exact hK1_no_cross (σ i) (σ j) (fun hEq => hij (σ.injective hEq)) _ hu' _ hv'
            have hrep_pull (idx : Fin 3) {p q : ℕ}
                (hr : IsUnwrappedRep6 g (σ idx) h₁ p q) :
                IsUnwrappedRep6 g' idx h₁ p q := by
              have e0 : symPerm σ false ⟨2 * idx.val, by omega⟩ = ⟨2 * (σ idx).val, by omega⟩ := by
                fin_cases idx <;> simp [symPerm]
              have e1 : symPerm σ false ⟨2 * idx.val + 1, by omega⟩ = ⟨2 * (σ idx).val + 1, by omega⟩ := by
                fin_cases idx <;> simp [symPerm]
              refine ⟨?_, ?_, ?_⟩
              · simpa [cLo6, cLo, pairGcd, g', e0, e1] using hr.1
              · simpa [cHi6, cHi, pairGcd, g', e0, e1] using hr.2.1
              · simpa [g', e0, e1] using hr.2.2
            have hr0' : ∃ p q, q = (match σ 0 with | 0 => b₁ | 1 => d₁ | 2 => ζ₁) ∧
                IsUnwrappedRep6 g' 0 h₁ p q := by
              rcases hfin3 (σ 0) with h0 | h0 | h0
              · exact ⟨a₁, b₁, by rw [h0], hrep_pull 0 (h0.symm ▸ hr1_0)⟩
              · exact ⟨c₁, d₁, by rw [h0], hrep_pull 0 (h0.symm ▸ hr1_1)⟩
              · exact ⟨ξ₁, ζ₁, by rw [h0], hrep_pull 0 (h0.symm ▸ hr1_2)⟩
            have hr2' : ∃ p q, q = (match σ 2 with | 0 => b₁ | 1 => d₁ | 2 => ζ₁) ∧
                IsUnwrappedRep6 g' 2 h₁ p q := by
              rcases hfin3 (σ 2) with h2 | h2 | h2
              · exact ⟨a₁, b₁, by rw [h2], hrep_pull 2 (h2.symm ▸ hr1_0)⟩
              · exact ⟨c₁, d₁, by rw [h2], hrep_pull 2 (h2.symm ▸ hr1_1)⟩
              · exact ⟨ξ₁, ζ₁, by rw [h2], hrep_pull 2 (h2.symm ▸ hr1_2)⟩
            obtain ⟨p0, q0, hq0, hrr0⟩ := hr0'
            obtain ⟨p2, q2, hq2, hrr2⟩ := hr2'
            exact B123_BB_bot_contra hS' hNowrap (by omega) hwalk' hrr0 hrr2
              (hq2.trans hζ_eq) (hq0 ▸ hb_ge)
              (by rw [hHstar', ← hhK_eq]; exact hcenter) hnc0' hncK1'
          -- Now case-split on whether all top or all bottom equal 1!
          by_cases htop_all : aK = 1 ∧ cK = 1 ∧ ξK = 1
          · by_cases hbot_all : b₁ = 1 ∧ d₁ = 1 ∧ ζ₁ = 1
            · -- All six equal `1`: `(K+1) g₀ = (K+1) g₂`, contradicting `hS.injective`!
              have e0 := hr1_0.2.2
              have e1 := hr1_1.2.2
              have ha1_eq : a₁ = K := by omega
              have hc1_eq : c₁ = K := by omega
              rw [ha1_eq, hbot_all.1] at e0
              rw [hc1_eq, hbot_all.2.1] at e1
              have hs0n := g_step0 hS; have hs1n := g_step1 hS
              have hmul : (K + 1) * g 0 = (K + 1) * g 2 := by
                have h0' : (K + 1) * g 0 + δ = h₁ := by
                  have : K * g 0 + 1 * (g 0 + δ) = h₁ := by rwa [← hs0n]
                  linarith only [this]
                have h1' : (K + 1) * g 2 + δ = h₁ := by
                  have : K * g 2 + 1 * (g 2 + δ) = h₁ := by rwa [← hs1n]
                  linarith only [this]
                omega
              have hg02 : g 0 = g 2 := Nat.eq_of_mul_eq_mul_left (by omega) hmul
              have := hS.injective hg02
              simp at this
            · rcases hbot_bd with hb1' | hd1' | hζ1'
              · by_cases hd2 : 2 ≤ d₁
                · exact run_bot (Equiv.swap 0 2 * Equiv.swap 0 1)
                    (by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; exact hb1')
                    (by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; exact hd2)
                · have hζ2 : 2 ≤ ζ₁ := by omega
                  exact run_bot (Equiv.swap 0 2)
                    (by simp; exact hb1')
                    (by simp; exact hζ2)
              · by_cases hb2 : 2 ≤ b₁
                · exact run_bot (Equiv.swap 1 2)
                    (by simp; exact hd1')
                    (by simp [Equiv.swap_apply_def]; exact hb2)
                · have hζ2 : 2 ≤ ζ₁ := by omega
                  exact run_bot (Equiv.swap 0 2 * Equiv.swap 1 2)
                    (by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; exact hd1')
                    (by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; exact hζ2)
              · by_cases hb2 : 2 ≤ b₁
                · exact run_bot (Equiv.refl _) (by simp; exact hζ1') (by simp; exact hb2)
                · have hd2 : 2 ≤ d₁ := by omega
                  exact run_bot (Equiv.swap 0 1)
                    (by simp [Equiv.swap_apply_def]; exact hζ1')
                    (by simp; exact hd2)
          · rcases htop_bd with haK' | hcK' | hξK'
            · by_cases hc2 : 2 ≤ cK
              · exact run_top (Equiv.swap 0 2 * Equiv.swap 0 1)
                  (by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; exact haK')
                  (by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; exact hc2)
              · have hξ2 : 2 ≤ ξK := by omega
                exact run_top (Equiv.swap 0 2)
                  (by simp; exact haK')
                  (by simp; exact hξ2)
            · by_cases ha2 : 2 ≤ aK
              · exact run_top (Equiv.swap 1 2)
                  (by simp; exact hcK')
                  (by simp [Equiv.swap_apply_def]; exact ha2)
              · have hξ2 : 2 ≤ ξK := by omega
                exact run_top (Equiv.swap 0 2 * Equiv.swap 1 2)
                  (by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; exact hcK')
                  (by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; exact hξ2)
            · by_cases ha2 : 2 ≤ aK
              · exact run_top (Equiv.refl _) (by simp; exact hξK') (by simp; exact ha2)
              · have hc2 : 2 ≤ cK := by omega
                exact run_top (Equiv.swap 0 1)
                  (by simp [Equiv.swap_apply_def]; exact hξK')
                  (by simp; exact hc2)
    -- Finally compute `M3 g = (B123 g).ncard = K ≤ 3`!
    have hM3_eq : M3 g = K := by
      unfold M3
      rw [hset_eq]
      have himg : {h : ℕ | ∃ r < K, h = h₁ + r * δ} = (fun r => h₁ + r * δ) '' (Set.Iio K) := by
        ext h; simp [eq_comm]
      rw [himg, Set.ncard_image_of_injective _ (fun r₁ r₂ hEq => by nlinarith only [hEq, hδ_pos])]
      simpa using (Set.ncard_eq_toFinset_card' (Set.Iio K)).trans (by simp)
    refine ⟨by omega, fun _ => ⟨h₁, K, hK_ge1, hK_le3, hM3_eq, hset_eq, ?_⟩⟩
    rwa [← hhK_eq]
  · -- Empty case: `B123 g = ∅`, so `M3 g = 0 ≤ 3`
    have hempty : B123 g = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨?_, fun h => (hne h).elim⟩
    simp [M3, hempty]

/-- Section 5 opening: every `h ∈ B123 g` has unique unwrapped representations on all
three matched pairs, with all six coefficients at least 1. -/
theorem B123_unique_unwrapped_reps {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (hNowrap : Nowrap6Hyp) {h : ℕ} (hh : h ∈ B123 g) (i : Fin 3) :
    ∃! p : ℕ × ℕ, IsUnwrappedRep6 g i h p.1 p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 := by
  obtain ⟨a, b, ha, hb, hr⟩ := B123_unwrapped_reps hS hNowrap hh i
  refine ⟨(a, b), ⟨hr, ha, hb⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨hr', _, _⟩
  obtain ⟨rfl, rfl⟩ := unwrapped_unique hS i hr' hr
  rfl

end BresinskyB.Proofs.Sec5
