/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import BresinskyB.Proofs.Sec3_Orbits
public import BresinskyB.Proofs.Sec2_BoxDual
import all Bresinsky.GeneratorGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 2): Unified six-slot collapse, remaining three non-matched orbits, and Theorem 1.1(1)

Proves:
- Proposition 3.2: combined contribution to `ρ(H)` from the seven four-sum-witness orbits is `≤ 6`;
- Proposition 3.3: every slot in `{0, 2} | {1, 5}` has `≤ 2` elements (`≤ 12` total), and each
  combined matched-pair/excluded-generator slot `{0, 1} | {2, 4}` ∪ `{0, 1} | {2, 3, 4}` has `≤ 2`
  elements (`≤ 24` total);
- Theorem 1.1(1): total non-matched + special four-sum contribution to `ρ(H)` is `≤ 60`.
-/

@[expose] public section

namespace BresinskyB.Proofs

open Bresinsky BresinskyB

/-! ### Shared representation and Rosales helpers -/

/-- If `x ∈ H` excludes every generator outside a two-element set `{u, v}`, then
`x = a * g u + b * g v` for some `a, b : ℕ`. -/
theorem rep_two_gens_of_excludes {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {x : ℕ} (hx : x ∈ H) {u v : Fin 6}
    (hexcl : ∀ k : Fin 6, k ≠ u → k ≠ v → ¬ IntMem H ((x : ℤ) - g k)) :
    ∃ a b : ℕ, x = a * g u + b * g v := by
  have hxcl : x ∈ AddSubmonoid.closure (Set.range g) := by rwa [hS.generates]
  obtain ⟨c, hc⟩ := (mem_closure_iff_weightedDegree g).mp hxcl
  have hc0 : ∀ k : Fin 6, k ≠ u → k ≠ v → c k = 0 := by
    intro k hku hkv
    by_contra hne
    have hpos : 1 ≤ c k := by omega
    have hle : g k ≤ x := by
      calc g k ≤ c k * g k := Nat.le_mul_of_pos_left (g k) hpos
        _ ≤ weightedDegree g c :=
            Finset.single_le_sum (f := fun j => c j * g j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        _ = x := hc
    let c' : Fin 6 → ℕ := fun j => if j = k then c j - 1 else c j
    have hdeg : weightedDegree g c' + g k = weightedDegree g c := by
      unfold weightedDegree
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hsum : ∑ j ∈ Finset.univ.erase k, c' j * g j =
          ∑ j ∈ Finset.univ.erase k, c j * g j :=
        Finset.sum_congr rfl fun j hj => by simp [c', (Finset.mem_erase.mp hj).1]
      rw [hsum]; simp only [c', ↓reduceIte]
      have : (c k - 1) * g k + g k = c k * g k := by
        cases hck : c k with | zero => omega | succ n => simp [Nat.succ_mul]
      omega
    have hmem : x - g k ∈ H := by
      have : x - g k = weightedDegree g c' := by omega
      rw [this, ← hS.generates]
      exact (mem_closure_iff_weightedDegree g).mpr ⟨c', rfl⟩
    exact hexcl k hku hkv ⟨x - g k, hmem, by omega⟩
  by_cases huv : u = v
  · subst huv
    refine ⟨c u, 0, ?_⟩
    rw [← hc]; unfold weightedDegree
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have h0 : ∑ j ∈ Finset.univ.erase u, c j * g j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hc0 j (Finset.mem_erase.mp hj).1 (Finset.mem_erase.mp hj).1, zero_mul]
    omega
  · refine ⟨c u, c v, ?_⟩
    rw [← hc]; unfold weightedDegree
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have hv_in : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
    rw [← Finset.add_sum_erase _ _ hv_in]
    have h0 : ∑ j ∈ (Finset.univ.erase u).erase v, c j * g j = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have h1 := Finset.mem_erase.mp hj
        have h2 := Finset.mem_erase.mp h1.2
        rw [hc0 j h2.1 h1.1, zero_mul]
    omega

/-- If `x ∈ H` excludes `g u` and `g v`, and `{u, v}` is a 2-element component `{u, v} ∈ compPartition g h`,
then `h = a * g u + b * g v` with `1 ≤ a, 1 ≤ b`. -/
theorem rep_of_two_comp {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} {u v : Fin 6} (huv : u ≠ v)
    (hcomp : ({u, v} : Finset (Fin 6)) ∈ compPartition g h) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ h = a * g u + b * g v := by
  have h2 : 2 ≤ ({u, v} : Finset (Fin 6)).card := by rw [Finset.card_pair huv]
  obtain ⟨w, hw, hwu, hedge⟩ := exists_neighbor_in_comp hcomp h2 (u := u) (by simp)
  have hwv : w = v := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    exact hw.resolve_left hwu
  rw [hwv] at hedge
  have hface : IntMem H ((h : ℤ) - g u - g v) := by
    have := hedge.2
    rw [signedDivisorFace_pair_iff _ g h huv, hS.generates] at this
    exact this
  obtain ⟨r, hr, hreq⟩ := hface
  have hexcl : ∀ k : Fin 6, k ≠ u → k ≠ v → ¬ IntMem H ((r : ℤ) - g k) := by
    intro k hku hkv hmem
    have hface_uk : IntMem H ((h : ℤ) - g u - g k) := by
      obtain ⟨m, hm, hmeq⟩ := hmem
      refine ⟨m + g v, H.add_mem hm (hS.gen_mem v), by omega⟩
    have hedge_uk : hasRosalesEdge g h u k := by
      refine ⟨Ne.symm hku, ?_⟩
      rw [signedDivisorFace_pair_iff _ g h (Ne.symm hku), hS.generates]
      exact hface_uk
    have hk_in : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {k} := by
      rw [signedDivisorFace_singleton_iff, hS.generates]
      obtain ⟨m, hm, hmeq⟩ := hface_uk
      exact ⟨m + g u, H.add_mem hm (hS.gen_mem u), by omega⟩
    obtain ⟨C, hC⟩ := mem_compPartition_iff.mp hcomp
    have huC : u ∈ compVertices g h C := by rw [hC]; simp
    classical
    simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and] at huC
    have hadj : (GeneratorGraph.graph g h).Adj ⟨u, huC.1⟩ ⟨k, hk_in⟩ :=
      ⟨fun hEq => hku (congrArg Subtype.val hEq).symm, hedge_uk.2⟩
    have hkC : k ∈ compVertices g h C := by
      simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hk_in, (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans huC.2⟩
    rw [hC, Finset.mem_insert, Finset.mem_singleton] at hkC
    rcases hkC with rfl | rfl
    · exact hku rfl
    · exact hkv rfl
  obtain ⟨a', b', hr_eq⟩ := rep_two_gens_of_excludes hS hr hexcl
  refine ⟨a' + 1, b' + 1, by omega, by omega, ?_⟩
  have : h = r + g u + g v := by omega
  rw [this, hr_eq]; ring

/-- Component size bound: if `compPartition g h = P` and `i ∈ A ∈ P`, then the component of `i` has size `A.card`. -/
private theorem mem_rosalesVerts_of_comp {g : Fin 6 → ℕ} {h : ℕ} {A : Finset (Fin 6)}
    (hA : A ∈ compPartition g h) {i : Fin 6} (hi : i ∈ A) :
    i ∈ rosalesVerts g h := by
  classical
  simp only [rosalesVerts, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [signedDivisorFace_singleton_iff]
  exact mem_rosales_of_mem_compPartition hA hi

/-- Helper: cardinality of a set of `ℕ` bounded by 2 gives `rhoContrib ≤ 2` when each element has `c(h) = 2`. -/
private theorem rhoContrib_le_of_ncard_le {g : Fin 6 → ℕ}
    (hc : HasConductor (AddSubmonoid.closure (Set.range g)))
    (_hg : ∀ i, 0 < g i)
    {P : ℕ → Prop} {k : ℕ}
    (hncard : {h : ℕ | P h}.ncard ≤ k)
    (hfin : {h : ℕ | P h}.Finite)
    (hc2 : ∀ h, P h → compCount g h ≤ 2) :
    rhoContrib g hc P ≤ k := by
  classical
  rw [rhoContrib_eq_sum]
  set S := (bettiFinset g hc).filter P
  have hsub : (S : Set ℕ) ⊆ {h : ℕ | P h} := fun h hh => (Finset.mem_filter.mp hh).2
  have hcard : S.card ≤ k := by
    have := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset] at this
    exact this.trans hncard
  calc ∑ h ∈ S, (compCount g h - 1)
      ≤ ∑ _h ∈ S, 1 := Finset.sum_le_sum fun h hh => by
          have := hc2 h (Finset.mem_filter.mp hh).2; omega
    _ = S.card := by simp
    _ ≤ k := hcard

/-- Every `h` with `compPartition g h = P` (for `2 ≤ P.card`) is a Betti element, hence lies in `bettiFinset g hc`. -/
private theorem subset_bettiFinset_of_compPartition {g : Fin 6 → ℕ}
    (hg : ∀ i, 0 < g i) (hc : HasConductor (AddSubmonoid.closure (Set.range g)))
    {Q : ℕ → Prop} (h2 : ∀ h, Q h → 2 ≤ compCount g h)
    (hpos : ∀ h, Q h → 0 < h) :
    {h : ℕ | Q h} ⊆ (bettiFinset g hc : Set ℕ) := by
  intro h hh
  exact (mem_bettiFinset_iff hg hc).mpr ⟨hpos h hh, h2 h hh⟩

private theorem pos_of_compPartition_nonempty {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hne : (compPartition g h).Nonempty) : 0 < h := by
  obtain ⟨A, hA⟩ := hne
  obtain ⟨i, hi⟩ := compPartition_nonempty_mem hA
  have hm := mem_rosales_of_mem_compPartition hA hi
  have hge := intMem_nonneg hm
  have hgi := hS.gen_pos i
  omega

/-! ### Proposition 3.2: Unified Six-Slot Collapse for the Seven Witness Orbits (`≤ 6`) -/

private def P05_slots : List (Finset (Finset (Fin 6))) :=
  [ {{0, 4}, {1, 5}}, {{2, 3}, {0, 4}, {1, 5}}, {{0, 2, 4}, {1, 3, 5}} ]

private def U05_3_slots : List (Finset (Finset (Fin 6))) :=
  [ {{0, 2, 3}, {1, 4, 5}}, {{0, 1, 5}, {2, 3, 4}},
    {{0, 2}, {1, 4, 5}}, {{2, 4}, {0, 1, 5}},
    {{1, 5}, {0, 2, 4}}, {{1, 5}, {0, 2, 3, 4}} ]

private def U05_2_slots : List (Finset (Finset (Fin 6))) :=
  [ {{1, 2, 3}, {0, 4, 5}}, {{0, 1, 4}, {2, 3, 5}},
    {{1, 3}, {0, 4, 5}}, {{3, 5}, {0, 1, 4}},
    {{0, 4}, {1, 3, 5}}, {{0, 4}, {1, 2, 3, 5}} ]

private def targetPerms : List (Equiv.Perm (Fin 3)) :=
  [ 1, Equiv.swap 1 2, Equiv.swap 0 1 ]

/-- Every slot in the 7 witness orbits is covered by `P05 ∪ U05_3 ∪ U05_2` under one of the
3 four-sum target permutations `targetPerms`. -/
private theorem check_witness_slots_cover :
    witnessOrbitReps.all (fun R =>
      s3Perms.all fun σ =>
        ([false, true] : List Bool).all fun flip =>
          let P := actPartition σ flip R
          targetPerms.any fun τ =>
            (P05_slots ++ U05_3_slots ++ U05_2_slots).any fun Q =>
              decide (actPartition τ false Q = P)) = true := by
  decide

/-- Predicate for `P_{05}`: `{0,4}|{1,5}`, `{2,3}|{0,4}|{1,5}`, or `{0,2,4}|{1,3,5}` with both
edges `(0,4)` and `(1,5)`. -/
private def InP05 (g : Fin 6 → ℕ) (h : ℕ) : Prop :=
  ¬ IsSpecialFourSum g h ∧
  (compPartition g h = {{0, 4}, {1, 5}} ∨
   compPartition g h = {{2, 3}, {0, 4}, {1, 5}} ∨
   (compPartition g h = {{0, 2, 4}, {1, 3, 5}} ∧
    hasRosalesEdge g h 0 4 ∧ hasRosalesEdge g h 1 5))

/-- Predicate for `U_{05, 3}` (6 slots). -/
private def InU05_3 (g : Fin 6 → ℕ) (h : ℕ) : Prop :=
  ¬ IsSpecialFourSum g h ∧ compPartition g h ∈ U05_3_slots

/-- Predicate for `U_{05, 2}` (6 slots, parity mirror). -/
private def InU05_2 (g : Fin 6 → ℕ) (h : ℕ) : Prop :=
  ¬ IsSpecialFourSum g h ∧ compPartition g h ∈ U05_2_slots

/-- In `{0, 2, 4} | {1, 3, 5}`, at least one of the three pair-targets `τ ∈ targetPerms`
contains both same-parity edges `(0, 4)` and `(1, 5)` in `g ∘ symPerm τ false`. -/
private theorem three_three_pigeonhole {g : Fin 6 → ℕ} {h : ℕ}
    (hp : compPartition g h = {{0, 2, 4}, {1, 3, 5}}) :
    (hasRosalesEdge g h 0 4 ∧ hasRosalesEdge g h 1 5) ∨
    (hasRosalesEdge g h 0 2 ∧ hasRosalesEdge g h 1 3) ∨
    (hasRosalesEdge g h 2 4 ∧ hasRosalesEdge g h 3 5) := by
  have hconn3 : ∀ (a b c : Fin 6), a ≠ b → a ≠ c → b ≠ c →
      ({a, b, c} : Finset (Fin 6)) ∈ compPartition g h →
      (hasRosalesEdge g h a b ∧ hasRosalesEdge g h a c) ∨
      (hasRosalesEdge g h a b ∧ hasRosalesEdge g h b c) ∨
      (hasRosalesEdge g h a c ∧ hasRosalesEdge g h b c) := by
    intro a b c hab hac hbc hmem
    have hcard : ({a, b, c} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    obtain ⟨va, hva, hvane, hea⟩ := exists_neighbor_in_comp hmem (by omega) (u := a) (by simp)
    obtain ⟨vb, hvb, hvbne, heb⟩ := exists_neighbor_in_comp hmem (by omega) (u := b) (by simp)
    obtain ⟨vc, hvc, hvcne, hec⟩ := exists_neighbor_in_comp hmem (by omega) (u := c) (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hva hvb hvc
    rcases hva with rfl | rfl | rfl
    · exact absurd rfl hvane
    · rcases hvc with rfl | rfl | rfl
      · exact Or.inl ⟨hea, hasRosalesEdge_symm hec⟩
      · exact Or.inr (Or.inl ⟨hea, hasRosalesEdge_symm hec⟩)
      · exact absurd rfl hvcne
    · rcases hvb with rfl | rfl | rfl
      · exact Or.inl ⟨hasRosalesEdge_symm heb, hea⟩
      · exact absurd rfl hvbne
      · exact Or.inr (Or.inr ⟨hea, heb⟩)
  have heven := hconn3 0 2 4 (by decide) (by decide) (by decide) (by rw [hp]; simp)
  have hodd := hconn3 1 3 5 (by decide) (by decide) (by decide) (by rw [hp]; simp)
  rcases heven with ⟨e02, e04⟩ | ⟨e02, e24⟩ | ⟨e04, e24⟩ <;>
  rcases hodd with ⟨e13, e15⟩ | ⟨e13, e35⟩ | ⟨e15, e35⟩ <;> tauto

private theorem W05_in_pair23 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ}
    (hv0 : IntMem H ((h : ℤ) - g 0)) (hv1 : IntMem H ((h : ℤ) - g 1))
    (hv4 : IntMem H ((h : ℤ) - g 4)) (hv5 : IntMem H ((h : ℤ) - g 5))
    (hno05 : ¬ IntMem H ((h : ℤ) - g 0 - g 5)) :
    ∃ a b : ℕ, W05 g F h = (a * g 2 + b * g 3 : ℕ) := by
  have hstep0 : g 1 = g 0 + δ := hS.step 0
  have hstep2 : g 5 = g 4 + δ := hS.step 2
  have hW_mem : IntMem H (W05 g F h) := by
    have hcomp := hS.symmetric.complement_of_gap hno05
    have heq : F - ((h : ℤ) - g 0 - g 5) = W05 g F h := by unfold W05; ring
    rwa [heq] at hcomp
  obtain ⟨w, hw, hweq⟩ := hW_mem
  have hexcl : ∀ k : Fin 6, k ≠ 2 → k ≠ 3 → ¬ IntMem H ((w : ℤ) - g k) := by
    intro k hk2 hk3 hmem
    have hcases : k = 0 ∨ k = 1 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> simp_all
    rcases hcases with rfl | rfl | rfl | rfl
    · have : (w : ℤ) - g 0 = F - ((h : ℤ) - g 5) := by unfold W05 at hweq; omega
      rw [this] at hmem; exact ((hS.symmetric _).mp hv5) hmem
    · have : (w : ℤ) - g 1 = F - ((h : ℤ) - g 4) := by unfold W05 at hweq; omega
      rw [this] at hmem; exact ((hS.symmetric _).mp hv4) hmem
    · have : (w : ℤ) - g 4 = F - ((h : ℤ) - g 1) := by unfold W05 at hweq; omega
      rw [this] at hmem; exact ((hS.symmetric _).mp hv1) hmem
    · have : (w : ℤ) - g 5 = F - ((h : ℤ) - g 0) := by unfold W05 at hweq; omega
      rw [this] at hmem; exact ((hS.symmetric _).mp hv0) hmem
  obtain ⟨a, b, hrep⟩ := rep_two_gens_of_excludes hS hw hexcl
  exact ⟨a, b, by rw [← hweq, hrep]⟩

private theorem P05_props {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hp : InP05 g h) :
    W05 g F h = 0 ∧ compCount g h ≤ 3 ∧
    (∀ A ∈ compPartition g h, (3 ∈ A → A.card ≤ 3) ∧ (2 ∈ A → A.card ≤ 3)) := by
  have hstep0 : g 1 = g 0 + δ := hS.step 0
  have hstep1 : g 3 = g 2 + δ := hS.step 1
  have hstep2 : g 5 = g 4 + δ := hS.step 2
  have hprops : IntMem H ((h : ℤ) - g 0) ∧ IntMem H ((h : ℤ) - g 1) ∧
      IntMem H ((h : ℤ) - g 4) ∧ IntMem H ((h : ℤ) - g 5) ∧
      ¬ IntMem H ((h : ℤ) - g 0 - g 5) ∧
      hasRosalesEdge g h 0 4 ∧ hasRosalesEdge g h 1 5 ∧
      compCount g h ≤ 3 ∧
      (∀ A ∈ compPartition g h, (3 ∈ A → A.card ≤ 3) ∧ (2 ∈ A → A.card ≤ 3)) := by
    rcases hp.2 with hEq | hEq | ⟨hEq, e04, e15⟩
    · have hm := fun (A : Finset (Fin 6)) (hA : A ∈ compPartition g h) (i : Fin 6) (hi : i ∈ A) =>
        hS.generates ▸ mem_rosales_of_mem_compPartition hA hi
      have h04 : ({0, 4} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have h15 : ({1, 5} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hno := no_edge_between_distinct_comps h04 h15 (by decide) (i := 0) (j := 5) (by simp) (by simp)
      have hno05 : ¬ IntMem H ((h : ℤ) - g 0 - g 5) := fun hm05 => hno ⟨by decide, by
        rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates]; exact hm05⟩
      obtain ⟨w0, hw0, hw0ne, he0⟩ := exists_neighbor_in_comp h04 (by decide) (u := 0) (by simp)
      have hw04 : w0 = 4 := by simp at hw0; exact hw0.resolve_left hw0ne
      obtain ⟨w1, hw1, hw1ne, he1⟩ := exists_neighbor_in_comp h15 (by decide) (u := 1) (by simp)
      have hw15 : w1 = 5 := by simp at hw1; exact hw1.resolve_left hw1ne
      refine ⟨hm _ h04 0 (by simp), hm _ h15 1 (by simp), hm _ h04 4 (by simp), hm _ h15 5 (by simp),
        hno05, hw04 ▸ he0, hw15 ▸ he1, by rw [← compPartition_card_eq_compCount, hEq]; decide, ?_⟩
      intro A hA; rw [hEq] at hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl <;> exact ⟨fun _ => by decide, fun _ => by decide⟩
    · have hm := fun (A : Finset (Fin 6)) (hA : A ∈ compPartition g h) (i : Fin 6) (hi : i ∈ A) =>
        hS.generates ▸ mem_rosales_of_mem_compPartition hA hi
      have h04 : ({0, 4} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have h15 : ({1, 5} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hno := no_edge_between_distinct_comps h04 h15 (by decide) (i := 0) (j := 5) (by simp) (by simp)
      have hno05 : ¬ IntMem H ((h : ℤ) - g 0 - g 5) := fun hm05 => hno ⟨by decide, by
        rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates]; exact hm05⟩
      obtain ⟨w0, hw0, hw0ne, he0⟩ := exists_neighbor_in_comp h04 (by decide) (u := 0) (by simp)
      have hw04 : w0 = 4 := by simp at hw0; exact hw0.resolve_left hw0ne
      obtain ⟨w1, hw1, hw1ne, he1⟩ := exists_neighbor_in_comp h15 (by decide) (u := 1) (by simp)
      have hw15 : w1 = 5 := by simp at hw1; exact hw1.resolve_left hw1ne
      refine ⟨hm _ h04 0 (by simp), hm _ h15 1 (by simp), hm _ h04 4 (by simp), hm _ h15 5 (by simp),
        hno05, hw04 ▸ he0, hw15 ▸ he1, by rw [← compPartition_card_eq_compCount, hEq]; decide, ?_⟩
      intro A hA; rw [hEq] at hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl <;> exact ⟨fun _ => by decide, fun _ => by decide⟩
    · have hm := fun (A : Finset (Fin 6)) (hA : A ∈ compPartition g h) (i : Fin 6) (hi : i ∈ A) =>
        hS.generates ▸ mem_rosales_of_mem_compPartition hA hi
      have h024 : ({0, 2, 4} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have h135 : ({1, 3, 5} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hno := no_edge_between_distinct_comps h024 h135 (by decide) (i := 0) (j := 5) (by simp) (by simp)
      have hno05 : ¬ IntMem H ((h : ℤ) - g 0 - g 5) := fun hm05 => hno ⟨by decide, by
        rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates]; exact hm05⟩
      refine ⟨hm _ h024 0 (by simp), hm _ h135 1 (by simp), hm _ h024 4 (by simp), hm _ h135 5 (by simp),
        hno05, e04, e15, by rw [← compPartition_card_eq_compCount, hEq]; decide, ?_⟩
      intro A hA; rw [hEq] at hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl <;> exact ⟨fun _ => by decide, fun _ => by decide⟩
  rcases hprops with ⟨hv0, hv1, hv4, hv5, hno05, e04, e15, hc3, hsz⟩
  obtain ⟨a, b, hab⟩ := W05_in_pair23 hS hv0 hv1 hv4 hv5 hno05
  have h04_mem : IntMem H ((h : ℤ) - g 0 - g 4) := by
    have := e04.2; rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates] at this; exact this
  have h15_mem : IntMem H ((h : ℤ) - g 1 - g 5) := by
    have := e15.2; rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates] at this; exact this
  have hb0 : b = 0 := by
    by_contra hbne
    have hsub : IntMem H (W05 g F h - δ) := by
      refine ⟨(a + 1) * g 2 + (b - 1) * g 3, ?_, ?_⟩
      · exact H.add_mem (by induction (a + 1) with | zero => simp [H.zero_mem] | succ k ih => rw [Nat.succ_mul]; exact H.add_mem ih (hS.gen_mem 2))
          (by induction (b - 1) with | zero => simp [H.zero_mem] | succ k ih => rw [Nat.succ_mul]; exact H.add_mem ih (hS.gen_mem 3))
      · have hbm : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Nat.cast_sub (by omega)
        rw [hab]; push_cast; rw [hbm]; nlinarith only [hstep1]
    have heq : W05 g F h - δ = F - ((h : ℤ) - g 0 - g 4) := by unfold W05; omega
    rw [heq] at hsub
    exact ((hS.symmetric _).mp h04_mem) hsub
  have ha0 : a = 0 := by
    by_contra hane
    have hadd : IntMem H (W05 g F h + δ) := by
      refine ⟨(a - 1) * g 2 + (b + 1) * g 3, ?_, ?_⟩
      · exact H.add_mem (by induction (a - 1) with | zero => simp [H.zero_mem] | succ k ih => rw [Nat.succ_mul]; exact H.add_mem ih (hS.gen_mem 2))
          (by induction (b + 1) with | zero => simp [H.zero_mem] | succ k ih => rw [Nat.succ_mul]; exact H.add_mem ih (hS.gen_mem 3))
      · have ham : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := Nat.cast_sub (by omega)
        rw [hab]; push_cast; rw [ham]; nlinarith only [hstep1]
    have heq : W05 g F h + δ = F - ((h : ℤ) - g 1 - g 5) := by unfold W05; omega
    rw [heq] at hadd
    exact ((hS.symmetric _).mp h15_mem) hadd
  refine ⟨by rw [hab, ha0, hb0]; simp, hc3, hsz⟩

private theorem U05_3_props {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hu : InU05_3 g h) :
    (∃ β : ℕ, W05 g F h = (β * g 3 : ℕ)) ∧
    compCount g h = 2 ∧
    5 ≤ (rosalesVerts g h).card ∧
    (∀ A ∈ compPartition g h, 3 ∈ A → A.card ≤ 4) := by
  have hstep0 : g 1 = g 0 + δ := hS.step 0
  have hstep1 : g 3 = g 2 + δ := hS.step 1
  have hstep2 : g 5 = g 4 + δ := hS.step 2
  have hnots := hu.1
  have hmemU := hu.2
  simp only [U05_3_slots, List.mem_cons, List.not_mem_nil, or_false] at hmemU
  have hhH : h ∈ H := by
    have hne : (compPartition g h).Nonempty := by
      rcases hmemU with hEq | hEq | hEq | hEq | hEq | hEq <;> rw [hEq] <;> simp
    obtain ⟨A, hA⟩ := hne; obtain ⟨i, hi⟩ := compPartition_nonempty_mem hA
    have hm := hS.generates ▸ mem_rosales_of_mem_compPartition hA hi
    obtain ⟨r, hr, hreq⟩ := hm; have : h = r + g i := by omega
    rw [this]; exact H.add_mem hr (hS.gen_mem i)
  have hm := fun (A : Finset (Fin 6)) (hA : A ∈ compPartition g h) (i : Fin 6) (hi : i ∈ A) =>
    hS.generates ▸ mem_rosales_of_mem_compPartition hA hi
  have hcore : IntMem H ((h : ℤ) - g 0) ∧ IntMem H ((h : ℤ) - g 1) ∧
      IntMem H ((h : ℤ) - g 4) ∧ IntMem H ((h : ℤ) - g 5) ∧
      ¬ IntMem H ((h : ℤ) - g 0 - g 5) ∧
      hasRosalesEdge g h 1 5 ∧
      compCount g h = 2 ∧
      5 ≤ (rosalesVerts g h).card ∧
      (∀ A ∈ compPartition g h, 3 ∈ A → A.card ≤ 4) := by
    rcases hmemU with hEq | hEq | hEq | hEq | hEq | hEq
    · -- {{0, 2, 3}, {1, 4, 5}}
      have hA : ({0, 2, 3} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hB : ({1, 4, 5} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hno05 : ¬ IntMem H ((h : ℤ) - g 0 - g 5) := fun hm05 =>
        no_edge_between_distinct_comps hA hB (by decide) (i := 0) (j := 5) (by simp) (by simp)
          ⟨by decide, by rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates]; exact hm05⟩
      have he15 : hasRosalesEdge g h 1 5 := by
        obtain ⟨w, hw, hwne, he⟩ := exists_neighbor_in_comp hB (by decide) (u := 1) (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact absurd rfl hwne
        · exfalso
          have hcol := lemma_2_1_edge_collapse_proved hS hhH hnots (i := 2) (j := 0) (by decide)
            (hasRosalesEdge_symm he)
          obtain ⟨C, hC, _, _, h0C, h1C⟩ := hcol
          rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hC
          rcases hC with rfl | rfl <;> simp at h0C h1C
        · exact he
      have hv5 : ({0, 1, 2, 4, 5} : Finset (Fin 6)) ⊆ rosalesVerts g h := fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;>
          first | exact mem_rosalesVerts_of_comp hA (by decide) | exact mem_rosalesVerts_of_comp hB (by decide)
      refine ⟨hm _ hA 0 (by simp), hm _ hB 1 (by simp), hm _ hB 4 (by simp), hm _ hB 5 (by simp),
        hno05, he15, by rw [← compPartition_card_eq_compCount, hEq]; decide,
        (by decide : 5 ≤ ({0, 1, 2, 4, 5} : Finset (Fin 6)).card).trans (Finset.card_le_card hv5), ?_⟩
      intro A hAm _; rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hAm
      rcases hAm with rfl | rfl <;> decide
    · -- {{0, 1, 5}, {2, 3, 4}}
      have hA : ({0, 1, 5} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hB : ({2, 3, 4} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hno05 : ¬ IntMem H ((h : ℤ) - g 0 - g 5) := fun hm05 => by
        have hm14 : IntMem H ((h : ℤ) - g 1 - g 4) := by
          have : (h : ℤ) - g 1 - g 4 = (h : ℤ) - g 0 - g 5 := by omega
          rwa [this]
        exact no_edge_between_distinct_comps hA hB (by decide) (i := 1) (j := 4) (by simp) (by simp)
          ⟨by decide, by rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates]; exact hm14⟩
      have he15 : hasRosalesEdge g h 1 5 := by
        obtain ⟨w, hw, hwne, he⟩ := exists_neighbor_in_comp hA (by decide) (u := 5) (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exfalso
          have hcol := lemma_2_1_edge_collapse_proved hS hhH hnots (i := 0) (j := 2) (by decide)
            (hasRosalesEdge_symm he)
          obtain ⟨C, hC, h0C, _, h4C, _⟩ := hcol
          rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hC
          rcases hC with rfl | rfl <;> simp at h0C h4C
        · exact hasRosalesEdge_symm he
        · exact absurd rfl hwne
      have hv5 : ({0, 1, 2, 4, 5} : Finset (Fin 6)) ⊆ rosalesVerts g h := fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;>
          first | exact mem_rosalesVerts_of_comp hA (by decide) | exact mem_rosalesVerts_of_comp hB (by decide)
      refine ⟨hm _ hA 0 (by simp), hm _ hA 1 (by simp), hm _ hB 4 (by simp), hm _ hA 5 (by simp),
        hno05, he15, by rw [← compPartition_card_eq_compCount, hEq]; decide,
        (by decide : 5 ≤ ({0, 1, 2, 4, 5} : Finset (Fin 6)).card).trans (Finset.card_le_card hv5), ?_⟩
      intro A hAm _; rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hAm
      rcases hAm with rfl | rfl <;> decide
    · -- {{0, 2}, {1, 4, 5}}
      have hA : ({0, 2} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hB : ({1, 4, 5} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hno05 : ¬ IntMem H ((h : ℤ) - g 0 - g 5) := fun hm05 =>
        no_edge_between_distinct_comps hA hB (by decide) (i := 0) (j := 5) (by simp) (by simp)
          ⟨by decide, by rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates]; exact hm05⟩
      have he15 : hasRosalesEdge g h 1 5 := by
        obtain ⟨w, hw, hwne, he⟩ := exists_neighbor_in_comp hB (by decide) (u := 1) (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact absurd rfl hwne
        · exfalso
          have hcol := lemma_2_1_edge_collapse_proved hS hhH hnots (i := 2) (j := 0) (by decide)
            (hasRosalesEdge_symm he)
          obtain ⟨C, hC, _, _, h0C, h1C⟩ := hcol
          rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hC
          rcases hC with rfl | rfl <;> simp at h0C h1C
        · exact he
      have hv5 : ({0, 1, 2, 4, 5} : Finset (Fin 6)) ⊆ rosalesVerts g h := fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;>
          first | exact mem_rosalesVerts_of_comp hA (by decide) | exact mem_rosalesVerts_of_comp hB (by decide)
      refine ⟨hm _ hA 0 (by simp), hm _ hB 1 (by simp), hm _ hB 4 (by simp), hm _ hB 5 (by simp),
        hno05, he15, by rw [← compPartition_card_eq_compCount, hEq]; decide,
        (by decide : 5 ≤ ({0, 1, 2, 4, 5} : Finset (Fin 6)).card).trans (Finset.card_le_card hv5), ?_⟩
      intro A hAm _; rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hAm
      rcases hAm with rfl | rfl <;> decide
    · -- {{2, 4}, {0, 1, 5}}
      have hA : ({2, 4} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hB : ({0, 1, 5} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hno05 : ¬ IntMem H ((h : ℤ) - g 0 - g 5) := fun hm05 => by
        have hm14 : IntMem H ((h : ℤ) - g 1 - g 4) := by
          have : (h : ℤ) - g 1 - g 4 = (h : ℤ) - g 0 - g 5 := by omega
          rwa [this]
        exact no_edge_between_distinct_comps hB hA (by decide) (i := 1) (j := 4) (by simp) (by simp)
          ⟨by decide, by rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates]; exact hm14⟩
      have he15 : hasRosalesEdge g h 1 5 := by
        obtain ⟨w, hw, hwne, he⟩ := exists_neighbor_in_comp hB (by decide) (u := 5) (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exfalso
          have hcol := lemma_2_1_edge_collapse_proved hS hhH hnots (i := 0) (j := 2) (by decide)
            (hasRosalesEdge_symm he)
          obtain ⟨C, hC, h0C, _, h4C, _⟩ := hcol
          rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hC
          rcases hC with rfl | rfl <;> simp at h0C h4C
        · exact hasRosalesEdge_symm he
        · exact absurd rfl hwne
      have hv5 : ({0, 1, 2, 4, 5} : Finset (Fin 6)) ⊆ rosalesVerts g h := fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;>
          first | exact mem_rosalesVerts_of_comp hA (by decide) | exact mem_rosalesVerts_of_comp hB (by decide)
      refine ⟨hm _ hB 0 (by simp), hm _ hB 1 (by simp), hm _ hA 4 (by simp), hm _ hB 5 (by simp),
        hno05, he15, by rw [← compPartition_card_eq_compCount, hEq]; decide,
        (by decide : 5 ≤ ({0, 1, 2, 4, 5} : Finset (Fin 6)).card).trans (Finset.card_le_card hv5), ?_⟩
      intro A hAm _; rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hAm
      rcases hAm with rfl | rfl <;> decide
    · -- {{1, 5}, {0, 2, 4}}
      have hA : ({1, 5} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hB : ({0, 2, 4} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hno05 : ¬ IntMem H ((h : ℤ) - g 0 - g 5) := fun hm05 =>
        no_edge_between_distinct_comps hB hA (by decide) (i := 0) (j := 5) (by simp) (by simp)
          ⟨by decide, by rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates]; exact hm05⟩
      have he15 : hasRosalesEdge g h 1 5 := by
        obtain ⟨w, hw, hwne, he⟩ := exists_neighbor_in_comp hA (by decide) (u := 1) (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        exact hw.resolve_left hwne ▸ he
      have hv5 : ({0, 1, 2, 4, 5} : Finset (Fin 6)) ⊆ rosalesVerts g h := fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;>
          first | exact mem_rosalesVerts_of_comp hA (by decide) | exact mem_rosalesVerts_of_comp hB (by decide)
      refine ⟨hm _ hB 0 (by simp), hm _ hA 1 (by simp), hm _ hB 4 (by simp), hm _ hA 5 (by simp),
        hno05, he15, by rw [← compPartition_card_eq_compCount, hEq]; decide,
        (by decide : 5 ≤ ({0, 1, 2, 4, 5} : Finset (Fin 6)).card).trans (Finset.card_le_card hv5), ?_⟩
      intro A hAm _; rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hAm
      rcases hAm with rfl | rfl <;> decide
    · -- {{1, 5}, {0, 2, 3, 4}}
      have hA : ({1, 5} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hB : ({0, 2, 3, 4} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hno05 : ¬ IntMem H ((h : ℤ) - g 0 - g 5) := fun hm05 =>
        no_edge_between_distinct_comps hB hA (by decide) (i := 0) (j := 5) (by simp) (by simp)
          ⟨by decide, by rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates]; exact hm05⟩
      have he15 : hasRosalesEdge g h 1 5 := by
        obtain ⟨w, hw, hwne, he⟩ := exists_neighbor_in_comp hA (by decide) (u := 1) (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        exact hw.resolve_left hwne ▸ he
      have hv5 : ({0, 1, 2, 4, 5} : Finset (Fin 6)) ⊆ rosalesVerts g h := fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;>
          first | exact mem_rosalesVerts_of_comp hA (by decide) | exact mem_rosalesVerts_of_comp hB (by decide)
      refine ⟨hm _ hB 0 (by simp), hm _ hA 1 (by simp), hm _ hB 4 (by simp), hm _ hA 5 (by simp),
        hno05, he15, by rw [← compPartition_card_eq_compCount, hEq]; decide,
        (by decide : 5 ≤ ({0, 1, 2, 4, 5} : Finset (Fin 6)).card).trans (Finset.card_le_card hv5), ?_⟩
      intro A hAm _; rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hAm
      rcases hAm with rfl | rfl <;> decide
  rcases hcore with ⟨hv0, hv1, hv4, hv5, hno05, e15, hc2, hrv5, hsz⟩
  obtain ⟨a, b, hab⟩ := W05_in_pair23 hS hv0 hv1 hv4 hv5 hno05
  have h15_mem : IntMem H ((h : ℤ) - g 1 - g 5) := by
    have := e15.2; rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates] at this; exact this
  have ha0 : a = 0 := by
    by_contra hane
    have hadd : IntMem H (W05 g F h + δ) := by
      refine ⟨(a - 1) * g 2 + (b + 1) * g 3, ?_, ?_⟩
      · exact H.add_mem (by induction (a - 1) with | zero => simp [H.zero_mem] | succ k ih => rw [Nat.succ_mul]; exact H.add_mem ih (hS.gen_mem 2))
          (by induction (b + 1) with | zero => simp [H.zero_mem] | succ k ih => rw [Nat.succ_mul]; exact H.add_mem ih (hS.gen_mem 3))
      · have ham : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := Nat.cast_sub (by omega)
        rw [hab]; push_cast; rw [ham]; nlinarith only [hstep1]
    have heq : W05 g F h + δ = F - ((h : ℤ) - g 1 - g 5) := by unfold W05; omega
    rw [heq] at hadd
    exact ((hS.symmetric _).mp h15_mem) hadd
  exact ⟨⟨b, by rw [hab, ha0]; simp⟩, hc2, hrv5, hsz⟩

private theorem U05_2_props {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hu : InU05_2 g h) :
    (∃ α : ℕ, W05 g F h = (α * g 2 : ℕ)) ∧
    compCount g h = 2 ∧
    5 ≤ (rosalesVerts g h).card ∧
    (∀ A ∈ compPartition g h, 2 ∈ A → A.card ≤ 4) := by
  have hstep0 : g 1 = g 0 + δ := hS.step 0
  have hstep1 : g 3 = g 2 + δ := hS.step 1
  have hstep2 : g 5 = g 4 + δ := hS.step 2
  have hnots := hu.1
  have hmemU := hu.2
  simp only [U05_2_slots, List.mem_cons, List.not_mem_nil, or_false] at hmemU
  have hhH : h ∈ H := by
    have hne : (compPartition g h).Nonempty := by
      rcases hmemU with hEq | hEq | hEq | hEq | hEq | hEq <;> rw [hEq] <;> simp
    obtain ⟨A, hA⟩ := hne; obtain ⟨i, hi⟩ := compPartition_nonempty_mem hA
    have hm := hS.generates ▸ mem_rosales_of_mem_compPartition hA hi
    obtain ⟨r, hr, hreq⟩ := hm; have : h = r + g i := by omega
    rw [this]; exact H.add_mem hr (hS.gen_mem i)
  have hm := fun (A : Finset (Fin 6)) (hA : A ∈ compPartition g h) (i : Fin 6) (hi : i ∈ A) =>
    hS.generates ▸ mem_rosales_of_mem_compPartition hA hi
  have hcore : IntMem H ((h : ℤ) - g 0) ∧ IntMem H ((h : ℤ) - g 1) ∧
      IntMem H ((h : ℤ) - g 4) ∧ IntMem H ((h : ℤ) - g 5) ∧
      ¬ IntMem H ((h : ℤ) - g 0 - g 5) ∧
      hasRosalesEdge g h 0 4 ∧
      compCount g h = 2 ∧
      5 ≤ (rosalesVerts g h).card ∧
      (∀ A ∈ compPartition g h, 2 ∈ A → A.card ≤ 4) := by
    rcases hmemU with hEq | hEq | hEq | hEq | hEq | hEq
    · -- {{1, 2, 3}, {0, 4, 5}}
      have hA : ({1, 2, 3} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hB : ({0, 4, 5} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hno05 : ¬ IntMem H ((h : ℤ) - g 0 - g 5) := fun hm05 => by
        have hm14 : IntMem H ((h : ℤ) - g 1 - g 4) := by
          have : (h : ℤ) - g 1 - g 4 = (h : ℤ) - g 0 - g 5 := by omega
          rwa [this]
        exact no_edge_between_distinct_comps hA hB (by decide) (i := 1) (j := 4) (by simp) (by simp)
          ⟨by decide, by rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates]; exact hm14⟩
      have he04 : hasRosalesEdge g h 0 4 := by
        obtain ⟨w, hw, hwne, he⟩ := exists_neighbor_in_comp hB (by decide) (u := 0) (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact absurd rfl hwne
        · exact he
        · exfalso
          have hcol := lemma_2_1_edge_collapse_proved hS hhH hnots (i := 0) (j := 2) (by decide) he
          obtain ⟨C, hC, h0C, h1C, _, _⟩ := hcol
          rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hC
          rcases hC with rfl | rfl <;> simp at h0C h1C
      have hv5 : ({0, 1, 3, 4, 5} : Finset (Fin 6)) ⊆ rosalesVerts g h := fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;>
          first | exact mem_rosalesVerts_of_comp hA (by decide) | exact mem_rosalesVerts_of_comp hB (by decide)
      refine ⟨hm _ hB 0 (by simp), hm _ hA 1 (by simp), hm _ hB 4 (by simp), hm _ hB 5 (by simp),
        hno05, he04, by rw [← compPartition_card_eq_compCount, hEq]; decide,
        (by decide : 5 ≤ ({0, 1, 3, 4, 5} : Finset (Fin 6)).card).trans (Finset.card_le_card hv5), ?_⟩
      intro A hAm _; rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hAm
      rcases hAm with rfl | rfl <;> decide
    · -- {{0, 1, 4}, {2, 3, 5}}
      have hA : ({0, 1, 4} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hB : ({2, 3, 5} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hno05 : ¬ IntMem H ((h : ℤ) - g 0 - g 5) := fun hm05 =>
        no_edge_between_distinct_comps hA hB (by decide) (i := 0) (j := 5) (by simp) (by simp)
          ⟨by decide, by rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates]; exact hm05⟩
      have he04 : hasRosalesEdge g h 0 4 := by
        obtain ⟨w, hw, hwne, he⟩ := exists_neighbor_in_comp hA (by decide) (u := 4) (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact hasRosalesEdge_symm he
        · exfalso
          have hcol := lemma_2_1_edge_collapse_proved hS hhH hnots (i := 2) (j := 0) (by decide) he
          obtain ⟨C, hC, h4C, h5C, _, _⟩ := hcol
          rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hC
          rcases hC with rfl | rfl <;> simp at h4C h5C
        · exact absurd rfl hwne
      have hv5 : ({0, 1, 3, 4, 5} : Finset (Fin 6)) ⊆ rosalesVerts g h := fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;>
          first | exact mem_rosalesVerts_of_comp hA (by decide) | exact mem_rosalesVerts_of_comp hB (by decide)
      refine ⟨hm _ hA 0 (by simp), hm _ hA 1 (by simp), hm _ hA 4 (by simp), hm _ hB 5 (by simp),
        hno05, he04, by rw [← compPartition_card_eq_compCount, hEq]; decide,
        (by decide : 5 ≤ ({0, 1, 3, 4, 5} : Finset (Fin 6)).card).trans (Finset.card_le_card hv5), ?_⟩
      intro A hAm _; rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hAm
      rcases hAm with rfl | rfl <;> decide
    · -- {{1, 3}, {0, 4, 5}}
      have hA : ({1, 3} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hB : ({0, 4, 5} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hno05 : ¬ IntMem H ((h : ℤ) - g 0 - g 5) := fun hm05 => by
        have hm14 : IntMem H ((h : ℤ) - g 1 - g 4) := by
          have : (h : ℤ) - g 1 - g 4 = (h : ℤ) - g 0 - g 5 := by omega
          rwa [this]
        exact no_edge_between_distinct_comps hA hB (by decide) (i := 1) (j := 4) (by simp) (by simp)
          ⟨by decide, by rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates]; exact hm14⟩
      have he04 : hasRosalesEdge g h 0 4 := by
        obtain ⟨w, hw, hwne, he⟩ := exists_neighbor_in_comp hB (by decide) (u := 0) (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact absurd rfl hwne
        · exact he
        · exfalso
          have hcol := lemma_2_1_edge_collapse_proved hS hhH hnots (i := 0) (j := 2) (by decide) he
          obtain ⟨C, hC, h0C, h1C, _, _⟩ := hcol
          rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hC
          rcases hC with rfl | rfl <;> simp at h0C h1C
      have hv5 : ({0, 1, 3, 4, 5} : Finset (Fin 6)) ⊆ rosalesVerts g h := fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;>
          first | exact mem_rosalesVerts_of_comp hA (by decide) | exact mem_rosalesVerts_of_comp hB (by decide)
      refine ⟨hm _ hB 0 (by simp), hm _ hA 1 (by simp), hm _ hB 4 (by simp), hm _ hB 5 (by simp),
        hno05, he04, by rw [← compPartition_card_eq_compCount, hEq]; decide,
        (by decide : 5 ≤ ({0, 1, 3, 4, 5} : Finset (Fin 6)).card).trans (Finset.card_le_card hv5), ?_⟩
      intro A hAm _; rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hAm
      rcases hAm with rfl | rfl <;> decide
    · -- {{3, 5}, {0, 1, 4}}
      have hA : ({3, 5} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hB : ({0, 1, 4} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hno05 : ¬ IntMem H ((h : ℤ) - g 0 - g 5) := fun hm05 =>
        no_edge_between_distinct_comps hB hA (by decide) (i := 0) (j := 5) (by simp) (by simp)
          ⟨by decide, by rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates]; exact hm05⟩
      have he04 : hasRosalesEdge g h 0 4 := by
        obtain ⟨w, hw, hwne, he⟩ := exists_neighbor_in_comp hB (by decide) (u := 4) (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact hasRosalesEdge_symm he
        · exfalso
          have hcol := lemma_2_1_edge_collapse_proved hS hhH hnots (i := 2) (j := 0) (by decide) he
          obtain ⟨C, hC, h4C, h5C, _, _⟩ := hcol
          rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hC
          rcases hC with rfl | rfl <;> simp at h4C h5C
        · exact absurd rfl hwne
      have hv5 : ({0, 1, 3, 4, 5} : Finset (Fin 6)) ⊆ rosalesVerts g h := fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;>
          first | exact mem_rosalesVerts_of_comp hA (by decide) | exact mem_rosalesVerts_of_comp hB (by decide)
      refine ⟨hm _ hB 0 (by simp), hm _ hB 1 (by simp), hm _ hB 4 (by simp), hm _ hA 5 (by simp),
        hno05, he04, by rw [← compPartition_card_eq_compCount, hEq]; decide,
        (by decide : 5 ≤ ({0, 1, 3, 4, 5} : Finset (Fin 6)).card).trans (Finset.card_le_card hv5), ?_⟩
      intro A hAm _; rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hAm
      rcases hAm with rfl | rfl <;> decide
    · -- {{0, 4}, {1, 3, 5}}
      have hA : ({0, 4} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hB : ({1, 3, 5} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hno05 : ¬ IntMem H ((h : ℤ) - g 0 - g 5) := fun hm05 =>
        no_edge_between_distinct_comps hA hB (by decide) (i := 0) (j := 5) (by simp) (by simp)
          ⟨by decide, by rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates]; exact hm05⟩
      have he04 : hasRosalesEdge g h 0 4 := by
        obtain ⟨w, hw, hwne, he⟩ := exists_neighbor_in_comp hA (by decide) (u := 0) (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        exact hw.resolve_left hwne ▸ he
      have hv5 : ({0, 1, 3, 4, 5} : Finset (Fin 6)) ⊆ rosalesVerts g h := fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;>
          first | exact mem_rosalesVerts_of_comp hA (by decide) | exact mem_rosalesVerts_of_comp hB (by decide)
      refine ⟨hm _ hA 0 (by simp), hm _ hB 1 (by simp), hm _ hA 4 (by simp), hm _ hB 5 (by simp),
        hno05, he04, by rw [← compPartition_card_eq_compCount, hEq]; decide,
        (by decide : 5 ≤ ({0, 1, 3, 4, 5} : Finset (Fin 6)).card).trans (Finset.card_le_card hv5), ?_⟩
      intro A hAm _; rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hAm
      rcases hAm with rfl | rfl <;> decide
    · -- {{0, 4}, {1, 2, 3, 5}}
      have hA : ({0, 4} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hB : ({1, 2, 3, 5} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
      have hno05 : ¬ IntMem H ((h : ℤ) - g 0 - g 5) := fun hm05 =>
        no_edge_between_distinct_comps hA hB (by decide) (i := 0) (j := 5) (by simp) (by simp)
          ⟨by decide, by rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates]; exact hm05⟩
      have he04 : hasRosalesEdge g h 0 4 := by
        obtain ⟨w, hw, hwne, he⟩ := exists_neighbor_in_comp hA (by decide) (u := 0) (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        exact hw.resolve_left hwne ▸ he
      have hv5 : ({0, 1, 3, 4, 5} : Finset (Fin 6)) ⊆ rosalesVerts g h := fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;>
          first | exact mem_rosalesVerts_of_comp hA (by decide) | exact mem_rosalesVerts_of_comp hB (by decide)
      refine ⟨hm _ hA 0 (by simp), hm _ hB 1 (by simp), hm _ hA 4 (by simp), hm _ hB 5 (by simp),
        hno05, he04, by rw [← compPartition_card_eq_compCount, hEq]; decide,
        (by decide : 5 ≤ ({0, 1, 3, 4, 5} : Finset (Fin 6)).card).trans (Finset.card_le_card hv5), ?_⟩
      intro A hAm _; rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hAm
      rcases hAm with rfl | rfl <;> decide
  rcases hcore with ⟨hv0, hv1, hv4, hv5, hno05, e04, hc2, hrv5, hsz⟩
  obtain ⟨a, b, hab⟩ := W05_in_pair23 hS hv0 hv1 hv4 hv5 hno05
  have h04_mem : IntMem H ((h : ℤ) - g 0 - g 4) := by
    have := e04.2; rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates] at this; exact this
  have hb0 : b = 0 := by
    by_contra hbne
    have hsub : IntMem H (W05 g F h - δ) := by
      refine ⟨(a + 1) * g 2 + (b - 1) * g 3, ?_, ?_⟩
      · exact H.add_mem (by induction (a + 1) with | zero => simp [H.zero_mem] | succ k ih => rw [Nat.succ_mul]; exact H.add_mem ih (hS.gen_mem 2))
          (by induction (b - 1) with | zero => simp [H.zero_mem] | succ k ih => rw [Nat.succ_mul]; exact H.add_mem ih (hS.gen_mem 3))
      · have hbm : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Nat.cast_sub (by omega)
        rw [hab]; push_cast; rw [hbm]; nlinarith only [hstep1]
    have heq : W05 g F h - δ = F - ((h : ℤ) - g 0 - g 4) := by unfold W05; omega
    rw [heq] at hsub
    exact ((hS.symmetric _).mp h04_mem) hsub
  exact ⟨⟨a, by rw [hab, hb0]; simp⟩, hc2, hrv5, hsz⟩

/-- Shared contradiction: if `h₂ = h₁ + k * g r` (`k ≥ 1`), `5 ≤ |V_{h₁}|`, and `r`'s component
in `G_{h₂}` has size `≤ 4`, contradiction! -/
private theorem shift_gen_comp_contra {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h₁ h₂ k : ℕ} {r : Fin 6}
    (hk : 1 ≤ k) (hshift : h₂ = h₁ + k * g r)
    (hV1 : 5 ≤ (rosalesVerts g h₁).card)
    (hsz2 : ∀ A ∈ compPartition g h₂, r ∈ A → A.card ≤ 4) : False := by
  have hkm : (k - 1) * g r ∈ H := by
    induction (k - 1) with
    | zero => simp [H.zero_mem]
    | succ m ih => rw [Nat.succ_mul]; exact H.add_mem ih (hS.gen_mem r)
  have hh1_mem : h₁ ∈ H := by
    have hne : (rosalesVerts g h₁).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hne
    classical
    simp only [rosalesVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [signedDivisorFace_singleton_iff, hS.generates] at hv
    obtain ⟨m, hm, hmeq⟩ := hv
    have : h₁ = m + g v := by omega
    rw [this]; exact H.add_mem hm (hS.gen_mem v)
  have hrf : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h₂ {r} := by
    rw [signedDivisorFace_singleton_iff, hS.generates]
    refine ⟨h₁ + (k - 1) * g r, H.add_mem hh1_mem hkm, ?_⟩
    have : (k - 1) * g r + g r = k * g r := by cases k with | zero => omega | succ n => simp [Nat.succ_mul]
    omega
  set C := (GeneratorGraph.graph g h₂).connectedComponentMk ⟨r, hrf⟩
  have hCmem := compVertices_mem_compPartition g h₂ C
  have hrC : r ∈ compVertices g h₂ C := mem_compVertices_of_reachable (SimpleGraph.Reachable.rfl)
  have hsub : rosalesVerts g h₁ ⊆ compVertices g h₂ C := by
    intro v hv
    by_cases hvr : v = r
    · subst hvr; exact hrC
    · classical
      simp only [rosalesVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [signedDivisorFace_singleton_iff, hS.generates] at hv
      obtain ⟨m, hm, hmeq⟩ := hv
      have hface_vr : IntMem H ((h₂ : ℤ) - g v - g r) := by
        refine ⟨m + (k - 1) * g r, H.add_mem hm hkm, ?_⟩
        have : (k - 1) * g r + g r = k * g r := by cases k with | zero => omega | succ n => simp [Nat.succ_mul]
        omega
      have hvf : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h₂ {v} := by
        rw [signedDivisorFace_singleton_iff, hS.generates]
        obtain ⟨t, ht, hteq⟩ := hface_vr
        exact ⟨t + g r, H.add_mem ht (hS.gen_mem r), by omega⟩
      have hadj : (GeneratorGraph.graph g h₂).Adj ⟨r, hrf⟩ ⟨v, hvf⟩ := by
        refine ⟨fun heq => hvr (congrArg Subtype.val heq).symm, ?_⟩
        rw [signedDivisorFace_pair_iff _ g h₂ (Ne.symm hvr), hS.generates]
        have : (h₂ : ℤ) - g r - g v = (h₂ : ℤ) - g v - g r := by ring
        rwa [this]
      exact mem_compVertices_of_reachable hadj.reachable
  have hle := Finset.card_le_card hsub
  have hle4 := hsz2 (compVertices g h₂ C) hCmem hrC
  omega

/-- Single four-sum target budget: `P_{05} ∪ U_{05, 3} ∪ U_{05, 2}` contributes `≤ 2` to `ρ(H)`. -/
private theorem target05_budget_le_2 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    rhoContrib g hc (fun h => InP05 g h ∨ InU05_3 g h ∨ InU05_2 g h) ≤ 2 := by
  have huniq3 : ∀ h₁ h₂, (InP05 g h₁ ∨ InU05_3 g h₁) → (InP05 g h₂ ∨ InU05_3 g h₂) → h₁ = h₂ := by
    intro h₁ h₂ hh₁ hh₂
    have getB : ∀ h, (InP05 g h ∨ InU05_3 g h) →
        ∃ β : ℕ, W05 g F h = (β * g 3 : ℕ) ∧ (β ≥ 1 → 5 ≤ (rosalesVerts g h).card) ∧
          (∀ A ∈ compPartition g h, 3 ∈ A → A.card ≤ 4) := by
      intro h hh
      rcases hh with hp | hu
      · obtain ⟨h0, _, hsz⟩ := P05_props hS hp
        exact ⟨0, by simpa using h0, fun h1 => by omega, fun A hA h3 => (hsz A hA).1 h3 |>.trans (by omega)⟩
      · obtain ⟨⟨β, hβ⟩, _, hv5, hsz⟩ := U05_3_props hS hu
        exact ⟨β, hβ, fun _ => hv5, hsz⟩
    obtain ⟨β₁, hβ₁, hv₁, hsz₁⟩ := getB h₁ hh₁
    obtain ⟨β₂, hβ₂, hv₂, hsz₂⟩ := getB h₂ hh₂
    by_contra hne
    have hβne : β₁ ≠ β₂ := by
      intro heq; apply hne
      unfold W05 at hβ₁ hβ₂; rw [heq] at hβ₁; omega
    rcases Nat.lt_or_gt_of_ne hβne with hlt | hgt
    · have hshift : h₁ = h₂ + (β₂ - β₁) * g 3 := by
        unfold W05 at hβ₁ hβ₂
        have : (β₂ - β₁) * g 3 + β₁ * g 3 = β₂ * g 3 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      exact shift_gen_comp_contra hS (k := β₂ - β₁) (r := 3) (by omega) hshift (hv₂ (by omega)) hsz₁
    · have hshift : h₂ = h₁ + (β₁ - β₂) * g 3 := by
        unfold W05 at hβ₁ hβ₂
        have : (β₁ - β₂) * g 3 + β₂ * g 3 = β₁ * g 3 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      exact shift_gen_comp_contra hS (k := β₁ - β₂) (r := 3) (by omega) hshift (hv₁ (by omega)) hsz₂
  have huniq2 : ∀ h₁ h₂, (InP05 g h₁ ∨ InU05_2 g h₁) → (InP05 g h₂ ∨ InU05_2 g h₂) → h₁ = h₂ := by
    intro h₁ h₂ hh₁ hh₂
    have getA : ∀ h, (InP05 g h ∨ InU05_2 g h) →
        ∃ α : ℕ, W05 g F h = (α * g 2 : ℕ) ∧ (α ≥ 1 → 5 ≤ (rosalesVerts g h).card) ∧
          (∀ A ∈ compPartition g h, 2 ∈ A → A.card ≤ 4) := by
      intro h hh
      rcases hh with hp | hu
      · obtain ⟨h0, _, hsz⟩ := P05_props hS hp
        exact ⟨0, by simpa using h0, fun h1 => by omega, fun A hA h2 => (hsz A hA).2 h2 |>.trans (by omega)⟩
      · obtain ⟨⟨α, hα⟩, _, hv5, hsz⟩ := U05_2_props hS hu
        exact ⟨α, hα, fun _ => hv5, hsz⟩
    obtain ⟨α₁, hα₁, hv₁, hsz₁⟩ := getA h₁ hh₁
    obtain ⟨α₂, hα₂, hv₂, hsz₂⟩ := getA h₂ hh₂
    by_contra hne
    have hαne : α₁ ≠ α₂ := by
      intro heq; apply hne
      unfold W05 at hα₁ hα₂; rw [heq] at hα₁; omega
    rcases Nat.lt_or_gt_of_ne hαne with hlt | hgt
    · have hshift : h₁ = h₂ + (α₂ - α₁) * g 2 := by
        unfold W05 at hα₁ hα₂
        have : (α₂ - α₁) * g 2 + α₁ * g 2 = α₂ * g 2 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      exact shift_gen_comp_contra hS (k := α₂ - α₁) (r := 2) (by omega) hshift (hv₂ (by omega)) hsz₁
    · have hshift : h₂ = h₁ + (α₁ - α₂) * g 2 := by
        unfold W05 at hα₁ hα₂
        have : (α₁ - α₂) * g 2 + α₂ * g 2 = α₁ * g 2 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      exact shift_gen_comp_contra hS (k := α₁ - α₂) (r := 2) (by omega) hshift (hv₁ (by omega)) hsz₂
  classical
  rw [rhoContrib_eq_sum]
  set S := (bettiFinset g hc).filter (fun h => InP05 g h ∨ InU05_3 g h ∨ InU05_2 g h)
  by_cases hexP : ∃ h₀, InP05 g h₀
  · obtain ⟨h₀, hh₀⟩ := hexP
    have hsub : S ⊆ {h₀} := by
      intro h hh
      rw [Finset.mem_singleton]
      rcases (Finset.mem_filter.mp hh).2 with hp | hu3 | hu2
      · exact huniq3 h h₀ (Or.inl hp) (Or.inl hh₀)
      · exact huniq3 h h₀ (Or.inr hu3) (Or.inl hh₀)
      · exact huniq2 h h₀ (Or.inr hu2) (Or.inl hh₀)
    have hle := Finset.sum_le_sum_of_subset (f := fun h => compCount g h - 1) hsub
    rw [Finset.sum_singleton] at hle
    have hc3 := (P05_props hS hh₀).2.1
    omega
  · push Not at hexP
    set S3 := (bettiFinset g hc).filter (InU05_3 g)
    set S2 := (bettiFinset g hc).filter (InU05_2 g)
    have hsub : S ⊆ S3 ∪ S2 := by
      intro h hh
      have hf := Finset.mem_filter.mp hh
      simp only [S3, S2, Finset.mem_union, Finset.mem_filter]
      rcases hf.2 with hp | hu3 | hu2
      · exact absurd hp (hexP h)
      · exact Or.inl ⟨hf.1, hu3⟩
      · exact Or.inr ⟨hf.1, hu2⟩
    have hcS3 : S3.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
      huniq3 a b (Or.inr (Finset.mem_filter.mp ha).2) (Or.inr (Finset.mem_filter.mp hb).2)
    have hcS2 : S2.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
      huniq2 a b (Or.inr (Finset.mem_filter.mp ha).2) (Or.inr (Finset.mem_filter.mp hb).2)
    have hs3 : ∑ h ∈ S3, (compCount g h - 1) ≤ 1 := by
      calc ∑ h ∈ S3, (compCount g h - 1)
          ≤ ∑ _h ∈ S3, 1 := Finset.sum_le_sum fun h hh => by
              have := (U05_3_props hS (Finset.mem_filter.mp hh).2).2.1; omega
        _ = S3.card := by simp
        _ ≤ 1 := hcS3
    have hs2 : ∑ h ∈ S2, (compCount g h - 1) ≤ 1 := by
      calc ∑ h ∈ S2, (compCount g h - 1)
          ≤ ∑ _h ∈ S2, 1 := Finset.sum_le_sum fun h hh => by
              have := (U05_2_props hS (Finset.mem_filter.mp hh).2).2.1; omega
        _ = S2.card := by simp
        _ ≤ 1 := hcS2
    have hunion := Finset.sum_union_inter (s₁ := S3) (s₂ := S2) (f := fun h => compCount g h - 1)
    have hle := Finset.sum_le_sum_of_subset (f := fun h => compCount g h - 1) hsub
    omega

/-- `rhoContrib` is invariant under `S₃` pair permutations (`flip = false`). -/
private theorem rhoContrib_perm_eq {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g)))
    (σ : Equiv.Perm (Fin 3)) (P : ℕ → Prop) :
    rhoContrib g hc P =
      rhoContrib (g ∘ symPerm σ false) (by rwa [range_comp_symPerm]) P := by
  classical
  have hS' := sixConstantStep_perm hS σ
  have hc' : HasConductor (AddSubmonoid.closure (Set.range (g ∘ symPerm σ false))) := by
    rwa [range_comp_symPerm]
  rw [rhoContrib_eq_sum, rhoContrib_eq_sum]
  have hcc : ∀ h, compCount (g ∘ symPerm σ false) h = compCount g h := fun h => by
    rw [← compPartition_card_eq_compCount, ← compPartition_card_eq_compCount,
      compPartition_perm_eq g σ false h]
    unfold actPartition
    exact (Finset.card_image_of_injective _ (Finset.image_injective (symPerm σ false).injective)).symm
  have hbf : bettiFinset g hc = bettiFinset (g ∘ symPerm σ false) hc' := by
    ext h
    rw [mem_bettiFinset_iff hS.gen_pos hc, mem_bettiFinset_iff hS'.gen_pos hc']
    simp only [IsBetti, hcc]
  rw [hbf]
  exact Finset.sum_congr rfl fun h _ => by rw [hcc]

private theorem isSpecialFourSum_perm {g : Fin 6 → ℕ} {H : AddSubmonoid ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (σ : Equiv.Perm (Fin 3)) (h : ℕ) :
    IsSpecialFourSum (g ∘ symPerm σ false) h ↔ IsSpecialFourSum g h := by
  have h0 : g 1 = g 0 + δ := hS.step 0
  have h1 : g 3 = g 2 + δ := hS.step 1
  have h2 : g 5 = g 4 + δ := hS.step 2
  have hσ := mem_s3Perms σ
  simp only [s3Perms, List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [IsSpecialFourSum, Function.comp_apply]
  all_goals
    simp only [show symPerm 1 false 0 = 0 by decide, show symPerm 1 false 2 = 2 by decide,
      show symPerm 1 false 3 = 3 by decide, show symPerm 1 false 5 = 5 by decide,
      show symPerm (Equiv.swap 0 1) false 0 = 2 by decide, show symPerm (Equiv.swap 0 1) false 2 = 0 by decide,
      show symPerm (Equiv.swap 0 1) false 3 = 1 by decide, show symPerm (Equiv.swap 0 1) false 5 = 5 by decide,
      show symPerm (Equiv.swap 0 2) false 0 = 4 by decide, show symPerm (Equiv.swap 0 2) false 2 = 2 by decide,
      show symPerm (Equiv.swap 0 2) false 3 = 3 by decide, show symPerm (Equiv.swap 0 2) false 5 = 1 by decide,
      show symPerm (Equiv.swap 1 2) false 0 = 0 by decide, show symPerm (Equiv.swap 1 2) false 2 = 4 by decide,
      show symPerm (Equiv.swap 1 2) false 3 = 5 by decide, show symPerm (Equiv.swap 1 2) false 5 = 3 by decide,
      show symPerm (Equiv.swap 0 1 * Equiv.swap 1 2) false 0 = 2 by decide,
      show symPerm (Equiv.swap 0 1 * Equiv.swap 1 2) false 2 = 4 by decide,
      show symPerm (Equiv.swap 0 1 * Equiv.swap 1 2) false 3 = 5 by decide,
      show symPerm (Equiv.swap 0 1 * Equiv.swap 1 2) false 5 = 1 by decide,
      show symPerm (Equiv.swap 1 2 * Equiv.swap 0 1) false 0 = 4 by decide,
      show symPerm (Equiv.swap 1 2 * Equiv.swap 0 1) false 2 = 0 by decide,
      show symPerm (Equiv.swap 1 2 * Equiv.swap 0 1) false 3 = 1 by decide,
      show symPerm (Equiv.swap 1 2 * Equiv.swap 0 1) false 5 = 3 by decide]
    try (constructor <;> intro hh <;> omega)

theorem proposition_3_2_unified6_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    rhoContrib g hc (fun h => IsSingletonFree g h ∧ ¬ IsSpecialFourSum g h ∧
      InWitnessOrbits g h) ≤ 6 := by
  let T (τ : Equiv.Perm (Fin 3)) (h : ℕ) : Prop :=
    let g' := g ∘ symPerm τ false
    InP05 g' h ∨ InU05_3 g' h ∨ InU05_2 g' h
  have hcov : ∀ h, IsBetti g h → (IsSingletonFree g h ∧ ¬ IsSpecialFourSum g h ∧ InWitnessOrbits g h) →
      T 1 h ∨ T (Equiv.swap 1 2) h ∨ T (Equiv.swap 0 1) h := by
    intro h _ ⟨_, hnots, R, hR, σ, flip, hact⟩
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check_witness_slots_cover R hR) σ (mem_s3Perms σ)) flip (by cases flip <;> simp)
    simp only [List.any_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨τ, hτ, Q, hQ, hQeq⟩ := hchk
    have hpQ : compPartition (g ∘ symPerm τ false) h = Q :=
      (compPartition_eq_act_iff g τ false Q h).mp (hact.symm.trans hQeq.symm)
    have hnots' : ¬ IsSpecialFourSum (g ∘ symPerm τ false) h := by
      rwa [isSpecialFourSum_perm hS τ h]
    have hQcases : Q ∈ P05_slots ∨ Q ∈ U05_3_slots ∨ Q ∈ U05_2_slots := by
      simp only [List.mem_append] at hQ; tauto
    rcases hQcases with hP | hU3 | hU2
    · simp only [P05_slots, List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl
      · simp only [targetPerms, List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl | rfl
        · exact Or.inl (Or.inl ⟨hnots', Or.inl hpQ⟩)
        · exact Or.inr (Or.inl (Or.inl ⟨hnots', Or.inl hpQ⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hnots', Or.inl hpQ⟩))
      · simp only [targetPerms, List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl | rfl
        · exact Or.inl (Or.inl ⟨hnots', Or.inr (Or.inl hpQ)⟩)
        · exact Or.inr (Or.inl (Or.inl ⟨hnots', Or.inr (Or.inl hpQ)⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hnots', Or.inr (Or.inl hpQ)⟩))
      · -- `{{0, 2, 4}, {1, 3, 5}}`: invariant under all `τ`, route by pigeonhole!
        have hp_orig : compPartition g h = {{0, 2, 4}, {1, 3, 5}} := by
          rw [compPartition_perm_eq g τ false h, hpQ]
          simp only [targetPerms, List.mem_cons, List.not_mem_nil, or_false] at hτ
          rcases hτ with rfl | rfl | rfl <;> decide
        have hedge_perm : ∀ (π : Equiv.Perm (Fin 3)) (u v : Fin 6),
            hasRosalesEdge g h (symPerm π false u) (symPerm π false v) →
            hasRosalesEdge (g ∘ symPerm π false) h u v := by
          intro π u v he
          have huv : u ≠ v := fun hEq => he.1 (congrArg _ hEq)
          exact ⟨huv, (face_pair_comp g (symPerm π false) h huv).mpr he.2⟩
        rcases three_three_pigeonhole hp_orig with ⟨e04, e15⟩ | ⟨e02, e13⟩ | ⟨e24, e35⟩
        · refine Or.inl (Or.inl ⟨by rwa [isSpecialFourSum_perm hS 1 h], Or.inr (Or.inr ⟨?_, ?_, ?_⟩)⟩)
          · exact (compPartition_eq_act_iff g 1 false {{0, 2, 4}, {1, 3, 5}} h).mp (by rw [hp_orig]; decide)
          · exact hedge_perm 1 0 4 (by simpa [show symPerm 1 false 0 = 0 by decide, show symPerm 1 false 4 = 4 by decide] using e04)
          · exact hedge_perm 1 1 5 (by simpa [show symPerm 1 false 1 = 1 by decide, show symPerm 1 false 5 = 5 by decide] using e15)
        · refine Or.inr (Or.inl (Or.inl ⟨by rwa [isSpecialFourSum_perm hS (Equiv.swap 1 2) h], Or.inr (Or.inr ⟨?_, ?_, ?_⟩)⟩))
          · exact (compPartition_eq_act_iff g (Equiv.swap 1 2) false {{0, 2, 4}, {1, 3, 5}} h).mp (by rw [hp_orig]; decide)
          · exact hedge_perm (Equiv.swap 1 2) 0 4 (by simpa [show symPerm (Equiv.swap 1 2) false 0 = 0 by decide, show symPerm (Equiv.swap 1 2) false 4 = 2 by decide] using e02)
          · exact hedge_perm (Equiv.swap 1 2) 1 5 (by simpa [show symPerm (Equiv.swap 1 2) false 1 = 1 by decide, show symPerm (Equiv.swap 1 2) false 5 = 3 by decide] using e13)
        · refine Or.inr (Or.inr (Or.inl ⟨by rwa [isSpecialFourSum_perm hS (Equiv.swap 0 1) h], Or.inr (Or.inr ⟨?_, ?_, ?_⟩)⟩))
          · exact (compPartition_eq_act_iff g (Equiv.swap 0 1) false {{0, 2, 4}, {1, 3, 5}} h).mp (by rw [hp_orig]; decide)
          · exact hedge_perm (Equiv.swap 0 1) 0 4 (by simpa [show symPerm (Equiv.swap 0 1) false 0 = 2 by decide, show symPerm (Equiv.swap 0 1) false 4 = 4 by decide] using e24)
          · exact hedge_perm (Equiv.swap 0 1) 1 5 (by simpa [show symPerm (Equiv.swap 0 1) false 1 = 3 by decide, show symPerm (Equiv.swap 0 1) false 5 = 5 by decide] using e35)
    · simp only [targetPerms, List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl | rfl
      · exact Or.inl (Or.inr (Or.inl ⟨hnots', hpQ ▸ hU3⟩))
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hnots', hpQ ▸ hU3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hnots', hpQ ▸ hU3⟩)))
    · simp only [targetPerms, List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl | rfl
      · exact Or.inl (Or.inr (Or.inr ⟨hnots', hpQ ▸ hU2⟩))
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨hnots', hpQ ▸ hU2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hnots', hpQ ▸ hU2⟩)))
  have hle := rhoContrib_mono g hc hcov hS.gen_pos
  have h1 := rhoContrib_or_le g hc (T 1) (fun h => T (Equiv.swap 1 2) h ∨ T (Equiv.swap 0 1) h)
  have h2 := rhoContrib_or_le g hc (T (Equiv.swap 1 2)) (T (Equiv.swap 0 1))
  have hb1 : rhoContrib g hc (T 1) ≤ 2 := by
    rw [rhoContrib_perm_eq hS hc 1]
    exact target05_budget_le_2 (sixConstantStep_perm hS 1) _
  have hb2 : rhoContrib g hc (T (Equiv.swap 1 2)) ≤ 2 := by
    rw [rhoContrib_perm_eq hS hc (Equiv.swap 1 2)]
    exact target05_budget_le_2 (sixConstantStep_perm hS (Equiv.swap 1 2)) _
  have hb3 : rhoContrib g hc (T (Equiv.swap 0 1)) ≤ 2 := by
    rw [rhoContrib_perm_eq hS hc (Equiv.swap 0 1)]
    exact target05_budget_le_2 (sixConstantStep_perm hS (Equiv.swap 0 1)) _
  omega

/-! ### Proposition 3.3(1): Orbit `{0, 2} | {1, 5}` (`≤ 2` per slot, `≤ 12` total) -/

private theorem slot_02_15_contra_ord {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ)
    (h₁ h₂ h₃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℕ)
    (hp₁ : compPartition g h₁ = {{0, 2}, {1, 5}})
    (hp₂ : compPartition g h₂ = {{0, 2}, {1, 5}})
    (hp₃ : compPartition g h₃ = {{0, 2}, {1, 5}})
    (h12 : h₁ ≠ h₂)
    (ha1 : 1 ≤ a₁) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hd1 : 1 ≤ d₁)
    (h1ab : h₁ = a₁ * g 0 + b₁ * g 2) (h1cd : h₁ = c₁ * g 1 + d₁ * g 5)
    (ha2 : 1 ≤ a₂) (hb2 : 1 ≤ b₂) (hc2 : 1 ≤ c₂) (hd2 : 1 ≤ d₂)
    (h2ab : h₂ = a₂ * g 0 + b₂ * g 2) (h2cd : h₂ = c₂ * g 1 + d₂ * g 5)
    (ha3 : 1 ≤ a₃) (hb3 : 1 ≤ b₃) (hc3 : 1 ≤ c₃) (hd3 : 1 ≤ d₃)
    (h3ab : h₃ = a₃ * g 0 + b₃ * g 2) (h3cd : h₃ = c₃ * g 1 + d₃ * g 5)
    (ha12 : a₁ < a₂) (ha23 : a₂ < a₃) (hb32 : b₃ < b₂) (hb21 : b₂ < b₁) : False := by
  have hstep0 : g 1 = g 0 + δ := hS.step 0
  have hstep1 : g 3 = g 2 + δ := hS.step 1
  have hstep2 : g 5 = g 4 + δ := hS.step 2
  have hmul_mem : ∀ (k : ℕ) (i : Fin 6), k * g i ∈ H := fun k i => by
    induction k with | zero => simp [H.zero_mem] | succ m ih => rw [Nat.succ_mul]; exact H.add_mem ih (hS.gen_mem i)
  -- Construct `U_k = F - h_k + g 3 = α_k g 0 + β_k g 4` and corner `Q_k ∈ Z_DN (F + δ)`
  have hU : ∀ (h a b c d : ℕ), compPartition g h = {{0, 2}, {1, 5}} →
      1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → h = a * g 0 + b * g 2 → h = c * g 1 + d * g 5 →
      ∃ α β : ℕ, F - (h : ℤ) + g 3 = (α * g 0 + β * g 4 : ℕ) ∧
        ![a + α, b - 1, β] ∈ Z_DN g (F + δ) ∧
        ![a, b, 0] ∈ I_DN H g δ := by
    intro h a b c d hp ha hb hc' hd' hab hcd
    have hhH : h ∈ H := by rw [hab]; exact H.add_mem (hmul_mem a 0) (hmul_mem b 2)
    have hno3 : ¬ IntMem H ((h : ℤ) - g 3) := by
      rw [← hS.generates]
      exact not_mem_rosales_of_not_in_compPartition fun A hA => by
        rw [hp, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl <;> decide
    have hUmem : IntMem H (F - (h : ℤ) + g 3) := by
      have := hS.symmetric.complement_of_gap hno3
      have heq : F - ((h : ℤ) - g 3) = F - (h : ℤ) + g 3 := by ring
      rwa [heq] at this
    obtain ⟨u, hu, hueq⟩ := hUmem
    have hh_sub_δ : IntMem H ((h : ℤ) - δ) := by
      refine ⟨g 0 + (c - 1) * g 1 + d * g 5,
        H.add_mem (H.add_mem (hS.gen_mem 0) (hmul_mem (c - 1) 1)) (hmul_mem d 5), ?_⟩
      have : (c - 1) * g 1 + g 1 = c * g 1 := by cases c with | zero => omega | succ n => simp [Nat.succ_mul]
      omega
    have hexcl : ∀ k : Fin 6, k ≠ 0 → k ≠ 4 → ¬ IntMem H ((u : ℤ) - g k) := by
      intro k hk0 hk4 hmk
      have hkc : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5 := by fin_cases k <;> simp_all
      rcases hkc with rfl | rfl | rfl | rfl
      · have hm1 : IntMem H ((h : ℤ) - g 2 + g 0) := by
          refine ⟨(a + 1) * g 0 + (b - 1) * g 2, H.add_mem (hmul_mem _ 0) (hmul_mem _ 2), ?_⟩
          have : (b - 1) * g 2 + g 2 = b * g 2 := by cases b with | zero => omega | succ n => simp [Nat.succ_mul]
          have : (a + 1) * g 0 = a * g 0 + g 0 := by ring
          omega
        have heq : (u : ℤ) - g 1 = F - ((h : ℤ) - g 2 + g 0) := by omega
        rw [heq] at hmk; exact ((hS.symmetric _).mp hm1) hmk
      · have heq : (u : ℤ) - g 2 = F - ((h : ℤ) - δ) := by omega
        rw [heq] at hmk; exact ((hS.symmetric _).mp hh_sub_δ) hmk
      · have heq : (u : ℤ) - g 3 = F - (h : ℤ) := by omega
        rw [heq] at hmk; exact ((hS.symmetric _).mp ⟨h, hhH, rfl⟩) hmk
      · have hm5 : IntMem H ((h : ℤ) - g 2 + g 4) := by
          refine ⟨a * g 0 + (b - 1) * g 2 + g 4,
            H.add_mem (H.add_mem (hmul_mem _ 0) (hmul_mem _ 2)) (hS.gen_mem 4), ?_⟩
          have : (b - 1) * g 2 + g 2 = b * g 2 := by cases b with | zero => omega | succ n => simp [Nat.succ_mul]
          omega
        have heq : (u : ℤ) - g 5 = F - ((h : ℤ) - g 2 + g 4) := by omega
        rw [heq] at hmk; exact ((hS.symmetric _).mp hm5) hmk
    obtain ⟨α, β, hurep⟩ := rep_two_gens_of_excludes hS hu hexcl
    refine ⟨α, β, by rw [← hueq, hurep], ?_, ?_⟩
    · change (dot3 ![a + α, b - 1, β] (gDn g) : ℤ) = F + δ
      simp only [dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have : (b - 1) * g 2 + g 2 = b * g 2 := by cases b with | zero => omega | succ n => simp [Nat.succ_mul]
      have : (a + α) * g 0 = a * g 0 + α * g 0 := by ring
      omega
    · change IntMem H (W_DN g δ ![a, b, 0])
      have : W_DN g δ ![a, b, 0] = (h : ℤ) - δ := by
        simp only [W_DN, dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
        omega
      rwa [this]
  obtain ⟨α₁, β₁, hU1, hQ1, _⟩ := hU h₁ a₁ b₁ c₁ d₁ hp₁ ha1 hb1 hc1 hd1 h1ab h1cd
  obtain ⟨α₂, β₂, hU2, hQ2, hI2⟩ := hU h₂ a₂ b₂ c₂ d₂ hp₂ ha2 hb2 hc2 hd2 h2ab h2cd
  obtain ⟨_, _, _, _, hI3⟩ := hU h₃ a₃ b₃ c₃ d₃ hp₃ ha3 hb3 hc3 hd3 h3ab h3cd
  have hdisj := (proposition_2_4_z3dual_proved hS).1.2
  have hu1_lt : a₁ + α₁ < a₂ := by
    by_contra hge
    have hD : ![a₂, b₂, 0] ∈ D_DN g F δ := ⟨![a₁ + α₁, b₁ - 1, β₁], hQ1, fun i => by
      fin_cases i <;> simp <;> omega⟩
    exact (hdisj ![a₂, b₂, 0]).1 hI2 hD
  have hu2_lt : a₂ + α₂ < a₃ := by
    by_contra hge
    have hD : ![a₃, b₃, 0] ∈ D_DN g F δ := ⟨![a₂ + α₂, b₂ - 1, β₂], hQ2, fun i => by
      fin_cases i <;> simp <;> omega⟩
    exact (hdisj ![a₃, b₃, 0]).1 hI3 hD
  set u₁ := a₁ + α₁
  set u₂ := a₂ + α₂
  have hdiff : ((u₂ : ℤ) - u₁) * g 0 + ((β₂ : ℤ) - β₁) * g 4 = ((b₁ : ℤ) - b₂) * g 2 := by
    have h1z : (h₁ : ℤ) = (a₁ : ℤ) * g 0 + (b₁ : ℤ) * g 2 := by exact_mod_cast h1ab
    have h2z : (h₂ : ℤ) = (a₂ : ℤ) * g 0 + (b₂ : ℤ) * g 2 := by exact_mod_cast h2ab
    have hu1z : (u₁ : ℤ) = (a₁ : ℤ) + α₁ := by simp [u₁]
    have hu2z : (u₂ : ℤ) = (a₂ : ℤ) + α₂ := by simp [u₂]
    push_cast at hU1 hU2
    nlinarith only [hU1, hU2, h1z, h2z, hu1z, hu2z]
  rcases Nat.lt_trichotomy β₁ β₂ with hβlt | hβeq | hβgt
  · -- β₂ > β₁: substitute `(b₁ - b₂) g 2` into `h₁` → `h₁ - g 4 ∈ H`!
    have h4mem : IntMem H ((h₁ : ℤ) - g 4) := by
      refine ⟨(a₁ + (u₂ - u₁)) * g 0 + b₂ * g 2 + (β₂ - β₁ - 1) * g 4,
        H.add_mem (H.add_mem (hmul_mem _ 0) (hmul_mem _ 2)) (hmul_mem _ 4), ?_⟩
      have h1z : (h₁ : ℤ) = (a₁ : ℤ) * g 0 + (b₁ : ℤ) * g 2 := by exact_mod_cast h1ab
      have hsub1 : ((β₂ - β₁ - 1 : ℕ) : ℤ) = (β₂ : ℤ) - β₁ - 1 := by omega
      have hsubu : ((u₂ - u₁ : ℕ) : ℤ) = (u₂ : ℤ) - u₁ := Nat.cast_sub (by omega)
      push_cast
      rw [hsub1, hsubu]
      nlinarith only [hdiff, h1z]
    have hno4 : ¬ IntMem H ((h₁ : ℤ) - g 4) := by
      rw [← hS.generates]
      exact not_mem_rosales_of_not_in_compPartition fun A hA => by
        rw [hp₁, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl <;> decide
    exact hno4 h4mem
  · -- β₁ = β₂: `h₁ - h₂ = (α₂ - α₁) g 0` mixes `{0, 2}` and `{1, 5}`!
    subst hβeq
    have hαne : α₁ ≠ α₂ := by
      intro heq; apply h12; push_cast at hU1 hU2; rw [heq] at hU1; omega
    have hno_g0 : ∀ (x y k : ℕ), compPartition g x = {{0, 2}, {1, 5}} →
        compPartition g y = {{0, 2}, {1, 5}} → 1 ≤ k → x = y + k * g 0 → False := by
      intro x y k hpx hpy hk hxy
      have h1y : IntMem H ((y : ℤ) - g 1) :=
        hS.generates ▸ mem_rosales_of_mem_compPartition (by rw [hpy]; simp : ({1, 5} : Finset (Fin 6)) ∈ compPartition g y) (i := 1) (by simp)
      obtain ⟨r, hr, hreq⟩ := h1y
      have hface : IntMem H ((x : ℤ) - g 0 - g 1) := by
        refine ⟨r + (k - 1) * g 0, H.add_mem hr (hmul_mem _ 0), ?_⟩
        have : (k - 1) * g 0 + g 0 = k * g 0 := by cases k with | zero => omega | succ n => simp [Nat.succ_mul]
        omega
      exact no_edge_between_distinct_comps (by rw [hpx]; simp : ({0, 2} : Finset (Fin 6)) ∈ compPartition g x)
        (by rw [hpx]; simp : ({1, 5} : Finset (Fin 6)) ∈ compPartition g x) (by decide) (i := 0) (j := 1) (by simp) (by simp)
        ⟨by decide, by rw [signedDivisorFace_pair_iff _ g x (by decide), hS.generates]; exact hface⟩
    rcases Nat.lt_or_gt_of_ne hαne with hαlt | hαgt
    · have hxy : h₁ = h₂ + (α₂ - α₁) * g 0 := by
        have hz : (((α₂ - α₁) * g 0 : ℕ) : ℤ) + (α₁ : ℤ) * g 0 = (α₂ : ℤ) * g 0 := by
          exact_mod_cast (show (α₂ - α₁) * g 0 + α₁ * g 0 = α₂ * g 0 by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)])
        have h12z : (h₁ : ℤ) = (h₂ : ℤ) + (((α₂ - α₁) * g 0 : ℕ) : ℤ) := by
          push_cast at hU1 hU2 hz ⊢; linarith only [hU1, hU2, hz]
        exact_mod_cast h12z
      exact hno_g0 h₁ h₂ (α₂ - α₁) hp₁ hp₂ (by omega) hxy
    · have hxy : h₂ = h₁ + (α₁ - α₂) * g 0 := by
        have hz : (((α₁ - α₂) * g 0 : ℕ) : ℤ) + (α₂ : ℤ) * g 0 = (α₁ : ℤ) * g 0 := by
          exact_mod_cast (show (α₁ - α₂) * g 0 + α₂ * g 0 = α₁ * g 0 by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)])
        have h21z : (h₂ : ℤ) = (h₁ : ℤ) + (((α₁ - α₂) * g 0 : ℕ) : ℤ) := by
          push_cast at hU1 hU2 hz ⊢; linarith only [hU1, hU2, hz]
        exact_mod_cast h21z
      exact hno_g0 h₂ h₁ (α₁ - α₂) hp₂ hp₁ (by omega) hxy
  · -- β₂ < β₁: substitute `(u₂ - u₁) g 0` into `h₃` → `h₃ - g 4 ∈ H`!
    have h4mem : IntMem H ((h₃ : ℤ) - g 4) := by
      refine ⟨(a₃ - (u₂ - u₁)) * g 0 + (b₃ + (b₁ - b₂)) * g 2 + (β₁ - β₂ - 1) * g 4,
        H.add_mem (H.add_mem (hmul_mem _ 0) (hmul_mem _ 2)) (hmul_mem _ 4), ?_⟩
      have h3z : (h₃ : ℤ) = (a₃ : ℤ) * g 0 + (b₃ : ℤ) * g 2 := by exact_mod_cast h3ab
      have hsub1 : ((β₁ - β₂ - 1 : ℕ) : ℤ) = (β₁ : ℤ) - β₂ - 1 := by omega
      have hsub2 : ((a₃ - (u₂ - u₁) : ℕ) : ℤ) = (a₃ : ℤ) - ((u₂ : ℤ) - u₁) := by omega
      have hsub3 : ((b₁ - b₂ : ℕ) : ℤ) = (b₁ : ℤ) - b₂ := Nat.cast_sub (by omega)
      push_cast
      rw [hsub1, hsub2, hsub3]
      nlinarith only [hdiff, h3z]
    have hno4 : ¬ IntMem H ((h₃ : ℤ) - g 4) := by
      rw [← hS.generates]
      exact not_mem_rosales_of_not_in_compPartition fun A hA => by
        rw [hp₃, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl <;> decide
    exact hno4 h4mem

private theorem slot_02_15_card_le_2 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
    {h : ℕ | compPartition g h = {{0, 2}, {1, 5}}}.ncard ≤ 2 := by
  have hstep0 : g 1 = g 0 + δ := hS.step 0
  have hstep1 : g 3 = g 2 + δ := hS.step 1
  have hstep2 : g 5 = g 4 + δ := hS.step 2
  have hc : HasConductor (AddSubmonoid.closure (Set.range g)) := hS.generates.symm ▸ hS.hasConductor
  have hbf := subset_bettiFinset_of_compPartition hS.gen_pos hc
    (Q := fun h => compPartition g h = {{0, 2}, {1, 5}})
    (fun h hh => by rw [← compPartition_card_eq_compCount, hh]; decide)
    (fun h hh => pos_of_compPartition_nonempty hS (by rw [hh]; simp))
  have hfin : {h : ℕ | compPartition g h = {{0, 2}, {1, 5}}}.Finite :=
    (bettiFinset g hc).finite_toSet.subset hbf
  by_contra hgt
  have hcard_fin : 3 ≤ hfin.toFinset.card := by
    have heq := Set.ncard_eq_toFinset_card _ hfin
    rw [heq] at hgt; omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcard_fin
  obtain ⟨x₁, x₂, x₃, hx12, hx13, hx23, ht_eq⟩ := Finset.card_eq_three.mp ht_card
  have hmem : ∀ x ∈ ({x₁, x₂, x₃} : Finset ℕ), compPartition g x = {{0, 2}, {1, 5}} := fun x hx =>
    hfin.mem_toFinset.mp (ht_sub (ht_eq ▸ hx))
  -- Extract `(a, b)` reps on `{0, 2}` and `(c, d)` reps on `{1, 5}`
  have hrep : ∀ h, compPartition g h = {{0, 2}, {1, 5}} →
      ∃ a b c d : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧
        h = a * g 0 + b * g 2 ∧ h = c * g 1 + d * g 5 := by
    intro h hh
    obtain ⟨a, b, ha, hb, hab⟩ := rep_of_two_comp hS (by decide) (by rw [hh]; simp : ({0, 2} : Finset (Fin 6)) ∈ compPartition g h)
    obtain ⟨c, d, hc', hd', hcd⟩ := rep_of_two_comp hS (by decide) (by rw [hh]; simp : ({1, 5} : Finset (Fin 6)) ∈ compPartition g h)
    exact ⟨a, b, c, d, ha, hb, hc', hd', hab, hcd⟩
  have hantichain : ∀ {h₁ h₂ a₁ b₁ a₂ b₂ : ℕ},
      compPartition g h₁ = {{0, 2}, {1, 5}} → compPartition g h₂ = {{0, 2}, {1, 5}} →
      h₁ ≠ h₂ → h₁ = a₁ * g 0 + b₁ * g 2 → h₂ = a₂ * g 0 + b₂ * g 2 →
      (a₁ < a₂ ∧ b₂ < b₁) ∨ (a₂ < a₁ ∧ b₁ < b₂) := by
    intro h₁ h₂ a₁ b₁ a₂ b₂ hp₁ hp₂ hne heq₁ heq₂
    have hno_dom : ∀ {u v au bu av bv : ℕ},
        compPartition g u = {{0, 2}, {1, 5}} → compPartition g v = {{0, 2}, {1, 5}} →
        u ≠ v → u = au * g 0 + bu * g 2 → v = av * g 0 + bv * g 2 →
        au ≤ av → bu ≤ bv → False := by
      intro u v au bu av bv hpu hpv huv hequ heqv ha hb
      have h1u : IntMem H ((u : ℤ) - g 1) :=
        hS.generates ▸ mem_rosales_of_mem_compPartition (by rw [hpu]; simp : ({1, 5} : Finset (Fin 6)) ∈ compPartition g u) (i := 1) (by simp)
      obtain ⟨r, hr, hreq⟩ := h1u
      have hgt_either : au < av ∨ bu < bv := by
        by_contra hnot; have : au = av ∧ bu = bv := by omega
        exact huv (by rw [hequ, heqv, this.1, this.2])
      have hmul_mem : ∀ (k : ℕ) (i : Fin 6), k * g i ∈ H := fun k i => by
        induction k with | zero => simp [H.zero_mem] | succ m ih => rw [Nat.succ_mul]; exact H.add_mem ih (hS.gen_mem i)
      rcases hgt_either with hlt | hlt
      · have hface : IntMem H ((v : ℤ) - g 0 - g 1) := by
          refine ⟨r + (av - au - 1) * g 0 + (bv - bu) * g 2,
            H.add_mem (H.add_mem hr (hmul_mem _ 0)) (hmul_mem _ 2), ?_⟩
          have h1 : (av - au - 1) * g 0 + g 0 + au * g 0 = av * g 0 := by
            have : av - au - 1 + 1 + au = av := by omega
            calc _ = (av - au - 1 + 1 + au) * g 0 := by ring
              _ = av * g 0 := by rw [this]
          have h2 : (bv - bu) * g 2 + bu * g 2 = bv * g 2 := by rw [← Nat.add_mul, Nat.sub_add_cancel hb]
          omega
        exact no_edge_between_distinct_comps (by rw [hpv]; simp : ({0, 2} : Finset (Fin 6)) ∈ compPartition g v)
          (by rw [hpv]; simp : ({1, 5} : Finset (Fin 6)) ∈ compPartition g v) (by decide) (i := 0) (j := 1) (by simp) (by simp)
          ⟨by decide, by rw [signedDivisorFace_pair_iff _ g v (by decide), hS.generates]; exact hface⟩
      · have hface : IntMem H ((v : ℤ) - g 2 - g 1) := by
          refine ⟨r + (av - au) * g 0 + (bv - bu - 1) * g 2,
            H.add_mem (H.add_mem hr (hmul_mem _ 0)) (hmul_mem _ 2), ?_⟩
          have h1 : (av - au) * g 0 + au * g 0 = av * g 0 := by rw [← Nat.add_mul, Nat.sub_add_cancel ha]
          have h2 : (bv - bu - 1) * g 2 + g 2 + bu * g 2 = bv * g 2 := by
            have : bv - bu - 1 + 1 + bu = bv := by omega
            calc _ = (bv - bu - 1 + 1 + bu) * g 2 := by ring
              _ = bv * g 2 := by rw [this]
          omega
        exact no_edge_between_distinct_comps (by rw [hpv]; simp : ({0, 2} : Finset (Fin 6)) ∈ compPartition g v)
          (by rw [hpv]; simp : ({1, 5} : Finset (Fin 6)) ∈ compPartition g v) (by decide) (i := 2) (j := 1) (by simp) (by simp)
          ⟨by decide, by rw [signedDivisorFace_pair_iff _ g v (by decide), hS.generates]; exact hface⟩
    by_cases ha : a₁ < a₂
    · by_cases hb : b₂ < b₁
      · exact Or.inl ⟨ha, hb⟩
      · exact absurd (hno_dom hp₁ hp₂ hne heq₁ heq₂ (by omega) (by omega)) id
    · by_cases ha' : a₂ < a₁
      · by_cases hb' : b₁ < b₂
        · exact Or.inr ⟨ha', hb'⟩
        · exact absurd (hno_dom hp₂ hp₁ hne.symm heq₂ heq₁ (by omega) (by omega)) id
      · by_cases hb : b₁ ≤ b₂
        · exact absurd (hno_dom hp₁ hp₂ hne heq₁ heq₂ (by omega) hb) id
        · exact absurd (hno_dom hp₂ hp₁ hne.symm heq₂ heq₁ (by omega) (by omega)) id
  -- Obtain ordered triple `(h₁, h₂, h₃)` with `a₁ < a₂ < a₃`, `b₁ > b₂ > b₃ ≥ 1`
  obtain ⟨ax1, bx1, cx1, dx1, hax1, hbx1, hcx1, hdx1, hx1ab, hx1cd⟩ := hrep x₁ (hmem x₁ (by simp))
  obtain ⟨ax2, bx2, cx2, dx2, hax2, hbx2, hcx2, hdx2, hx2ab, hx2cd⟩ := hrep x₂ (hmem x₂ (by simp))
  obtain ⟨ax3, bx3, cx3, dx3, hax3, hbx3, hcx3, hdx3, hx3ab, hx3cd⟩ := hrep x₃ (hmem x₃ (by simp))
  have ha12 := hantichain (hmem x₁ (by simp)) (hmem x₂ (by simp)) hx12 hx1ab hx2ab
  have ha13 := hantichain (hmem x₁ (by simp)) (hmem x₃ (by simp)) hx13 hx1ab hx3ab
  have ha23 := hantichain (hmem x₂ (by simp)) (hmem x₃ (by simp)) hx23 hx2ab hx3ab
  rcases ha12 with ⟨a12, b21⟩ | ⟨a21, b12⟩ <;>
  rcases ha13 with ⟨a13, b31⟩ | ⟨a31, b13⟩ <;>
  rcases ha23 with ⟨a23, b32⟩ | ⟨a32, b23⟩
  · exact slot_02_15_contra_ord hS x₁ x₂ x₃ ax1 bx1 cx1 dx1 ax2 bx2 cx2 dx2 ax3 bx3 cx3 dx3 (hmem x₁ (by simp)) (hmem x₂ (by simp)) (hmem x₃ (by simp)) hx12 hax1 hbx1 hcx1 hdx1 hx1ab hx1cd hax2 hbx2 hcx2 hdx2 hx2ab hx2cd hax3 hbx3 hcx3 hdx3 hx3ab hx3cd a12 a23 b32 b21
  · exact slot_02_15_contra_ord hS x₁ x₃ x₂ ax1 bx1 cx1 dx1 ax3 bx3 cx3 dx3 ax2 bx2 cx2 dx2 (hmem x₁ (by simp)) (hmem x₃ (by simp)) (hmem x₂ (by simp)) hx13 hax1 hbx1 hcx1 hdx1 hx1ab hx1cd hax3 hbx3 hcx3 hdx3 hx3ab hx3cd hax2 hbx2 hcx2 hdx2 hx2ab hx2cd a13 a32 b23 b31
  · omega
  · exact slot_02_15_contra_ord hS x₃ x₁ x₂ ax3 bx3 cx3 dx3 ax1 bx1 cx1 dx1 ax2 bx2 cx2 dx2 (hmem x₃ (by simp)) (hmem x₁ (by simp)) (hmem x₂ (by simp)) hx13.symm hax3 hbx3 hcx3 hdx3 hx3ab hx3cd hax1 hbx1 hcx1 hdx1 hx1ab hx1cd hax2 hbx2 hcx2 hdx2 hx2ab hx2cd a31 a12 b21 b13
  · exact slot_02_15_contra_ord hS x₂ x₁ x₃ ax2 bx2 cx2 dx2 ax1 bx1 cx1 dx1 ax3 bx3 cx3 dx3 (hmem x₂ (by simp)) (hmem x₁ (by simp)) (hmem x₃ (by simp)) hx12.symm hax2 hbx2 hcx2 hdx2 hx2ab hx2cd hax1 hbx1 hcx1 hdx1 hx1ab hx1cd hax3 hbx3 hcx3 hdx3 hx3ab hx3cd a21 a13 b31 b12
  · omega
  · exact slot_02_15_contra_ord hS x₂ x₃ x₁ ax2 bx2 cx2 dx2 ax3 bx3 cx3 dx3 ax1 bx1 cx1 dx1 (hmem x₂ (by simp)) (hmem x₃ (by simp)) (hmem x₁ (by simp)) hx23 hax2 hbx2 hcx2 hdx2 hx2ab hx2cd hax3 hbx3 hcx3 hdx3 hx3ab hx3cd hax1 hbx1 hcx1 hdx1 hx1ab hx1cd a23 a31 b13 b32
  · exact slot_02_15_contra_ord hS x₃ x₂ x₁ ax3 bx3 cx3 dx3 ax2 bx2 cx2 dx2 ax1 bx1 cx1 dx1 (hmem x₃ (by simp)) (hmem x₂ (by simp)) (hmem x₁ (by simp)) hx23.symm hax3 hbx3 hcx3 hdx3 hx3ab hx3cd hax2 hbx2 hcx2 hdx2 hx2ab hx2cd hax1 hbx1 hcx1 hdx1 hx1ab hx1cd a32 a21 b12 b23

private theorem check_orbit_02_15_s3 :
    s3Perms.all (fun σ =>
      ([false, true] : List Bool).all fun flip =>
        s3Perms.any fun τ =>
          decide (actPartition τ false {{0, 2}, {1, 5}} = actPartition σ flip {{0, 2}, {1, 5}})) = true := by
  decide

/-! ### Proposition 3.3(2): Combined slots `{0, 1} | {2, 4}` ∪ `{0, 1} | {2, 3, 4}` and mirror (`≤ 2` per slot, `≤ 24` total) -/

private theorem not_special_of_B01_not5 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ}
    (hh : compPartition g h = {{0, 1}, {2, 4}} ∨ compPartition g h = {{0, 1}, {2, 3, 4}}) :
    ¬ IsSpecialFourSum g h := by
  have hstep0 : g 1 = g 0 + δ := hS.step 0
  have hstep1 : g 3 = g 2 + δ := hS.step 1
  have hstep2 : g 5 = g 4 + δ := hS.step 2
  rintro (rfl | rfl | rfl)
  · -- h = g 0 + g 3 = g 1 + g 2: edge (1, 2) contradicts {0, 1} separated from 2
    have hface : IntMem H (((g 0 + g 3 : ℕ) : ℤ) - g 1 - g 2) := ⟨0, H.zero_mem, by omega⟩
    rcases hh with hEq | hEq
    · exact no_edge_between_distinct_comps (by rw [hEq]; simp : ({0, 1} : Finset (Fin 6)) ∈ compPartition g _)
        (by rw [hEq]; simp : ({2, 4} : Finset (Fin 6)) ∈ compPartition g _) (by decide) (i := 1) (j := 2) (by simp) (by simp)
        ⟨by decide, by rw [signedDivisorFace_pair_iff _ g _ (by decide), hS.generates]; exact hface⟩
    · exact no_edge_between_distinct_comps (by rw [hEq]; simp : ({0, 1} : Finset (Fin 6)) ∈ compPartition g _)
        (by rw [hEq]; simp : ({2, 3, 4} : Finset (Fin 6)) ∈ compPartition g _) (by decide) (i := 1) (j := 2) (by simp) (by simp)
        ⟨by decide, by rw [signedDivisorFace_pair_iff _ g _ (by decide), hS.generates]; exact hface⟩
  · -- h = g 0 + g 5 = g 1 + g 4: edge (1, 4) contradicts {0, 1} separated from 4
    have hface : IntMem H (((g 0 + g 5 : ℕ) : ℤ) - g 1 - g 4) := ⟨0, H.zero_mem, by omega⟩
    rcases hh with hEq | hEq
    · exact no_edge_between_distinct_comps (by rw [hEq]; simp : ({0, 1} : Finset (Fin 6)) ∈ compPartition g _)
        (by rw [hEq]; simp : ({2, 4} : Finset (Fin 6)) ∈ compPartition g _) (by decide) (i := 1) (j := 4) (by simp) (by simp)
        ⟨by decide, by rw [signedDivisorFace_pair_iff _ g _ (by decide), hS.generates]; exact hface⟩
    · exact no_edge_between_distinct_comps (by rw [hEq]; simp : ({0, 1} : Finset (Fin 6)) ∈ compPartition g _)
        (by rw [hEq]; simp : ({2, 3, 4} : Finset (Fin 6)) ∈ compPartition g _) (by decide) (i := 1) (j := 4) (by simp) (by simp)
        ⟨by decide, by rw [signedDivisorFace_pair_iff _ g _ (by decide), hS.generates]; exact hface⟩
  · -- h = g 2 + g 5: 5 ∈ V_h contradicts 5 ∉ compPartition
    have h5 : IntMem H (((g 2 + g 5 : ℕ) : ℤ) - g 5) := ⟨g 2, hS.gen_mem 2, by omega⟩
    rw [← hS.generates] at h5
    exact not_mem_rosales_of_not_in_compPartition (fun A hA => by
      rcases hh with hEq | hEq <;> rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hA <;>
        rcases hA with rfl | rfl <;> decide) h5

private theorem not_special_of_B01_not4 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ}
    (hh : compPartition g h = {{0, 1}, {3, 5}} ∨ compPartition g h = {{0, 1}, {2, 3, 5}}) :
    ¬ IsSpecialFourSum g h := by
  have hstep0 : g 1 = g 0 + δ := hS.step 0
  have hstep1 : g 3 = g 2 + δ := hS.step 1
  have hstep2 : g 5 = g 4 + δ := hS.step 2
  rintro (rfl | rfl | rfl)
  · have hface : IntMem H (((g 0 + g 3 : ℕ) : ℤ) - g 0 - g 3) := ⟨0, H.zero_mem, by omega⟩
    rcases hh with hEq | hEq
    · exact no_edge_between_distinct_comps (by rw [hEq]; simp : ({0, 1} : Finset (Fin 6)) ∈ compPartition g _)
        (by rw [hEq]; simp : ({3, 5} : Finset (Fin 6)) ∈ compPartition g _) (by decide) (i := 0) (j := 3) (by simp) (by simp)
        ⟨by decide, by rw [signedDivisorFace_pair_iff _ g _ (by decide), hS.generates]; exact hface⟩
    · exact no_edge_between_distinct_comps (by rw [hEq]; simp : ({0, 1} : Finset (Fin 6)) ∈ compPartition g _)
        (by rw [hEq]; simp : ({2, 3, 5} : Finset (Fin 6)) ∈ compPartition g _) (by decide) (i := 0) (j := 3) (by simp) (by simp)
        ⟨by decide, by rw [signedDivisorFace_pair_iff _ g _ (by decide), hS.generates]; exact hface⟩
  · have hface : IntMem H (((g 0 + g 5 : ℕ) : ℤ) - g 0 - g 5) := ⟨0, H.zero_mem, by omega⟩
    rcases hh with hEq | hEq
    · exact no_edge_between_distinct_comps (by rw [hEq]; simp : ({0, 1} : Finset (Fin 6)) ∈ compPartition g _)
        (by rw [hEq]; simp : ({3, 5} : Finset (Fin 6)) ∈ compPartition g _) (by decide) (i := 0) (j := 5) (by simp) (by simp)
        ⟨by decide, by rw [signedDivisorFace_pair_iff _ g _ (by decide), hS.generates]; exact hface⟩
    · exact no_edge_between_distinct_comps (by rw [hEq]; simp : ({0, 1} : Finset (Fin 6)) ∈ compPartition g _)
        (by rw [hEq]; simp : ({2, 3, 5} : Finset (Fin 6)) ∈ compPartition g _) (by decide) (i := 0) (j := 5) (by simp) (by simp)
        ⟨by decide, by rw [signedDivisorFace_pair_iff _ g _ (by decide), hS.generates]; exact hface⟩
  · have h4 : IntMem H (((g 2 + g 5 : ℕ) : ℤ) - g 4) := ⟨g 3, hS.gen_mem 3, by omega⟩
    rw [← hS.generates] at h4
    exact not_mem_rosales_of_not_in_compPartition (fun A hA => by
      rcases hh with hEq | hEq <;> rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hA <;>
        rcases hA with rfl | rfl <;> decide) h4

private theorem B01_not5_card_le_2 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
    {h : ℕ | compPartition g h = {{0, 1}, {2, 4}} ∨
             compPartition g h = {{0, 1}, {2, 3, 4}}}.ncard ≤ 2 := by
  have hstep0 : g 1 = g 0 + δ := hS.step 0
  have hstep1 : g 3 = g 2 + δ := hS.step 1
  have hstep2 : g 5 = g 4 + δ := hS.step 2
  set Q : ℕ → Prop := fun h => compPartition g h = {{0, 1}, {2, 4}} ∨ compPartition g h = {{0, 1}, {2, 3, 4}}
  have hc : HasConductor (AddSubmonoid.closure (Set.range g)) := hS.generates.symm ▸ hS.hasConductor
  have hbf := subset_bettiFinset_of_compPartition hS.gen_pos hc (Q := Q)
    (fun h hh => by rcases hh with hEq | hEq <;> rw [← compPartition_card_eq_compCount, hEq] <;> decide)
    (fun h hh => pos_of_compPartition_nonempty hS (by rcases hh with hEq | hEq <;> rw [hEq] <;> simp))
  have hfin : {h : ℕ | Q h}.Finite := (bettiFinset g hc).finite_toSet.subset hbf
  have hmul_mem : ∀ (k : ℕ) (i : Fin 6), k * g i ∈ H := fun k i => by
    induction k with | zero => simp [H.zero_mem] | succ m ih => rw [Nat.succ_mul]; exact H.add_mem ih (hS.gen_mem i)
  have hno_cross01 : ∀ {h : ℕ} (hh : Q h) (u v : Fin 6), u ∈ ({0, 1} : Finset (Fin 6)) →
      v ∈ ({2, 4} : Finset (Fin 6)) → ¬ IntMem H ((h : ℤ) - g u - g v) := by
    intro h hh u v hu hv hm
    have huv : u ≠ v := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
    rcases hh with hEq | hEq
    · exact no_edge_between_distinct_comps (by rw [hEq]; simp : ({0, 1} : Finset (Fin 6)) ∈ compPartition g h)
        (by rw [hEq]; simp : ({2, 4} : Finset (Fin 6)) ∈ compPartition g h) (by decide) hu hv
        ⟨huv, by rw [signedDivisorFace_pair_iff _ g h huv, hS.generates]; exact hm⟩
    · exact no_edge_between_distinct_comps (by rw [hEq]; simp : ({0, 1} : Finset (Fin 6)) ∈ compPartition g h)
        (by rw [hEq]; simp : ({2, 3, 4} : Finset (Fin 6)) ∈ compPartition g h) (by decide) hu
        (by simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl <;> decide)
        ⟨huv, by rw [signedDivisorFace_pair_iff _ g h huv, hS.generates]; exact hm⟩
  have hrep : ∀ {h : ℕ}, Q h →
      ∃ a b c d : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧
        h = a * g 0 + b * g 1 ∧ h = c * g 2 + d * g 4 := by
    intro h hh
    have h01 : ({0, 1} : Finset (Fin 6)) ∈ compPartition g h := by
      rcases hh with hEq | hEq <;> rw [hEq] <;> simp
    obtain ⟨a, b, ha, hb, hab⟩ := rep_of_two_comp hS (by decide) h01
    have hhH : h ∈ H := by rw [hab]; exact H.add_mem (hmul_mem a 0) (hmul_mem b 1)
    have hcd : ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ h = c * g 2 + d * g 4 := by
      rcases hh with hEq | hEq
      · exact rep_of_two_comp hS (by decide) (by rw [hEq]; simp : ({2, 4} : Finset (Fin 6)) ∈ compPartition g h)
      · have h234 : ({2, 3, 4} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
        have hno34 : ¬ hasRosalesEdge g h 3 4 := fun he => by
          have hnots := not_special_of_B01_not5 hS (Or.inr hEq)
          obtain ⟨C, hC, _, h5C, _, _⟩ := lemma_2_1_edge_collapse_proved hS hhH hnots (i := 2) (j := 1) (by decide) (hasRosalesEdge_symm he)
          rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hC
          rcases hC with rfl | rfl <;> simp at h5C
        obtain ⟨w, hw, hwne, he⟩ := exists_neighbor_in_comp h234 (by decide) (u := 4) (by decide)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        have he24 : hasRosalesEdge g h 2 4 := by
          rcases hw with rfl | rfl | rfl
          · exact hasRosalesEdge_symm he
          · exact absurd (hasRosalesEdge_symm he) hno34
          · exact absurd rfl hwne
        have hface : IntMem H ((h : ℤ) - g 2 - g 4) := by
          have := he24.2; rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates] at this; exact this
        obtain ⟨r, hr, hreq⟩ := hface
        have hexcl : ∀ k : Fin 6, k ≠ 2 → k ≠ 4 → ¬ IntMem H ((r : ℤ) - g k) := by
          intro k hk2 hk4 hmk
          have hface_4k : IntMem H ((h : ℤ) - g 4 - g k) := by
            obtain ⟨m, hm, hmeq⟩ := hmk
            refine ⟨m + g 2, H.add_mem hm (hS.gen_mem 2), by omega⟩
          have hkc : k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 5 := by fin_cases k <;> simp_all
          rcases hkc with rfl | rfl | rfl | rfl
          · exact hno_cross01 (Or.inr hEq) 0 4 (by simp) (by simp) (by convert hface_4k using 1; ring)
          · exact hno_cross01 (Or.inr hEq) 1 4 (by simp) (by simp) (by convert hface_4k using 1; ring)
          · apply hno34; refine ⟨by decide, ?_⟩
            rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates]
            convert hface_4k using 1; ring
          · have h5 : IntMem H ((h : ℤ) - g 5) := by
              obtain ⟨m, hm, hmeq⟩ := hface_4k; exact ⟨m + g 4, H.add_mem hm (hS.gen_mem 4), by omega⟩
            rw [← hS.generates] at h5
            exact not_mem_rosales_of_not_in_compPartition (fun A hA => by
              rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hA; rcases hA with rfl | rfl <;> decide) h5
        obtain ⟨c', d', hr_eq⟩ := rep_two_gens_of_excludes hS hr hexcl
        refine ⟨c' + 1, d' + 1, by omega, by omega, ?_⟩
        have : h = r + g 2 + g 4 := by omega
        rw [this, hr_eq]; ring
    obtain ⟨c, d, hc', hd', hcd⟩ := hcd
    exact ⟨a, b, c, d, ha, hb, hc', hd', hab, hcd⟩
  by_contra hgt
  have hcard_fin : 3 ≤ hfin.toFinset.card := by
    have heq := Set.ncard_eq_toFinset_card _ hfin
    rw [heq] at hgt; omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcard_fin
  obtain ⟨x₁, x₂, x₃, hx12, hx13, hx23, ht_eq⟩ := Finset.card_eq_three.mp ht_card
  have hmem : ∀ x ∈ ({x₁, x₂, x₃} : Finset ℕ), Q x := fun x hx => hfin.mem_toFinset.mp (ht_sub (ht_eq ▸ hx))
  have hantichain : ∀ {h₁ h₂ c₁ d₁ c₂ d₂ : ℕ}, Q h₁ → Q h₂ → h₁ ≠ h₂ →
      h₁ = c₁ * g 2 + d₁ * g 4 → h₂ = c₂ * g 2 + d₂ * g 4 →
      (c₁ < c₂ ∧ d₂ < d₁) ∨ (c₂ < c₁ ∧ d₁ < d₂) := by
    intro h₁ h₂ c₁ d₁ c₂ d₂ hq1 hq2 hne h1eq h2eq
    have hno_dom : ∀ {u v cu du cv dv : ℕ}, Q u → Q v → u ≠ v →
        u = cu * g 2 + du * g 4 → v = cv * g 2 + dv * g 4 → cu ≤ cv → du ≤ dv → False := by
      intro u v cu du cv dv hqu hqv huv hueq hveq hc' hd'
      have h0u : IntMem H ((u : ℤ) - g 0) :=
        hS.generates ▸ mem_rosales_of_mem_compPartition
          (by rcases hqu with hEq | hEq <;> rw [hEq] <;> simp : ({0, 1} : Finset (Fin 6)) ∈ compPartition g u) (i := 0) (by simp)
      obtain ⟨r, hr, hreq⟩ := h0u
      have hgt_e : cu < cv ∨ du < dv := by
        by_contra hnot; have : cu = cv ∧ du = dv := by omega
        exact huv (by rw [hueq, hveq, this.1, this.2])
      rcases hgt_e with hlt | hlt
      · apply hno_cross01 hqv 0 2 (by simp) (by simp)
        refine ⟨r + (cv - cu - 1) * g 2 + (dv - du) * g 4,
          H.add_mem (H.add_mem hr (hmul_mem _ 2)) (hmul_mem _ 4), ?_⟩
        have h1 : (cv - cu - 1) * g 2 + g 2 + cu * g 2 = cv * g 2 := by
          have : cv - cu - 1 + 1 + cu = cv := by omega
          calc _ = (cv - cu - 1 + 1 + cu) * g 2 := by ring
            _ = cv * g 2 := by rw [this]
        have h2 : (dv - du) * g 4 + du * g 4 = dv * g 4 := by rw [← Nat.add_mul, Nat.sub_add_cancel hd']
        omega
      · apply hno_cross01 hqv 0 4 (by simp) (by simp)
        refine ⟨r + (cv - cu) * g 2 + (dv - du - 1) * g 4,
          H.add_mem (H.add_mem hr (hmul_mem _ 2)) (hmul_mem _ 4), ?_⟩
        have h1 : (cv - cu) * g 2 + cu * g 2 = cv * g 2 := by rw [← Nat.add_mul, Nat.sub_add_cancel hc']
        have h2 : (dv - du - 1) * g 4 + g 4 + du * g 4 = dv * g 4 := by
          have : dv - du - 1 + 1 + du = dv := by omega
          calc _ = (dv - du - 1 + 1 + du) * g 4 := by ring
            _ = dv * g 4 := by rw [this]
        omega
    by_cases hc' : c₁ < c₂
    · by_cases hd' : d₂ < d₁
      · exact Or.inl ⟨hc', hd'⟩
      · exact absurd (hno_dom hq1 hq2 hne h1eq h2eq (by omega) (by omega)) id
    · by_cases hc'' : c₂ < c₁
      · by_cases hd'' : d₁ < d₂
        · exact Or.inr ⟨hc'', hd''⟩
        · exact absurd (hno_dom hq2 hq1 hne.symm h2eq h1eq (by omega) (by omega)) id
      · by_cases hd' : d₁ ≤ d₂
        · exact absurd (hno_dom hq1 hq2 hne h1eq h2eq (by omega) hd') id
        · exact absurd (hno_dom hq2 hq1 hne.symm h2eq h1eq (by omega) (by omega)) id
  have hcontra_ord : ∀ (h₁ h₂ h₃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℕ),
      Q h₁ → Q h₂ → Q h₃ → h₁ ≠ h₂ →
      1 ≤ a₁ → 1 ≤ b₁ → 1 ≤ c₁ → 1 ≤ d₁ → h₁ = a₁ * g 0 + b₁ * g 1 → h₁ = c₁ * g 2 + d₁ * g 4 →
      1 ≤ a₂ → 1 ≤ b₂ → 1 ≤ c₂ → 1 ≤ d₂ → h₂ = a₂ * g 0 + b₂ * g 1 → h₂ = c₂ * g 2 + d₂ * g 4 →
      1 ≤ a₃ → 1 ≤ b₃ → 1 ≤ c₃ → 1 ≤ d₃ → h₃ = a₃ * g 0 + b₃ * g 1 → h₃ = c₃ * g 2 + d₃ * g 4 →
      c₁ < c₂ → c₂ < c₃ → d₃ < d₂ → d₂ < d₁ → False := by
    intro h₁ h₂ h₃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ hq1 hq2 hq3 h12
      ha1 hb1 hc1 hd1 h1ab h1cd ha2 hb2 hc2 hd2 h2ab h2cd ha3 hb3 hc3 hd3 h3ab h3cd
      hc12 hc23 hd32 hd21
    have hW : ∀ (h a b c d : ℕ), Q h →
        1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → h = a * g 0 + b * g 1 → h = c * g 2 + d * g 4 →
        ∃ γ η : ℕ, F - (h : ℤ) + g 5 = (γ * g 0 + η * g 2 : ℕ) ∧
          ![γ, c + η, d - 1] ∈ Z_DN g (F + δ) ∧ ![0, c, d] ∈ I_DN H g δ := by
      intro h a b c d hq ha hb hc' hd' hab hcd
      have hhH : h ∈ H := by rw [hab]; exact H.add_mem (hmul_mem a 0) (hmul_mem b 1)
      have hno5 : ¬ IntMem H ((h : ℤ) - g 5) := by
        rw [← hS.generates]
        exact not_mem_rosales_of_not_in_compPartition fun A hA => by
          rcases hq with hEq | hEq <;> rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hA <;>
            rcases hA with rfl | rfl <;> decide
      have hWmem : IntMem H (F - (h : ℤ) + g 5) := by
        have := hS.symmetric.complement_of_gap hno5
        have heq : F - ((h : ℤ) - g 5) = F - (h : ℤ) + g 5 := by ring
        rwa [heq] at this
      obtain ⟨w, hw, hweq⟩ := hWmem
      have hh_sub_δ : IntMem H ((h : ℤ) - δ) := by
        refine ⟨(a + 1) * g 0 + (b - 1) * g 1, H.add_mem (hmul_mem _ 0) (hmul_mem _ 1), ?_⟩
        have : (b - 1) * g 1 + g 1 = b * g 1 := by cases b with | zero => omega | succ n => simp [Nat.succ_mul]
        have : (a + 1) * g 0 = a * g 0 + g 0 := by ring
        omega
      have hexcl : ∀ k : Fin 6, k ≠ 0 → k ≠ 2 → ¬ IntMem H ((w : ℤ) - g k) := by
        intro k hk0 hk2 hmk
        have hkc : k = 1 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> simp_all
        rcases hkc with rfl | rfl | rfl | rfl
        · have hm1 : IntMem H ((h : ℤ) - g 4 + g 0) := by
            refine ⟨g 0 + c * g 2 + (d - 1) * g 4,
              H.add_mem (H.add_mem (hS.gen_mem 0) (hmul_mem _ 2)) (hmul_mem _ 4), ?_⟩
            have : (d - 1) * g 4 + g 4 = d * g 4 := by cases d with | zero => omega | succ n => simp [Nat.succ_mul]
            omega
          have heq : (w : ℤ) - g 1 = F - ((h : ℤ) - g 4 + g 0) := by omega
          rw [heq] at hmk; exact ((hS.symmetric _).mp hm1) hmk
        · have hm3 : IntMem H ((h : ℤ) - g 4 + g 2) := by
            refine ⟨(c + 1) * g 2 + (d - 1) * g 4, H.add_mem (hmul_mem _ 2) (hmul_mem _ 4), ?_⟩
            have : (d - 1) * g 4 + g 4 = d * g 4 := by cases d with | zero => omega | succ n => simp [Nat.succ_mul]
            have : (c + 1) * g 2 = c * g 2 + g 2 := by ring
            omega
          have heq : (w : ℤ) - g 3 = F - ((h : ℤ) - g 4 + g 2) := by omega
          rw [heq] at hmk; exact ((hS.symmetric _).mp hm3) hmk
        · have heq : (w : ℤ) - g 4 = F - ((h : ℤ) - δ) := by omega
          rw [heq] at hmk; exact ((hS.symmetric _).mp hh_sub_δ) hmk
        · have heq : (w : ℤ) - g 5 = F - (h : ℤ) := by omega
          rw [heq] at hmk; exact ((hS.symmetric _).mp ⟨h, hhH, rfl⟩) hmk
      obtain ⟨γ, η, hwrep⟩ := rep_two_gens_of_excludes hS hw hexcl
      refine ⟨γ, η, by rw [← hweq, hwrep], ?_, ?_⟩
      · change (dot3 ![γ, c + η, d - 1] (gDn g) : ℤ) = F + δ
        simp only [dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        have : (d - 1) * g 4 + g 4 = d * g 4 := by cases d with | zero => omega | succ n => simp [Nat.succ_mul]
        have : (c + η) * g 2 = c * g 2 + η * g 2 := by ring
        omega
      · change IntMem H (W_DN g δ ![0, c, d])
        have : W_DN g δ ![0, c, d] = (h : ℤ) - δ := by
          simp only [W_DN, dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, zero_mul, zero_add]
          omega
        rwa [this]
    obtain ⟨γ₁, η₁, hW1, hQ1, _⟩ := hW h₁ a₁ b₁ c₁ d₁ hq1 ha1 hb1 hc1 hd1 h1ab h1cd
    obtain ⟨γ₂, η₂, hW2, hQ2, hI2⟩ := hW h₂ a₂ b₂ c₂ d₂ hq2 ha2 hb2 hc2 hd2 h2ab h2cd
    obtain ⟨_, _, _, _, hI3⟩ := hW h₃ a₃ b₃ c₃ d₃ hq3 ha3 hb3 hc3 hd3 h3ab h3cd
    have hdisj := (proposition_2_4_z3dual_proved hS).1.2
    have hv1_lt : c₁ + η₁ < c₂ := by
      by_contra hge
      exact (hdisj ![0, c₂, d₂]).1 hI2 ⟨![γ₁, c₁ + η₁, d₁ - 1], hQ1, fun i => by fin_cases i <;> simp <;> omega⟩
    have hv2_lt : c₂ + η₂ < c₃ := by
      by_contra hge
      exact (hdisj ![0, c₃, d₃]).1 hI3 ⟨![γ₂, c₂ + η₂, d₂ - 1], hQ2, fun i => by fin_cases i <;> simp <;> omega⟩
    set v₁ := c₁ + η₁
    set v₂ := c₂ + η₂
    have hdiff : ((γ₂ : ℤ) - γ₁) * g 0 + ((v₂ : ℤ) - v₁) * g 2 = ((d₁ : ℤ) - d₂) * g 4 := by
      have h1z : (h₁ : ℤ) = (c₁ : ℤ) * g 2 + (d₁ : ℤ) * g 4 := by exact_mod_cast h1cd
      have h2z : (h₂ : ℤ) = (c₂ : ℤ) * g 2 + (d₂ : ℤ) * g 4 := by exact_mod_cast h2cd
      have hv1z : (v₁ : ℤ) = (c₁ : ℤ) + η₁ := by simp [v₁]
      have hv2z : (v₂ : ℤ) = (c₂ : ℤ) + η₂ := by simp [v₂]
      push_cast at hW1 hW2
      nlinarith only [hW1, hW2, h1z, h2z, hv1z, hv2z]
    rcases Nat.lt_trichotomy γ₁ γ₂ with hγlt | hγeq | hγgt
    · -- γ₂ > γ₁: cross-edge `(0, 2)` in `h₁`!
      apply hno_cross01 hq1 0 2 (by simp) (by simp)
      refine ⟨(γ₂ - γ₁ - 1) * g 0 + (c₁ + (v₂ - v₁) - 1) * g 2 + d₂ * g 4,
        H.add_mem (H.add_mem (hmul_mem _ 0) (hmul_mem _ 2)) (hmul_mem _ 4), ?_⟩
      have h1z : (h₁ : ℤ) = (c₁ : ℤ) * g 2 + (d₁ : ℤ) * g 4 := by exact_mod_cast h1cd
      have hsub1 : ((γ₂ - γ₁ - 1 : ℕ) : ℤ) = (γ₂ : ℤ) - γ₁ - 1 := by omega
      have hsub2 : ((c₁ + (v₂ - v₁) - 1 : ℕ) : ℤ) = (c₁ : ℤ) + ((v₂ : ℤ) - v₁) - 1 := by omega
      push_cast
      rw [hsub1, hsub2]
      nlinarith only [hdiff, h1z]
    · -- γ₁ = γ₂: `h₁ - h₂ = (η₂ - η₁) g 2` mixes `{0, 1}` with `g 2`!
      subst hγeq
      have hηne : η₁ ≠ η₂ := by intro heq; apply h12; push_cast at hW1 hW2; rw [heq] at hW1; omega
      have hno_g2 : ∀ (x y k : ℕ), Q x → Q y → 1 ≤ k → x = y + k * g 2 → False := by
        intro x y k hqx hqy hk hxy
        have h0y : IntMem H ((y : ℤ) - g 0) :=
          hS.generates ▸ mem_rosales_of_mem_compPartition
            (by rcases hqy with hEq | hEq <;> rw [hEq] <;> simp : ({0, 1} : Finset (Fin 6)) ∈ compPartition g y) (i := 0) (by simp)
        obtain ⟨r, hr, hreq⟩ := h0y
        apply hno_cross01 hqx 0 2 (by simp) (by simp)
        refine ⟨r + (k - 1) * g 2, H.add_mem hr (hmul_mem _ 2), ?_⟩
        have : (k - 1) * g 2 + g 2 = k * g 2 := by cases k with | zero => omega | succ n => simp [Nat.succ_mul]
        omega
      rcases Nat.lt_or_gt_of_ne hηne with hηlt | hηgt
      · have hxy : h₁ = h₂ + (η₂ - η₁) * g 2 := by
          have : (η₂ - η₁) * g 2 + η₁ * g 2 = η₂ * g 2 := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega
        exact hno_g2 h₁ h₂ (η₂ - η₁) hq1 hq2 (by omega) hxy
      · have hxy : h₂ = h₁ + (η₁ - η₂) * g 2 := by
          have : (η₁ - η₂) * g 2 + η₂ * g 2 = η₁ * g 2 := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega
        exact hno_g2 h₂ h₁ (η₁ - η₂) hq2 hq1 (by omega) hxy
    · -- γ₂ < γ₁: cross-edge `(0, 4)` in `h₃`!
      apply hno_cross01 hq3 0 4 (by simp) (by simp)
      refine ⟨(γ₁ - γ₂ - 1) * g 0 + (c₃ - (v₂ - v₁)) * g 2 + (d₃ + (d₁ - d₂) - 1) * g 4,
        H.add_mem (H.add_mem (hmul_mem _ 0) (hmul_mem _ 2)) (hmul_mem _ 4), ?_⟩
      have h3z : (h₃ : ℤ) = (c₃ : ℤ) * g 2 + (d₃ : ℤ) * g 4 := by exact_mod_cast h3cd
      have hsub1 : ((γ₁ - γ₂ - 1 : ℕ) : ℤ) = (γ₁ : ℤ) - γ₂ - 1 := by omega
      have hsub2 : ((c₃ - (v₂ - v₁) : ℕ) : ℤ) = (c₃ : ℤ) - ((v₂ : ℤ) - v₁) := by omega
      have hsub3 : ((d₃ + (d₁ - d₂) - 1 : ℕ) : ℤ) = (d₃ : ℤ) + ((d₁ : ℤ) - d₂) - 1 := by omega
      push_cast
      rw [hsub1, hsub2, hsub3]
      nlinarith only [hdiff, h3z]
  obtain ⟨ax1, bx1, cx1, dx1, hax1, hbx1, hcx1, hdx1, hx1ab, hx1cd⟩ := hrep (hmem x₁ (by simp))
  obtain ⟨ax2, bx2, cx2, dx2, hax2, hbx2, hcx2, hdx2, hx2ab, hx2cd⟩ := hrep (hmem x₂ (by simp))
  obtain ⟨ax3, bx3, cx3, dx3, hax3, hbx3, hcx3, hdx3, hx3ab, hx3cd⟩ := hrep (hmem x₃ (by simp))
  have hc12 := hantichain (hmem x₁ (by simp)) (hmem x₂ (by simp)) hx12 hx1cd hx2cd
  have hc13 := hantichain (hmem x₁ (by simp)) (hmem x₃ (by simp)) hx13 hx1cd hx3cd
  have hc23 := hantichain (hmem x₂ (by simp)) (hmem x₃ (by simp)) hx23 hx2cd hx3cd
  rcases hc12 with ⟨c12, d21⟩ | ⟨c21, d12⟩ <;>
  rcases hc13 with ⟨c13, d31⟩ | ⟨c31, d13⟩ <;>
  rcases hc23 with ⟨c23, d32⟩ | ⟨c32, d23⟩
  · exact hcontra_ord x₁ x₂ x₃ ax1 bx1 cx1 dx1 ax2 bx2 cx2 dx2 ax3 bx3 cx3 dx3 (hmem x₁ (by simp)) (hmem x₂ (by simp)) (hmem x₃ (by simp)) hx12 hax1 hbx1 hcx1 hdx1 hx1ab hx1cd hax2 hbx2 hcx2 hdx2 hx2ab hx2cd hax3 hbx3 hcx3 hdx3 hx3ab hx3cd c12 c23 d32 d21
  · exact hcontra_ord x₁ x₃ x₂ ax1 bx1 cx1 dx1 ax3 bx3 cx3 dx3 ax2 bx2 cx2 dx2 (hmem x₁ (by simp)) (hmem x₃ (by simp)) (hmem x₂ (by simp)) hx13 hax1 hbx1 hcx1 hdx1 hx1ab hx1cd hax3 hbx3 hcx3 hdx3 hx3ab hx3cd hax2 hbx2 hcx2 hdx2 hx2ab hx2cd c13 c32 d23 d31
  · omega
  · exact hcontra_ord x₃ x₁ x₂ ax3 bx3 cx3 dx3 ax1 bx1 cx1 dx1 ax2 bx2 cx2 dx2 (hmem x₃ (by simp)) (hmem x₁ (by simp)) (hmem x₂ (by simp)) hx13.symm hax3 hbx3 hcx3 hdx3 hx3ab hx3cd hax1 hbx1 hcx1 hdx1 hx1ab hx1cd hax2 hbx2 hcx2 hdx2 hx2ab hx2cd c31 c12 d21 d13
  · exact hcontra_ord x₂ x₁ x₃ ax2 bx2 cx2 dx2 ax1 bx1 cx1 dx1 ax3 bx3 cx3 dx3 (hmem x₂ (by simp)) (hmem x₁ (by simp)) (hmem x₃ (by simp)) hx12.symm hax2 hbx2 hcx2 hdx2 hx2ab hx2cd hax1 hbx1 hcx1 hdx1 hx1ab hx1cd hax3 hbx3 hcx3 hdx3 hx3ab hx3cd c21 c13 d31 d12
  · omega
  · exact hcontra_ord x₂ x₃ x₁ ax2 bx2 cx2 dx2 ax3 bx3 cx3 dx3 ax1 bx1 cx1 dx1 (hmem x₂ (by simp)) (hmem x₃ (by simp)) (hmem x₁ (by simp)) hx23 hax2 hbx2 hcx2 hdx2 hx2ab hx2cd hax3 hbx3 hcx3 hdx3 hx3ab hx3cd hax1 hbx1 hcx1 hdx1 hx1ab hx1cd c23 c31 d13 d32
  · exact hcontra_ord x₃ x₂ x₁ ax3 bx3 cx3 dx3 ax2 bx2 cx2 dx2 ax1 bx1 cx1 dx1 (hmem x₃ (by simp)) (hmem x₂ (by simp)) (hmem x₁ (by simp)) hx23.symm hax3 hbx3 hcx3 hdx3 hx3ab hx3cd hax2 hbx2 hcx2 hdx2 hx2ab hx2cd hax1 hbx1 hcx1 hdx1 hx1ab hx1cd c32 c21 d12 d23

/-- Exact parity mirror of `B01_not5_card_le_2`: `{0, 1} | {3, 5}` ∪ `{0, 1} | {2, 3, 5}` has `≤ 2` elements. -/
private theorem B01_not4_card_le_2 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
    {h : ℕ | compPartition g h = {{0, 1}, {3, 5}} ∨
             compPartition g h = {{0, 1}, {2, 3, 5}}}.ncard ≤ 2 := by
  have hstep0 : g 1 = g 0 + δ := hS.step 0
  have hstep1 : g 3 = g 2 + δ := hS.step 1
  have hstep2 : g 5 = g 4 + δ := hS.step 2
  set Q : ℕ → Prop := fun h => compPartition g h = {{0, 1}, {3, 5}} ∨ compPartition g h = {{0, 1}, {2, 3, 5}}
  have hc : HasConductor (AddSubmonoid.closure (Set.range g)) := hS.generates.symm ▸ hS.hasConductor
  have hbf := subset_bettiFinset_of_compPartition hS.gen_pos hc (Q := Q)
    (fun h hh => by rcases hh with hEq | hEq <;> rw [← compPartition_card_eq_compCount, hEq] <;> decide)
    (fun h hh => pos_of_compPartition_nonempty hS (by rcases hh with hEq | hEq <;> rw [hEq] <;> simp))
  have hfin : {h : ℕ | Q h}.Finite := (bettiFinset g hc).finite_toSet.subset hbf
  have hmul_mem : ∀ (k : ℕ) (i : Fin 6), k * g i ∈ H := fun k i => by
    induction k with | zero => simp [H.zero_mem] | succ m ih => rw [Nat.succ_mul]; exact H.add_mem ih (hS.gen_mem i)
  have hno_cross01 : ∀ {h : ℕ} (hh : Q h) (u v : Fin 6), u ∈ ({0, 1} : Finset (Fin 6)) →
      v ∈ ({3, 5} : Finset (Fin 6)) → ¬ IntMem H ((h : ℤ) - g u - g v) := by
    intro h hh u v hu hv hm
    have huv : u ≠ v := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
    rcases hh with hEq | hEq
    · exact no_edge_between_distinct_comps (by rw [hEq]; simp : ({0, 1} : Finset (Fin 6)) ∈ compPartition g h)
        (by rw [hEq]; simp : ({3, 5} : Finset (Fin 6)) ∈ compPartition g h) (by decide) hu hv
        ⟨huv, by rw [signedDivisorFace_pair_iff _ g h huv, hS.generates]; exact hm⟩
    · exact no_edge_between_distinct_comps (by rw [hEq]; simp : ({0, 1} : Finset (Fin 6)) ∈ compPartition g h)
        (by rw [hEq]; simp : ({2, 3, 5} : Finset (Fin 6)) ∈ compPartition g h) (by decide) hu
        (by simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl <;> decide)
        ⟨huv, by rw [signedDivisorFace_pair_iff _ g h huv, hS.generates]; exact hm⟩
  have hrep : ∀ {h : ℕ}, Q h →
      ∃ a b c d : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧
        h = a * g 0 + b * g 1 ∧ h = c * g 3 + d * g 5 := by
    intro h hh
    have h01 : ({0, 1} : Finset (Fin 6)) ∈ compPartition g h := by
      rcases hh with hEq | hEq <;> rw [hEq] <;> simp
    obtain ⟨a, b, ha, hb, hab⟩ := rep_of_two_comp hS (by decide) h01
    have hhH : h ∈ H := by rw [hab]; exact H.add_mem (hmul_mem a 0) (hmul_mem b 1)
    have hcd : ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ h = c * g 3 + d * g 5 := by
      rcases hh with hEq | hEq
      · exact rep_of_two_comp hS (by decide) (by rw [hEq]; simp : ({3, 5} : Finset (Fin 6)) ∈ compPartition g h)
      · have h235 : ({2, 3, 5} : Finset (Fin 6)) ∈ compPartition g h := by rw [hEq]; simp
        have hno25 : ¬ hasRosalesEdge g h 2 5 := fun he => by
          have hnots := not_special_of_B01_not4 hS (Or.inr hEq)
          obtain ⟨C, hC, _, _, h4C, _⟩ := lemma_2_1_edge_collapse_proved hS hhH hnots (i := 1) (j := 2) (by decide) he
          rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hC
          rcases hC with rfl | rfl <;> simp at h4C
        obtain ⟨w, hw, hwne, he⟩ := exists_neighbor_in_comp h235 (by decide) (u := 5) (by decide)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        have he35 : hasRosalesEdge g h 3 5 := by
          rcases hw with rfl | rfl | rfl
          · exact absurd (hasRosalesEdge_symm he) hno25
          · exact hasRosalesEdge_symm he
          · exact absurd rfl hwne
        have hface : IntMem H ((h : ℤ) - g 3 - g 5) := by
          have := he35.2; rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates] at this; exact this
        obtain ⟨r, hr, hreq⟩ := hface
        have hexcl : ∀ k : Fin 6, k ≠ 3 → k ≠ 5 → ¬ IntMem H ((r : ℤ) - g k) := by
          intro k hk3 hk5 hmk
          have hface_5k : IntMem H ((h : ℤ) - g 5 - g k) := by
            obtain ⟨m, hm, hmeq⟩ := hmk
            refine ⟨m + g 3, H.add_mem hm (hS.gen_mem 3), by omega⟩
          have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4 := by fin_cases k <;> simp_all
          rcases hkc with rfl | rfl | rfl | rfl
          · exact hno_cross01 (Or.inr hEq) 0 5 (by simp) (by simp) (by convert hface_5k using 1; ring)
          · exact hno_cross01 (Or.inr hEq) 1 5 (by simp) (by simp) (by convert hface_5k using 1; ring)
          · apply hno25; refine ⟨by decide, ?_⟩
            rw [signedDivisorFace_pair_iff _ g h (by decide), hS.generates]
            convert hface_5k using 1; ring
          · have h4 : IntMem H ((h : ℤ) - g 4) := by
              obtain ⟨m, hm, hmeq⟩ := hface_5k; exact ⟨m + g 5, H.add_mem hm (hS.gen_mem 5), by omega⟩
            rw [← hS.generates] at h4
            exact not_mem_rosales_of_not_in_compPartition (fun A hA => by
              rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hA; rcases hA with rfl | rfl <;> decide) h4
        obtain ⟨c', d', hr_eq⟩ := rep_two_gens_of_excludes hS hr hexcl
        refine ⟨c' + 1, d' + 1, by omega, by omega, ?_⟩
        have : h = r + g 3 + g 5 := by omega
        rw [this, hr_eq]; ring
    obtain ⟨c, d, hc', hd', hcd⟩ := hcd
    exact ⟨a, b, c, d, ha, hb, hc', hd', hab, hcd⟩
  by_contra hgt
  have hcard_fin : 3 ≤ hfin.toFinset.card := by
    have heq := Set.ncard_eq_toFinset_card _ hfin
    rw [heq] at hgt; omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcard_fin
  obtain ⟨x₁, x₂, x₃, hx12, hx13, hx23, ht_eq⟩ := Finset.card_eq_three.mp ht_card
  have hmem : ∀ x ∈ ({x₁, x₂, x₃} : Finset ℕ), Q x := fun x hx => hfin.mem_toFinset.mp (ht_sub (ht_eq ▸ hx))
  have hantichain : ∀ {h₁ h₂ c₁ d₁ c₂ d₂ : ℕ}, Q h₁ → Q h₂ → h₁ ≠ h₂ →
      h₁ = c₁ * g 3 + d₁ * g 5 → h₂ = c₂ * g 3 + d₂ * g 5 →
      (c₁ < c₂ ∧ d₂ < d₁) ∨ (c₂ < c₁ ∧ d₁ < d₂) := by
    intro h₁ h₂ c₁ d₁ c₂ d₂ hq1 hq2 hne h1eq h2eq
    have hno_dom : ∀ {u v cu du cv dv : ℕ}, Q u → Q v → u ≠ v →
        u = cu * g 3 + du * g 5 → v = cv * g 3 + dv * g 5 → cu ≤ cv → du ≤ dv → False := by
      intro u v cu du cv dv hqu hqv huv hueq hveq hc' hd'
      have h1u : IntMem H ((u : ℤ) - g 1) :=
        hS.generates ▸ mem_rosales_of_mem_compPartition
          (by rcases hqu with hEq | hEq <;> rw [hEq] <;> simp : ({0, 1} : Finset (Fin 6)) ∈ compPartition g u) (i := 1) (by simp)
      obtain ⟨r, hr, hreq⟩ := h1u
      have hgt_e : cu < cv ∨ du < dv := by
        by_contra hnot; have : cu = cv ∧ du = dv := by omega
        exact huv (by rw [hueq, hveq, this.1, this.2])
      rcases hgt_e with hlt | hlt
      · apply hno_cross01 hqv 1 3 (by simp) (by simp)
        refine ⟨r + (cv - cu - 1) * g 3 + (dv - du) * g 5,
          H.add_mem (H.add_mem hr (hmul_mem _ 3)) (hmul_mem _ 5), ?_⟩
        have h1 : (cv - cu - 1) * g 3 + g 3 + cu * g 3 = cv * g 3 := by
          have : cv - cu - 1 + 1 + cu = cv := by omega
          calc _ = (cv - cu - 1 + 1 + cu) * g 3 := by ring
            _ = cv * g 3 := by rw [this]
        have h2 : (dv - du) * g 5 + du * g 5 = dv * g 5 := by rw [← Nat.add_mul, Nat.sub_add_cancel hd']
        omega
      · apply hno_cross01 hqv 1 5 (by simp) (by simp)
        refine ⟨r + (cv - cu) * g 3 + (dv - du - 1) * g 5,
          H.add_mem (H.add_mem hr (hmul_mem _ 3)) (hmul_mem _ 5), ?_⟩
        have h1 : (cv - cu) * g 3 + cu * g 3 = cv * g 3 := by rw [← Nat.add_mul, Nat.sub_add_cancel hc']
        have h2 : (dv - du - 1) * g 5 + g 5 + du * g 5 = dv * g 5 := by
          have : dv - du - 1 + 1 + du = dv := by omega
          calc _ = (dv - du - 1 + 1 + du) * g 5 := by ring
            _ = dv * g 5 := by rw [this]
        omega
    by_cases hc' : c₁ < c₂
    · by_cases hd' : d₂ < d₁
      · exact Or.inl ⟨hc', hd'⟩
      · exact absurd (hno_dom hq1 hq2 hne h1eq h2eq (by omega) (by omega)) id
    · by_cases hc'' : c₂ < c₁
      · by_cases hd'' : d₁ < d₂
        · exact Or.inr ⟨hc'', hd''⟩
        · exact absurd (hno_dom hq2 hq1 hne.symm h2eq h1eq (by omega) (by omega)) id
      · by_cases hd' : d₁ ≤ d₂
        · exact absurd (hno_dom hq1 hq2 hne h1eq h2eq (by omega) hd') id
        · exact absurd (hno_dom hq2 hq1 hne.symm h2eq h1eq (by omega) (by omega)) id
  have hcontra_ord : ∀ (h₁ h₂ h₃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℕ),
      Q h₁ → Q h₂ → Q h₃ → h₁ ≠ h₂ →
      1 ≤ a₁ → 1 ≤ b₁ → 1 ≤ c₁ → 1 ≤ d₁ → h₁ = a₁ * g 0 + b₁ * g 1 → h₁ = c₁ * g 3 + d₁ * g 5 →
      1 ≤ a₂ → 1 ≤ b₂ → 1 ≤ c₂ → 1 ≤ d₂ → h₂ = a₂ * g 0 + b₂ * g 1 → h₂ = c₂ * g 3 + d₂ * g 5 →
      1 ≤ a₃ → 1 ≤ b₃ → 1 ≤ c₃ → 1 ≤ d₃ → h₃ = a₃ * g 0 + b₃ * g 1 → h₃ = c₃ * g 3 + d₃ * g 5 →
      c₁ < c₂ → c₂ < c₃ → d₃ < d₂ → d₂ < d₁ → False := by
    intro h₁ h₂ h₃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ hq1 hq2 hq3 h12
      ha1 hb1 hc1 hd1 h1ab h1cd ha2 hb2 hc2 hd2 h2ab h2cd ha3 hb3 hc3 hd3 h3ab h3cd
      hc12 hc23 hd32 hd21
    have hW : ∀ (h a b c d : ℕ), Q h →
        1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → h = a * g 0 + b * g 1 → h = c * g 3 + d * g 5 →
        ∃ γ η : ℕ, F - (h : ℤ) + g 4 = (γ * g 1 + η * g 3 : ℕ) ∧
          ![γ, c + η, d - 1] ∈ Z_UP g (F - δ) ∧ ![0, c, d] ∈ I_UP H g δ := by
      intro h a b c d hq ha hb hc' hd' hab hcd
      have hhH : h ∈ H := by rw [hab]; exact H.add_mem (hmul_mem a 0) (hmul_mem b 1)
      have hno4 : ¬ IntMem H ((h : ℤ) - g 4) := by
        rw [← hS.generates]
        exact not_mem_rosales_of_not_in_compPartition fun A hA => by
          rcases hq with hEq | hEq <;> rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hA <;>
            rcases hA with rfl | rfl <;> decide
      have hWmem : IntMem H (F - (h : ℤ) + g 4) := by
        have := hS.symmetric.complement_of_gap hno4
        have heq : F - ((h : ℤ) - g 4) = F - (h : ℤ) + g 4 := by ring
        rwa [heq] at this
      obtain ⟨w, hw, hweq⟩ := hWmem
      have hh_add_δ : IntMem H ((h : ℤ) + δ) := by
        refine ⟨(a - 1) * g 0 + (b + 1) * g 1, H.add_mem (hmul_mem _ 0) (hmul_mem _ 1), ?_⟩
        have : (a - 1) * g 0 + g 0 = a * g 0 := by cases a with | zero => omega | succ n => simp [Nat.succ_mul]
        have : (b + 1) * g 1 = b * g 1 + g 1 := by ring
        omega
      have hexcl : ∀ k : Fin 6, k ≠ 1 → k ≠ 3 → ¬ IntMem H ((w : ℤ) - g k) := by
        intro k hk1 hk3 hmk
        have hkc : k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> simp_all
        rcases hkc with rfl | rfl | rfl | rfl
        · have hm0 : IntMem H ((h : ℤ) - g 5 + g 1) := by
            refine ⟨g 1 + c * g 3 + (d - 1) * g 5,
              H.add_mem (H.add_mem (hS.gen_mem 1) (hmul_mem _ 3)) (hmul_mem _ 5), ?_⟩
            have : (d - 1) * g 5 + g 5 = d * g 5 := by cases d with | zero => omega | succ n => simp [Nat.succ_mul]
            omega
          have heq : (w : ℤ) - g 0 = F - ((h : ℤ) - g 5 + g 1) := by omega
          rw [heq] at hmk; exact ((hS.symmetric _).mp hm0) hmk
        · have hm2 : IntMem H ((h : ℤ) - g 5 + g 3) := by
            refine ⟨(c + 1) * g 3 + (d - 1) * g 5, H.add_mem (hmul_mem _ 3) (hmul_mem _ 5), ?_⟩
            have : (d - 1) * g 5 + g 5 = d * g 5 := by cases d with | zero => omega | succ n => simp [Nat.succ_mul]
            have : (c + 1) * g 3 = c * g 3 + g 3 := by ring
            omega
          have heq : (w : ℤ) - g 2 = F - ((h : ℤ) - g 5 + g 3) := by omega
          rw [heq] at hmk; exact ((hS.symmetric _).mp hm2) hmk
        · have heq : (w : ℤ) - g 4 = F - (h : ℤ) := by omega
          rw [heq] at hmk; exact ((hS.symmetric _).mp ⟨h, hhH, rfl⟩) hmk
        · have heq : (w : ℤ) - g 5 = F - ((h : ℤ) + δ) := by omega
          rw [heq] at hmk; exact ((hS.symmetric _).mp hh_add_δ) hmk
      obtain ⟨γ, η, hwrep⟩ := rep_two_gens_of_excludes hS hw hexcl
      refine ⟨γ, η, by rw [← hweq, hwrep], ?_, ?_⟩
      · change (dot3 ![γ, c + η, d - 1] (gUp g) : ℤ) = F - δ
        simp only [dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        have : (d - 1) * g 5 + g 5 = d * g 5 := by cases d with | zero => omega | succ n => simp [Nat.succ_mul]
        have : (c + η) * g 3 = c * g 3 + η * g 3 := by ring
        omega
      · change IntMem H (W_UP g δ ![0, c, d])
        have : W_UP g δ ![0, c, d] = (h : ℤ) + δ := by
          simp only [W_UP, dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, zero_mul, zero_add]
          omega
        rwa [this]
    obtain ⟨γ₁, η₁, hW1, hP1, _⟩ := hW h₁ a₁ b₁ c₁ d₁ hq1 ha1 hb1 hc1 hd1 h1ab h1cd
    obtain ⟨γ₂, η₂, hW2, hP2, hI2⟩ := hW h₂ a₂ b₂ c₂ d₂ hq2 ha2 hb2 hc2 hd2 h2ab h2cd
    obtain ⟨_, _, _, _, hI3⟩ := hW h₃ a₃ b₃ c₃ d₃ hq3 ha3 hb3 hc3 hd3 h3ab h3cd
    have hdisj := (proposition_2_4_z3dual_proved hS).1.1
    have hv1_lt : c₁ + η₁ < c₂ := by
      by_contra hge
      exact (hdisj ![0, c₂, d₂]).1 hI2 ⟨![γ₁, c₁ + η₁, d₁ - 1], hP1, fun i => by fin_cases i <;> simp <;> omega⟩
    have hv2_lt : c₂ + η₂ < c₃ := by
      by_contra hge
      exact (hdisj ![0, c₃, d₃]).1 hI3 ⟨![γ₂, c₂ + η₂, d₂ - 1], hP2, fun i => by fin_cases i <;> simp <;> omega⟩
    set v₁ := c₁ + η₁
    set v₂ := c₂ + η₂
    have hdiff : ((γ₂ : ℤ) - γ₁) * g 1 + ((v₂ : ℤ) - v₁) * g 3 = ((d₁ : ℤ) - d₂) * g 5 := by
      have h1z : (h₁ : ℤ) = (c₁ : ℤ) * g 3 + (d₁ : ℤ) * g 5 := by exact_mod_cast h1cd
      have h2z : (h₂ : ℤ) = (c₂ : ℤ) * g 3 + (d₂ : ℤ) * g 5 := by exact_mod_cast h2cd
      have hv1z : (v₁ : ℤ) = (c₁ : ℤ) + η₁ := by simp [v₁]
      have hv2z : (v₂ : ℤ) = (c₂ : ℤ) + η₂ := by simp [v₂]
      push_cast at hW1 hW2
      nlinarith only [hW1, hW2, h1z, h2z, hv1z, hv2z]
    rcases Nat.lt_trichotomy γ₁ γ₂ with hγlt | hγeq | hγgt
    · apply hno_cross01 hq1 1 3 (by simp) (by simp)
      refine ⟨(γ₂ - γ₁ - 1) * g 1 + (c₁ + (v₂ - v₁) - 1) * g 3 + d₂ * g 5,
        H.add_mem (H.add_mem (hmul_mem _ 1) (hmul_mem _ 3)) (hmul_mem _ 5), ?_⟩
      have h1z : (h₁ : ℤ) = (c₁ : ℤ) * g 3 + (d₁ : ℤ) * g 5 := by exact_mod_cast h1cd
      have hsub1 : ((γ₂ - γ₁ - 1 : ℕ) : ℤ) = (γ₂ : ℤ) - γ₁ - 1 := by omega
      have hsub2 : ((c₁ + (v₂ - v₁) - 1 : ℕ) : ℤ) = (c₁ : ℤ) + ((v₂ : ℤ) - v₁) - 1 := by omega
      push_cast
      rw [hsub1, hsub2]
      nlinarith only [hdiff, h1z]
    · subst hγeq
      have hηne : η₁ ≠ η₂ := by intro heq; apply h12; push_cast at hW1 hW2; rw [heq] at hW1; omega
      have hno_g3 : ∀ (x y k : ℕ), Q x → Q y → 1 ≤ k → x = y + k * g 3 → False := by
        intro x y k hqx hqy hk hxy
        have h1y : IntMem H ((y : ℤ) - g 1) :=
          hS.generates ▸ mem_rosales_of_mem_compPartition
            (by rcases hqy with hEq | hEq <;> rw [hEq] <;> simp : ({0, 1} : Finset (Fin 6)) ∈ compPartition g y) (i := 1) (by simp)
        obtain ⟨r, hr, hreq⟩ := h1y
        apply hno_cross01 hqx 1 3 (by simp) (by simp)
        refine ⟨r + (k - 1) * g 3, H.add_mem hr (hmul_mem _ 3), ?_⟩
        have : (k - 1) * g 3 + g 3 = k * g 3 := by cases k with | zero => omega | succ n => simp [Nat.succ_mul]
        omega
      rcases Nat.lt_or_gt_of_ne hηne with hηlt | hηgt
      · have hxy : h₁ = h₂ + (η₂ - η₁) * g 3 := by
          have : (η₂ - η₁) * g 3 + η₁ * g 3 = η₂ * g 3 := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega
        exact hno_g3 h₁ h₂ (η₂ - η₁) hq1 hq2 (by omega) hxy
      · have hxy : h₂ = h₁ + (η₁ - η₂) * g 3 := by
          have : (η₁ - η₂) * g 3 + η₂ * g 3 = η₁ * g 3 := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega
        exact hno_g3 h₂ h₁ (η₁ - η₂) hq2 hq1 (by omega) hxy
    · apply hno_cross01 hq3 1 5 (by simp) (by simp)
      refine ⟨(γ₁ - γ₂ - 1) * g 1 + (c₃ - (v₂ - v₁)) * g 3 + (d₃ + (d₁ - d₂) - 1) * g 5,
        H.add_mem (H.add_mem (hmul_mem _ 1) (hmul_mem _ 3)) (hmul_mem _ 5), ?_⟩
      have h3z : (h₃ : ℤ) = (c₃ : ℤ) * g 3 + (d₃ : ℤ) * g 5 := by exact_mod_cast h3cd
      have hsub1 : ((γ₁ - γ₂ - 1 : ℕ) : ℤ) = (γ₁ : ℤ) - γ₂ - 1 := by omega
      have hsub2 : ((c₃ - (v₂ - v₁) : ℕ) : ℤ) = (c₃ : ℤ) - ((v₂ : ℤ) - v₁) := by omega
      have hsub3 : ((d₃ + (d₁ - d₂) - 1 : ℕ) : ℤ) = (d₃ : ℤ) + ((d₁ : ℤ) - d₂) - 1 := by omega
      push_cast
      rw [hsub1, hsub2, hsub3]
      nlinarith only [hdiff, h3z]
  obtain ⟨ax1, bx1, cx1, dx1, hax1, hbx1, hcx1, hdx1, hx1ab, hx1cd⟩ := hrep (hmem x₁ (by simp))
  obtain ⟨ax2, bx2, cx2, dx2, hax2, hbx2, hcx2, hdx2, hx2ab, hx2cd⟩ := hrep (hmem x₂ (by simp))
  obtain ⟨ax3, bx3, cx3, dx3, hax3, hbx3, hcx3, hdx3, hx3ab, hx3cd⟩ := hrep (hmem x₃ (by simp))
  have hc12 := hantichain (hmem x₁ (by simp)) (hmem x₂ (by simp)) hx12 hx1cd hx2cd
  have hc13 := hantichain (hmem x₁ (by simp)) (hmem x₃ (by simp)) hx13 hx1cd hx3cd
  have hc23 := hantichain (hmem x₂ (by simp)) (hmem x₃ (by simp)) hx23 hx2cd hx3cd
  rcases hc12 with ⟨c12, d21⟩ | ⟨c21, d12⟩ <;>
  rcases hc13 with ⟨c13, d31⟩ | ⟨c31, d13⟩ <;>
  rcases hc23 with ⟨c23, d32⟩ | ⟨c32, d23⟩
  · exact hcontra_ord x₁ x₂ x₃ ax1 bx1 cx1 dx1 ax2 bx2 cx2 dx2 ax3 bx3 cx3 dx3 (hmem x₁ (by simp)) (hmem x₂ (by simp)) (hmem x₃ (by simp)) hx12 hax1 hbx1 hcx1 hdx1 hx1ab hx1cd hax2 hbx2 hcx2 hdx2 hx2ab hx2cd hax3 hbx3 hcx3 hdx3 hx3ab hx3cd c12 c23 d32 d21
  · exact hcontra_ord x₁ x₃ x₂ ax1 bx1 cx1 dx1 ax3 bx3 cx3 dx3 ax2 bx2 cx2 dx2 (hmem x₁ (by simp)) (hmem x₃ (by simp)) (hmem x₂ (by simp)) hx13 hax1 hbx1 hcx1 hdx1 hx1ab hx1cd hax3 hbx3 hcx3 hdx3 hx3ab hx3cd hax2 hbx2 hcx2 hdx2 hx2ab hx2cd c13 c32 d23 d31
  · omega
  · exact hcontra_ord x₃ x₁ x₂ ax3 bx3 cx3 dx3 ax1 bx1 cx1 dx1 ax2 bx2 cx2 dx2 (hmem x₃ (by simp)) (hmem x₁ (by simp)) (hmem x₂ (by simp)) hx13.symm hax3 hbx3 hcx3 hdx3 hx3ab hx3cd hax1 hbx1 hcx1 hdx1 hx1ab hx1cd hax2 hbx2 hcx2 hdx2 hx2ab hx2cd c31 c12 d21 d13
  · exact hcontra_ord x₂ x₁ x₃ ax2 bx2 cx2 dx2 ax1 bx1 cx1 dx1 ax3 bx3 cx3 dx3 (hmem x₂ (by simp)) (hmem x₁ (by simp)) (hmem x₃ (by simp)) hx12.symm hax2 hbx2 hcx2 hdx2 hx2ab hx2cd hax1 hbx1 hcx1 hdx1 hx1ab hx1cd hax3 hbx3 hcx3 hdx3 hx3ab hx3cd c21 c13 d31 d12
  · omega
  · exact hcontra_ord x₂ x₃ x₁ ax2 bx2 cx2 dx2 ax3 bx3 cx3 dx3 ax1 bx1 cx1 dx1 (hmem x₂ (by simp)) (hmem x₃ (by simp)) (hmem x₁ (by simp)) hx23 hax2 hbx2 hcx2 hdx2 hx2ab hx2cd hax3 hbx3 hcx3 hdx3 hx3ab hx3cd hax1 hbx1 hcx1 hdx1 hx1ab hx1cd c23 c31 d13 d32
  · exact hcontra_ord x₃ x₂ x₁ ax3 bx3 cx3 dx3 ax2 bx2 cx2 dx2 ax1 bx1 cx1 dx1 (hmem x₃ (by simp)) (hmem x₂ (by simp)) (hmem x₁ (by simp)) hx23.symm hax3 hbx3 hcx3 hdx3 hx3ab hx3cd hax2 hbx2 hcx2 hdx2 hx2ab hx2cd hax1 hbx1 hcx1 hdx1 hx1ab hx1cd c32 c21 d12 d23

private theorem actPartition_true_eq_false_mirror (σ : Equiv.Perm (Fin 3)) :
    actPartition σ true {{0, 1}, {2, 4}} = actPartition σ false {{0, 1}, {3, 5}} ∧
    actPartition σ true {{0, 1}, {2, 3, 4}} = actPartition σ false {{0, 1}, {2, 3, 5}} := by
  have hσ := mem_s3Perms σ
  simp only [s3Perms, List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Helper: `rhoContrib` over a finite list of predicates is at most the sum of their `rhoContrib`s. -/
private theorem rhoContrib_list_any_le {α : Type*} {e : ℕ} (g : Fin e → ℕ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g)))
    (l : List α) (P : α → ℕ → Prop) :
    rhoContrib g hc (fun h => ∃ a ∈ l, P a h) ≤ (l.map fun a => rhoContrib g hc (P a)).sum := by
  induction l with
  | nil =>
    classical
    rw [rhoContrib_eq_sum]
    simp
  | cons a t ih =>
    have heq : (fun h => ∃ x ∈ a :: t, P x h) = (fun h => P a h ∨ ∃ x ∈ t, P x h) := by
      funext h; simp [List.mem_cons]
    rw [heq, List.map_cons, List.sum_cons]
    exact (rhoContrib_or_le g hc _ _).trans (Nat.add_le_add_left ih _)

theorem proposition_3_3_rem3_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    ((∀ P : Finset (Finset (Fin 6)), InOrbit {{0, 2}, {1, 5}} P →
        {h : ℕ | compPartition g h = P}.ncard ≤ 2) ∧
     rhoContrib g hc (fun h => ¬ IsSpecialFourSum g h ∧
        InOrbit {{0, 2}, {1, 5}} (compPartition g h)) ≤ 12) ∧
    ((∀ (σ : Equiv.Perm (Fin 3)) (flip : Bool),
        {h : ℕ | compPartition g h = actPartition σ flip {{0, 1}, {2, 4}} ∨
                 compPartition g h = actPartition σ flip {{0, 1}, {2, 3, 4}}}.ncard ≤ 2) ∧
     rhoContrib g hc (fun h => ¬ IsSpecialFourSum g h ∧
        (InOrbit {{0, 1}, {2, 4}} (compPartition g h) ∨
         InOrbit {{0, 1}, {2, 3, 4}} (compPartition g h))) ≤ 24) := by
  have h1_slot : ∀ P : Finset (Finset (Fin 6)), InOrbit {{0, 2}, {1, 5}} P →
      {h : ℕ | compPartition g h = P}.ncard ≤ 2 := by
    rintro P ⟨σ, flip, rfl⟩
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp check_orbit_02_15_s3 σ (mem_s3Perms σ)) flip (by cases flip <;> simp)
    simp only [List.any_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨τ, _, hτ⟩ := hchk
    rw [← hτ]
    have heq : {h : ℕ | compPartition g h = actPartition τ false {{0, 2}, {1, 5}}} =
        {h : ℕ | compPartition (g ∘ symPerm τ false) h = {{0, 2}, {1, 5}}} := by
      ext h; exact compPartition_eq_act_iff g τ false _ h
    rw [heq]
    exact slot_02_15_card_le_2 (sixConstantStep_perm hS τ)
  have h1_rho : rhoContrib g hc (fun h => ¬ IsSpecialFourSum g h ∧
      InOrbit {{0, 2}, {1, 5}} (compPartition g h)) ≤ 12 := by
    have hcov : ∀ h, IsBetti g h → (¬ IsSpecialFourSum g h ∧ InOrbit {{0, 2}, {1, 5}} (compPartition g h)) →
        ∃ τ ∈ s3Perms, compPartition g h = actPartition τ false {{0, 2}, {1, 5}} := by
      intro h _ ⟨_, σ, flip, hact⟩
      have hchk := List.all_eq_true.mp (List.all_eq_true.mp check_orbit_02_15_s3 σ (mem_s3Perms σ)) flip (by cases flip <;> simp)
      simp only [List.any_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨τ, hτ, hτeq⟩ := hchk
      exact ⟨τ, hτ, hact.symm.trans hτeq.symm⟩
    have hle1 := rhoContrib_mono g hc hcov hS.gen_pos
    have hle2 := rhoContrib_list_any_le g hc s3Perms (fun τ h => compPartition g h = actPartition τ false {{0, 2}, {1, 5}})
    have hterm : ∀ τ ∈ s3Perms, rhoContrib g hc (fun h => compPartition g h = actPartition τ false {{0, 2}, {1, 5}}) ≤ 2 := by
      intro τ _
      have hcard := h1_slot (actPartition τ false {{0, 2}, {1, 5}}) ⟨τ, false, rfl⟩
      have hcc : ∀ h, compPartition g h = actPartition τ false {{0, 2}, {1, 5}} → compCount g h ≤ 2 := by
        intro h hh
        rw [← compPartition_card_eq_compCount, hh]
        have : (actPartition τ false {{0, 2}, {1, 5}}).card = ({{0, 2}, {1, 5}} : Finset (Finset (Fin 6))).card := by
          unfold actPartition; exact Finset.card_image_of_injective _ (Finset.image_injective (symPerm τ false).injective)
        rw [this]; decide
      have hfin : {h : ℕ | compPartition g h = actPartition τ false {{0, 2}, {1, 5}}}.Finite :=
        (bettiFinset g hc).finite_toSet.subset (subset_bettiFinset_of_compPartition hS.gen_pos hc
          (fun h hh => by
            rw [← compPartition_card_eq_compCount, hh]
            have : (actPartition τ false {{0, 2}, {1, 5}}).card = ({{0, 2}, {1, 5}} : Finset (Finset (Fin 6))).card := by
              unfold actPartition; exact Finset.card_image_of_injective _ (Finset.image_injective (symPerm τ false).injective)
            rw [this]; decide)
          (fun h hh => pos_of_compPartition_nonempty hS (by rw [hh]; simp [actPartition])))
      exact rhoContrib_le_of_ncard_le hc hS.gen_pos hcard hfin hcc
    have hsum : (s3Perms.map fun τ => rhoContrib g hc (fun h => compPartition g h = actPartition τ false {{0, 2}, {1, 5}})).sum ≤ 12 := by
      have hle_map : ∀ l : List (Equiv.Perm (Fin 3)),
          (∀ τ ∈ l, rhoContrib g hc (fun h => compPartition g h = actPartition τ false {{0, 2}, {1, 5}}) ≤ 2) →
          (l.map fun τ => rhoContrib g hc (fun h => compPartition g h = actPartition τ false {{0, 2}, {1, 5}})).sum ≤ 2 * l.length := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have ha := hl a (by simp)
          have ht := ih fun x hx => hl x (by simp [hx])
          omega
      have hlen : s3Perms.length = 6 := by decide
      have := hle_map s3Perms hterm
      omega
    exact (hle1.trans hle2).trans hsum
  have h2_slot : ∀ (σ : Equiv.Perm (Fin 3)) (flip : Bool),
      {h : ℕ | compPartition g h = actPartition σ flip {{0, 1}, {2, 4}} ∨
               compPartition g h = actPartition σ flip {{0, 1}, {2, 3, 4}}}.ncard ≤ 2 := by
    intro σ flip
    cases flip
    · have heq : {h : ℕ | compPartition g h = actPartition σ false {{0, 1}, {2, 4}} ∨
          compPartition g h = actPartition σ false {{0, 1}, {2, 3, 4}}} =
        {h : ℕ | compPartition (g ∘ symPerm σ false) h = {{0, 1}, {2, 4}} ∨
          compPartition (g ∘ symPerm σ false) h = {{0, 1}, {2, 3, 4}}} := by
        ext h; simp [compPartition_eq_act_iff]
      rw [heq]; exact B01_not5_card_le_2 (sixConstantStep_perm hS σ)
    · have hm := actPartition_true_eq_false_mirror σ
      rw [hm.1, hm.2]
      have heq : {h : ℕ | compPartition g h = actPartition σ false {{0, 1}, {3, 5}} ∨
          compPartition g h = actPartition σ false {{0, 1}, {2, 3, 5}}} =
        {h : ℕ | compPartition (g ∘ symPerm σ false) h = {{0, 1}, {3, 5}} ∨
          compPartition (g ∘ symPerm σ false) h = {{0, 1}, {2, 3, 5}}} := by
        ext h; simp [compPartition_eq_act_iff]
      rw [heq]; exact B01_not4_card_le_2 (sixConstantStep_perm hS σ)
  have h2_rho : rhoContrib g hc (fun h => ¬ IsSpecialFourSum g h ∧
      (InOrbit {{0, 1}, {2, 4}} (compPartition g h) ∨
       InOrbit {{0, 1}, {2, 3, 4}} (compPartition g h))) ≤ 24 := by
    let pairs : List (Equiv.Perm (Fin 3) × Bool) :=
      s3Perms.flatMap (fun σ => [(σ, false), (σ, true)])
    have hcov : ∀ h, IsBetti g h →
        (¬ IsSpecialFourSum g h ∧ (InOrbit {{0, 1}, {2, 4}} (compPartition g h) ∨
          InOrbit {{0, 1}, {2, 3, 4}} (compPartition g h))) →
        ∃ p ∈ pairs, compPartition g h = actPartition p.1 p.2 {{0, 1}, {2, 4}} ∨
          compPartition g h = actPartition p.1 p.2 {{0, 1}, {2, 3, 4}} := by
      intro h _ ⟨_, horb⟩
      rcases horb with ⟨σ, flip, hact⟩ | ⟨σ, flip, hact⟩
      · refine ⟨(σ, flip), ?_, Or.inl hact.symm⟩
        simp only [pairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨σ, mem_s3Perms σ, by cases flip <;> simp⟩
      · refine ⟨(σ, flip), ?_, Or.inr hact.symm⟩
        simp only [pairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨σ, mem_s3Perms σ, by cases flip <;> simp⟩
    have hle1 := rhoContrib_mono g hc hcov hS.gen_pos
    have hle2 := rhoContrib_list_any_le g hc pairs (fun p h =>
      compPartition g h = actPartition p.1 p.2 {{0, 1}, {2, 4}} ∨
      compPartition g h = actPartition p.1 p.2 {{0, 1}, {2, 3, 4}})
    have hterm : ∀ p ∈ pairs, rhoContrib g hc (fun h =>
        compPartition g h = actPartition p.1 p.2 {{0, 1}, {2, 4}} ∨
        compPartition g h = actPartition p.1 p.2 {{0, 1}, {2, 3, 4}}) ≤ 2 := by
      intro p _
      have hcard := h2_slot p.1 p.2
      have hcc : ∀ h, (compPartition g h = actPartition p.1 p.2 {{0, 1}, {2, 4}} ∨
          compPartition g h = actPartition p.1 p.2 {{0, 1}, {2, 3, 4}}) → compCount g h = 2 := by
        intro h hh
        rw [← compPartition_card_eq_compCount]
        have hac : ∀ P : Finset (Finset (Fin 6)), (actPartition p.1 p.2 P).card = P.card := fun P =>
          Finset.card_image_of_injective _ (Finset.image_injective (symPerm p.1 p.2).injective)
        rcases hh with hEq | hEq <;> rw [hEq, hac] <;> decide
      have hfin : {h : ℕ | compPartition g h = actPartition p.1 p.2 {{0, 1}, {2, 4}} ∨
          compPartition g h = actPartition p.1 p.2 {{0, 1}, {2, 3, 4}}}.Finite :=
        (bettiFinset g hc).finite_toSet.subset (subset_bettiFinset_of_compPartition hS.gen_pos hc
          (fun h hh => by rw [hcc h hh])
          (fun h hh => pos_of_compPartition_nonempty hS (by rcases hh with hEq | hEq <;> rw [hEq] <;> simp [actPartition])))
      exact rhoContrib_le_of_ncard_le hc hS.gen_pos hcard hfin (fun h hh => by rw [hcc h hh])
    have hsum : (pairs.map fun p => rhoContrib g hc (fun h =>
        compPartition g h = actPartition p.1 p.2 {{0, 1}, {2, 4}} ∨
        compPartition g h = actPartition p.1 p.2 {{0, 1}, {2, 3, 4}})).sum ≤ 24 := by
      have hle_map : ∀ l : List (Equiv.Perm (Fin 3) × Bool),
          (∀ p ∈ l, rhoContrib g hc (fun h =>
            compPartition g h = actPartition p.1 p.2 {{0, 1}, {2, 4}} ∨
            compPartition g h = actPartition p.1 p.2 {{0, 1}, {2, 3, 4}}) ≤ 2) →
          (l.map fun p => rhoContrib g hc (fun h =>
            compPartition g h = actPartition p.1 p.2 {{0, 1}, {2, 4}} ∨
            compPartition g h = actPartition p.1 p.2 {{0, 1}, {2, 3, 4}})).sum ≤ 2 * l.length := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have ha := hl a (by simp)
          have ht := ih fun x hx => hl x (by simp [hx])
          omega
      have hlen : pairs.length = 12 := by decide
      have := hle_map pairs hterm
      omega
    exact (hle1.trans hle2).trans hsum
  exact ⟨⟨h1_slot, h1_rho⟩, ⟨h2_slot, h2_rho⟩⟩

/-! ### Theorem 1.1(1): Total non-matched and special four-sum contribution `≤ 60` -/

private theorem pureMatched_of_orbit {g : Fin 6 → ℕ} {h : ℕ}
    (hnots : ¬ IsSpecialFourSum g h)
    {R : Finset (Finset (Fin 6))} (hR : R ∈ pureMatchedReps)
    (horb : InOrbit R (compPartition g h)) :
    IsPureMatchedBetti g h := by
  obtain ⟨σ, flip, hact⟩ := horb
  have hσ := mem_s3Perms σ
  simp only [pureMatchedReps, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · right; right
    change compPartition g h = {matchedPair 0, matchedPair 1, matchedPair 2}
    rw [← hact]
    simp only [s3Perms, List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl <;> cases flip <;> decide
  · left
    refine ⟨σ 0, σ 1, fun hEq => absurd (σ.injective hEq) (by decide), ?_⟩
    change compPartition g h = {matchedPair (σ 0), matchedPair (σ 1)}
    rw [← hact]
    simp only [s3Perms, List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl <;> cases flip <;> decide
  · right; left
    refine ⟨⟨σ 0, ?_⟩, hnots⟩
    change compPartition g h = {matchedPair (σ 0), Finset.univ \ matchedPair (σ 0)}
    rw [← hact]
    simp only [s3Perms, List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl <;> cases flip <;> decide

theorem proposition_3_4_nonmatched_budget_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    rhoContrib g hc (fun h => ¬ IsPureMatchedBetti g h) ≤ 60 := by
  have h1 := (lemma_3_1_orbits13_proved hS hc).1
  have hcls := (lemma_3_1_orbits13_proved hS hc).2.2.2
  have hsf_spec := special_foursums_budget_proved hS hc
  have hwit := proposition_3_2_unified6_proved hS hc
  have hrem := proposition_3_3_rem3_proved hS hc
  have hcov : ∀ h, IsBetti g h → ¬ IsPureMatchedBetti g h →
      IsSingletonContaining g h ∨
      (IsSingletonFree g h ∧ IsSpecialFourSum g h) ∨
      (IsSingletonFree g h ∧ ¬ IsSpecialFourSum g h ∧ InWitnessOrbits g h) ∨
      (¬ IsSpecialFourSum g h ∧ InOrbit {{0, 2}, {1, 5}} (compPartition g h)) ∨
      (¬ IsSpecialFourSum g h ∧ (InOrbit {{0, 1}, {2, 4}} (compPartition g h) ∨
        InOrbit {{0, 1}, {2, 3, 4}} (compPartition g h))) := by
    intro h hb hnpm
    by_cases hsing : IsSingletonContaining g h
    · exact Or.inl hsing
    · have hsf : IsSingletonFree g h := by
        intro A hA
        have hpos := (compPartition_nonempty_mem hA).card_pos
        have hne1 : A.card ≠ 1 := fun h1 => hsing ⟨A, hA, h1⟩
        omega
      by_cases hsp : IsSpecialFourSum g h
      · exact Or.inr (Or.inl ⟨hsf, hsp⟩)
      · obtain ⟨R, hR, horb⟩ := hcls h hb hsf hsp
        simp only [all13OrbitReps, List.mem_append] at hR
        rcases hR with (hP | hW) | hRem
        · exact absurd (pureMatched_of_orbit hsp hP horb) hnpm
        · exact Or.inr (Or.inr (Or.inl ⟨hsf, hsp, R, hW, horb⟩))
        · simp only [remainingOrbitReps, List.mem_cons, List.not_mem_nil, or_false] at hRem
          rcases hRem with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hsp, horb⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hsp, Or.inl horb⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hsp, Or.inr horb⟩)))
  let P1 : ℕ → Prop := IsSingletonContaining g
  let P2 : ℕ → Prop := fun h => IsSingletonFree g h ∧ IsSpecialFourSum g h
  let P3 : ℕ → Prop := fun h => IsSingletonFree g h ∧ ¬ IsSpecialFourSum g h ∧ InWitnessOrbits g h
  let P4 : ℕ → Prop := fun h => ¬ IsSpecialFourSum g h ∧ InOrbit {{0, 2}, {1, 5}} (compPartition g h)
  let P5 : ℕ → Prop := fun h => ¬ IsSpecialFourSum g h ∧ (InOrbit {{0, 1}, {2, 4}} (compPartition g h) ∨ InOrbit {{0, 1}, {2, 3, 4}} (compPartition g h))
  have hm := rhoContrib_mono g hc hcov hS.gen_pos
  have hu1 := rhoContrib_or_le g hc P1 (fun h => P2 h ∨ P3 h ∨ P4 h ∨ P5 h)
  have hu2 := rhoContrib_or_le g hc P2 (fun h => P3 h ∨ P4 h ∨ P5 h)
  have hu3 := rhoContrib_or_le g hc P3 (fun h => P4 h ∨ P5 h)
  have hu4 := rhoContrib_or_le g hc P4 P5
  have h12 := hrem.1.2
  have h24 := hrem.2.2
  dsimp only [P1, P2, P3, P4, P5] at hu1 hu2 hu3 hu4
  omega

end BresinskyB.Proofs
