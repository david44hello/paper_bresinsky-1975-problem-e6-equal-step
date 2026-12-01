/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.PureCharges
public import Bresinsky.Partitions
import Mathlib.Data.Finset.Max

/-! # Classifying components by a factorization of maximal support -/

@[expose] public section

namespace Bresinsky

def MaximalSupport {e h : ℕ} {g : Fin e → ℕ} (x : FactorFiber g h) : Prop :=
  ∀ y : FactorFiber g h, (presentationFiberGraph g ∅ h).Reachable x y →
    (factorSupport y.val).card ≤ (factorSupport x.val).card

/-- Every component has a maximum-support representative. Only support
sizes, which range from zero to e, enter the finite maximization. -/
theorem exists_maximalSupport {e h : ℕ} {g : Fin e → ℕ} (x : FactorFiber g h) :
    ∃ y : FactorFiber g h, (presentationFiberGraph g ∅ h).Reachable x y ∧ MaximalSupport y := by
  classical
  let available (k : ℕ) : Prop := ∃ y : FactorFiber g h,
    (presentationFiberGraph g ∅ h).Reachable x y ∧ (factorSupport y.val).card = k
  let sizes := (Finset.range (e + 1)).filter available
  have hs {y : FactorFiber g h} (hr : (presentationFiberGraph g ∅ h).Reachable x y) :
      (factorSupport y.val).card ∈ sizes := by
    have hc := Finset.card_le_card (Finset.subset_univ (factorSupport y.val))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simpa using Nat.lt_succ_of_le hc),
      y, hr, rfl⟩
  have hne : sizes.Nonempty := ⟨_, hs (y := x) SimpleGraph.Reachable.rfl⟩
  obtain ⟨y, hxy, hy⟩ := (Finset.mem_filter.mp (sizes.max'_mem hne)).2
  refine ⟨y, hxy, fun z hyz => ?_⟩
  rw [hy]
  exact Finset.le_max' sizes _ (hs (hxy.trans hyz))

theorem factorSupport_nonempty {e h : ℕ} {g : Fin e → ℕ} (hh : 0 < h)
    (x : FactorFiber g h) : (factorSupport x.val).Nonempty := by
  by_contra hemp
  have hx : x.val = 0 := by
    funext i
    have hi : i ∉ factorSupport x.val := fun hi => hemp ⟨i, hi⟩
    simpa using hi
  have hd := x.property
  simp [hx, weightedDegree] at hd
  omega

/-- A singleton maximum in a disconnected fiber charges its generator.
This proof permits other components at the same degree to be singletons too. -/
theorem singleton_gives_pureCharge {e h : ℕ} {g : Fin e → ℕ} (hh : 0 < h)
    {x y : FactorFiber g h} {i : Fin e} (hx : MaximalSupport x)
    (hs : factorSupport x.val = {i}) (hsep : ¬ (presentationFiberGraph g ∅ h).Reachable x y) :
    PureCharge g h i := by
  classical
  have hi : i ∈ factorSupport x.val := by simp [hs]
  have hsingle : x.val = Pi.single i (x.val i) := by
    funext j
    by_cases he : j = i
    · subst j
      simp
    · have hj : j ∉ factorSupport x.val := by simp [hs, he]
      simpa [Pi.single_apply, he, Ne.symm he] using hj
  have hd : h = x.val i * g i := by
    calc
      h = weightedDegree g x.val := x.property.symm
      _ = weightedDegree g (Pi.single i (x.val i)) := congrArg (weightedDegree g) hsingle
      _ = x.val i * g i := by simp [weightedDegree, Pi.single_apply, ite_mul]
  obtain ⟨j, hj⟩ := factorSupport_nonempty hh y
  have hji : j ≠ i := fun e => hsep (reachable_of_shared_index hi (e ▸ hj))
  refine ⟨⟨x.val i, (mem_factorSupport ..).mp hi, hd⟩,
    ⟨y, j, hji, (mem_factorSupport ..).mp hj⟩, ?_⟩
  intro z hz k hki
  have hiz : i ∈ factorSupport z.val := (mem_factorSupport ..).mpr hz
  have hsmall := hx z (reachable_of_shared_index hi hiz)
  rw [hs, Finset.card_singleton] at hsmall
  by_contra! hk
  have hsub : ({i, k} : Finset (Fin e)) ⊆ factorSupport z.val :=
    Finset.insert_subset hiz (Finset.singleton_subset_iff.mpr ((mem_factorSupport ..).mpr (by omega)))
  have := Finset.card_le_card hsub
  simp [Ne.symm hki] at this
  omega

/-- If maximal representatives of two opposed components both have
two-element supports, no three-element extension of either support can
occur in its component. This yields the paper's nonredundant bucket. -/
theorem maximal_pair_nonredundant {e h : ℕ} {g : Fin e → ℕ} {x y : FactorFiber g h}
    (hx : MaximalSupport x) (hy : MaximalSupport y)
    (hsep : ¬ (presentationFiberGraph g ∅ h).Reachable x y)
    {A B : Finset (Fin e)} (hxA : factorSupport x.val = A) (hyB : factorSupport y.val = B)
    (ha : A.Nonempty) (hb : B.Nonempty) {o : Fin e} (hoa : o ∉ A) (hob : o ∉ B) :
    Nonredundant g h A B o := by
  have exclude {s : FactorFiber g h} {D E : Finset (Fin e)}
      (hm : MaximalSupport s) (hs : factorSupport s.val = D) (hn : D.Nonempty) (ho : o ∉ D) :
      ¬ Opposed g h E (insert o D) := by
    rintro ⟨_, z, _, hz, _⟩
    obtain ⟨i, hi⟩ := hn
    have hsi : i ∈ factorSupport s.val := by rwa [hs]
    have hzi : i ∈ factorSupport z.val := by rw [hz]; exact Finset.mem_insert_of_mem hi
    have hc := hm z (reachable_of_shared_index hsi hzi)
    rw [hs, hz, Finset.card_insert_of_notMem ho] at hc
    omega
  exact ⟨⟨x, y, hxA, hyB, hsep⟩, exclude hy hyB hb hob, exclude hx hxA ha hoa⟩

theorem support_disjoint_of_not_reachable {e h : ℕ} {g : Fin e → ℕ} {x y : FactorFiber g h}
    (hs : ¬ (presentationFiberGraph g ∅ h).Reachable x y) :
    Disjoint (factorSupport x.val) (factorSupport y.val) :=
  Finset.disjoint_left.mpr (fun _ hi hj => hs (reachable_of_shared_index hi hj))

private theorem two_block_cases :
    ∀ A ∈ (Finset.univ : Finset (Fin 5)).powerset,
    ∀ B ∈ (Finset.univ : Finset (Fin 5)).powerset,
    Disjoint A B → 2 ≤ A.card → 2 ≤ B.card →
      (A ∈ Partitions.pairs ∧ B = Aᶜ) ∨ (B ∈ Partitions.pairs ∧ A = Bᶜ) ∨
      ({A, B} ∈ Partitions.splits ∧ ∃ o : Fin 5, o ∉ A ∧ o ∉ B) := by
  intro A _ B _ hd ha hb
  have hunion := Finset.card_union_of_disjoint hd
  have hall : (A ∪ B).card ≤ 5 := by
    simpa using Finset.card_le_card (Finset.subset_univ (A ∪ B))
  have pair_iff (X : Finset (Fin 5)) : X ∈ Partitions.pairs ↔ X.card = 2 := by
    simp [Partitions.pairs]
  by_cases hfull : A.card + B.card = 5
  · have hac : A.card = 2 ∨ B.card = 2 := by omega
    rcases hac with hac | hbc
    · left
      refine ⟨(pair_iff A).mpr hac, Finset.eq_of_subset_of_card_le
        (Finset.subset_compl_iff_disjoint_left.mpr hd) ?_⟩
      simp [Finset.card_compl]; omega
    · right; left
      refine ⟨(pair_iff B).mpr hbc, Finset.eq_of_subset_of_card_le
        (Finset.subset_compl_iff_disjoint_right.mpr hd) ?_⟩
      simp [Finset.card_compl]; omega
  · right; right
    have hA : A.card = 2 := by omega
    have hB : B.card = 2 := by omega
    have hne : A ≠ B := by
      rintro rfl
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
      exact Finset.disjoint_left.mp hd hi hi
    constructor
    · apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_powersetCard.mpr
        exact ⟨Finset.insert_subset ((pair_iff A).mpr hA)
          (Finset.singleton_subset_iff.mpr ((pair_iff B).mpr hB)), by simp [hne]⟩
      · intro a hma b hmb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at hma hmb
        rcases hma with rfl | rfl <;> rcases hmb with rfl | rfl <;> first
          | exact (hab rfl).elim
          | exact hd
          | exact hd.symm
    · by_contra! hnone
      have hu : A ∪ B = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun i => by
        by_cases hi : i ∈ A
        · exact Finset.mem_union_left _ hi
        · exact Finset.mem_union_right _ (hnone i hi))
      rw [hu] at hunion
      simp [hA, hB] at hunion

/-- Two distinct components with non-singleton maximal supports account
for one (2,3) or nonredundant (2,2) bucket at the actual fiber degree. -/
theorem two_large_components_bucket {h : ℕ} {g : Fin 5 → ℕ} {x y : FactorFiber g h}
    (hx : MaximalSupport x) (hy : MaximalSupport y)
    (hs : ¬ (presentationFiberGraph g ∅ h).Reachable x y)
    (hcx : 2 ≤ (factorSupport x.val).card) (hcy : 2 ≤ (factorSupport y.val).card) :
    (∃ A ∈ Partitions.pairs, Opposed g h A Aᶜ) ∨
    (∃ A B : Finset (Fin 5), ∃ o : Fin 5, {A, B} ∈ Partitions.splits ∧
      o ∉ A ∧ o ∉ B ∧ Nonredundant g h A B o) := by
  let A := factorSupport x.val
  let B := factorSupport y.val
  have dis := support_disjoint_of_not_reachable hs
  have ha : A ∈ (Finset.univ : Finset (Fin 5)).powerset := by simp
  have hb : B ∈ (Finset.univ : Finset (Fin 5)).powerset := by simp
  rcases two_block_cases A ha B hb dis hcx hcy with ⟨hA, he⟩ | ⟨hB, he⟩ | ⟨hab, o, hoa, hob⟩
  · exact Or.inl ⟨A, hA, x, y, rfl, he, hs⟩
  · exact Or.inl ⟨B, hB, y, x, rfl, he, fun h => hs h.symm⟩
  · exact Or.inr ⟨A, B, o, hab, hoa, hob, maximal_pair_nonredundant hx hy hs rfl rfl
      (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) hoa hob⟩

end Bresinsky
