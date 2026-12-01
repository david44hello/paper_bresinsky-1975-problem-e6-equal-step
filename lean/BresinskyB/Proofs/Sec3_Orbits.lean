/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import BresinskyB.Proofs.Sec2_NoWrap
import all Bresinsky.GeneratorGraph
import Mathlib.Tactic.Linarith

/-!
# Section 3 (Part 1): Pair-permutation symmetry, special four-sums, singleton budget, and 13-orbit classification

Establishes `S₃` pair-permutation invariance of `SixConstantStep` and
`compPartition`, proves the special four-sum budget (`≤ 6`), and proves
Lemma 3.1 (singleton budget `≤ 12` and the complete 13-orbit classification of
singleton-free four-sum-admissible Rosales component partitions).
-/

@[expose] public section

namespace BresinskyB.Proofs

open Bresinsky BresinskyB

/-! ### `S₃` pair-permutation invariance (`flip = false`) -/

theorem symPerm_false_even (σ : Equiv.Perm (Fin 3)) (j : Fin 3) :
    symPerm σ false ⟨2 * j.val, by omega⟩ = ⟨2 * (σ j).val, by omega⟩ := by
  ext
  simp only [symPerm, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
  have h1 : 2 * j.val / 2 = j.val := by omega
  have h2 : 2 * j.val % 2 = 0 := by omega
  have hfin : (⟨2 * j.val / 2, by omega⟩ : Fin 3) = j := Fin.ext h1
  rw [hfin, h2]
  omega

theorem symPerm_false_odd (σ : Equiv.Perm (Fin 3)) (j : Fin 3) :
    symPerm σ false ⟨2 * j.val + 1, by omega⟩ = ⟨2 * (σ j).val + 1, by omega⟩ := by
  ext
  simp only [symPerm, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
  have h1 : (2 * j.val + 1) / 2 = j.val := by omega
  have h2 : (2 * j.val + 1) % 2 = 1 := by omega
  have hfin : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin 3) = j := Fin.ext h1
  rw [hfin, h2]

theorem range_comp_symPerm (g : Fin 6 → ℕ) (σ : Equiv.Perm (Fin 3)) (flip : Bool) :
    Set.range (g ∘ symPerm σ flip) = Set.range g := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨symPerm σ flip i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨(symPerm σ flip).symm i, by simp⟩

theorem sixConstantStep_perm {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (σ : Equiv.Perm (Fin 3)) :
    SixConstantStep H (g ∘ symPerm σ false) F δ where
  hk := hS.hk
  finite_complement := hS.finite_complement
  injective := hS.injective.comp (symPerm σ false).injective
  generates := by rw [range_comp_symPerm, hS.generates]
  minimal := by rw [range_comp_symPerm, hS.minimal]
  symmetric := hS.symmetric
  hδ := hS.hδ
  step j := by
    change g (symPerm σ false ⟨2 * j.val + 1, by omega⟩) =
      g (symPerm σ false ⟨2 * j.val, by omega⟩) + δ
    rw [symPerm_false_odd, symPerm_false_even]
    exact hS.step (σ j)

theorem closure_range_comp_equiv (g : Fin 6 → ℕ) (e : Equiv.Perm (Fin 6)) :
    AddSubmonoid.closure (Set.range (g ∘ e)) = AddSubmonoid.closure (Set.range g) := by
  congr 1; ext x; constructor
  · rintro ⟨i, rfl⟩; exact ⟨e i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨e.symm i, by simp⟩

theorem face_singleton_comp (g : Fin 6 → ℕ) (e : Equiv.Perm (Fin 6)) (h : ℕ) (i : Fin 6) :
    SignedDivisorFace (AddSubmonoid.closure (Set.range (g ∘ e))) (g ∘ e) h {i} ↔
      SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {e i} := by
  rw [signedDivisorFace_singleton_iff, signedDivisorFace_singleton_iff, closure_range_comp_equiv]
  rfl

theorem face_pair_comp (g : Fin 6 → ℕ) (e : Equiv.Perm (Fin 6)) (h : ℕ)
    {i j : Fin 6} (hij : i ≠ j) :
    SignedDivisorFace (AddSubmonoid.closure (Set.range (g ∘ e))) (g ∘ e) h {i, j} ↔
      SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {e i, e j} := by
  have heij : e i ≠ e j := fun hEq => hij (e.injective hEq)
  rw [signedDivisorFace_pair_iff _ _ _ hij, signedDivisorFace_pair_iff _ _ _ heij,
    closure_range_comp_equiv]
  rfl

/-- Graph isomorphism induced by permuting generators via `e : Equiv.Perm (Fin 6)`. -/
noncomputable def graphIsoPerm (g : Fin 6 → ℕ) (e : Equiv.Perm (Fin 6)) (h : ℕ) :
    GeneratorGraph.graph (g ∘ e) h ≃g GeneratorGraph.graph g h where
  toFun v := ⟨e v.val, (face_singleton_comp g e h v.val).mp v.property⟩
  invFun v := ⟨e.symm v.val, (face_singleton_comp g e h (e.symm v.val)).mpr (by simpa using v.property)⟩
  left_inv v := by apply Subtype.ext; simp
  right_inv v := by apply Subtype.ext; simp
  map_rel_iff' := by
    intro a b
    show (⟨e a.val, _⟩ : GeneratorGraph.Vertex g h) ≠ ⟨e b.val, _⟩ ∧
        SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {e a.val, e b.val} ↔
      a ≠ b ∧ SignedDivisorFace (AddSubmonoid.closure (Set.range (g ∘ e))) (g ∘ e) h {a.val, b.val}
    have hne_iff : (⟨e a.val, (face_singleton_comp g e h a.val).mp a.property⟩ : GeneratorGraph.Vertex g h) ≠
        ⟨e b.val, (face_singleton_comp g e h b.val).mp b.property⟩ ↔ a ≠ b := by
      constructor
      · intro hne hab; exact hne (by subst hab; rfl)
      · intro hne heq; exact hne (Subtype.ext (e.injective (congrArg Subtype.val heq)))
    constructor
    · rintro ⟨hne, hface⟩
      have hab := hne_iff.mp hne
      have habv : a.val ≠ b.val := fun hEq => hab (Subtype.ext hEq)
      exact ⟨hab, (face_pair_comp g e h habv).mpr hface⟩
    · rintro ⟨hab, hface⟩
      have habv : a.val ≠ b.val := fun hEq => hab (Subtype.ext hEq)
      exact ⟨hne_iff.mpr hab, (face_pair_comp g e h habv).mp hface⟩

private theorem graphIsoPerm_val (g : Fin 6 → ℕ) (e : Equiv.Perm (Fin 6)) (h : ℕ)
    (v : GeneratorGraph.Vertex (g ∘ e) h) : (graphIsoPerm g e h v).val = e v.val := rfl

private theorem graphIsoPerm_symm_val (g : Fin 6 → ℕ) (e : Equiv.Perm (Fin 6)) (h : ℕ)
    (v : GeneratorGraph.Vertex g h) : ((graphIsoPerm g e h).symm v).val = e.symm v.val := rfl

private theorem iso_map_reachable {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (iso : G₁ ≃g G₂) {u v : α} (hr : G₁.Reachable u v) : G₂.Reachable (iso u) (iso v) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons hadj _ ih => exact (iso.map_rel_iff.mpr hadj).reachable.trans ih

theorem compPartition_perm_eq (g : Fin 6 → ℕ) (σ : Equiv.Perm (Fin 3)) (flip : Bool) (h : ℕ) :
    compPartition g h = actPartition σ flip (compPartition (g ∘ symPerm σ flip) h) := by
  classical
  set e := symPerm σ flip
  set iso := graphIsoPerm g e h
  ext A
  simp only [actPartition, Finset.mem_image, mem_compPartition_iff]
  constructor
  · rintro ⟨C, rfl⟩
    obtain ⟨v, hv⟩ := C.exists_rep
    set C' := (GeneratorGraph.graph (g ∘ e) h).connectedComponentMk (iso.symm v)
    refine ⟨compVertices (g ∘ e) h C', ⟨C', rfl⟩, ?_⟩
    ext x
    simp only [Finset.mem_image, compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, ⟨hyf, hymk⟩, rfl⟩
      have hprop : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {e y} :=
        (face_singleton_comp g e h y).mp hyf
      refine ⟨hprop, ?_⟩
      have hr : (GeneratorGraph.graph (g ∘ e) h).Reachable ⟨y, hyf⟩ (iso.symm v) :=
        SimpleGraph.ConnectedComponent.exact hymk
      have hr' : (GeneratorGraph.graph g h).Reachable (iso ⟨y, hyf⟩) v := by
        simpa using iso_map_reachable iso hr
      have heqv : (⟨e y, hprop⟩ : GeneratorGraph.Vertex g h) = iso ⟨y, hyf⟩ := Subtype.ext rfl
      rw [heqv]
      exact (SimpleGraph.ConnectedComponent.sound hr').trans hv
    · rintro ⟨hxf, hxmk⟩
      have hprop : SignedDivisorFace (AddSubmonoid.closure (Set.range (g ∘ e))) (g ∘ e) h {e.symm x} :=
        (face_singleton_comp g e h (e.symm x)).mpr (by simpa using hxf)
      refine ⟨e.symm x, ⟨hprop, ?_⟩, e.apply_symm_apply x⟩
      have hr : (GeneratorGraph.graph g h).Reachable ⟨x, hxf⟩ v :=
        SimpleGraph.ConnectedComponent.exact (hxmk.trans hv.symm)
      have hr' : (GeneratorGraph.graph (g ∘ e) h).Reachable (iso.symm ⟨x, hxf⟩) (iso.symm v) :=
        iso_map_reachable iso.symm hr
      have heqv : (⟨e.symm x, hprop⟩ : GeneratorGraph.Vertex (g ∘ e) h) = iso.symm ⟨x, hxf⟩ := Subtype.ext rfl
      rw [heqv]
      exact SimpleGraph.ConnectedComponent.sound hr'
  · rintro ⟨B, ⟨C', rfl⟩, rfl⟩
    obtain ⟨u, hu⟩ := C'.exists_rep
    set C := (GeneratorGraph.graph g h).connectedComponentMk (iso u)
    refine ⟨C, ?_⟩
    ext x
    simp only [Finset.mem_image, compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxf, hxmk⟩
      have hprop : SignedDivisorFace (AddSubmonoid.closure (Set.range (g ∘ e))) (g ∘ e) h {e.symm x} :=
        (face_singleton_comp g e h (e.symm x)).mpr (by simpa using hxf)
      refine ⟨e.symm x, ⟨hprop, ?_⟩, e.apply_symm_apply x⟩
      have hr : (GeneratorGraph.graph g h).Reachable ⟨x, hxf⟩ (iso u) :=
        SimpleGraph.ConnectedComponent.exact hxmk
      have hr' : (GeneratorGraph.graph (g ∘ e) h).Reachable (iso.symm ⟨x, hxf⟩) u := by
        simpa using iso_map_reachable iso.symm hr
      have heqv : (⟨e.symm x, hprop⟩ : GeneratorGraph.Vertex (g ∘ e) h) = iso.symm ⟨x, hxf⟩ := Subtype.ext rfl
      rw [heqv]
      exact (SimpleGraph.ConnectedComponent.sound hr').trans hu
    · rintro ⟨y, ⟨hyf, hymk⟩, rfl⟩
      have hprop : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {e y} :=
        (face_singleton_comp g e h y).mp hyf
      refine ⟨hprop, ?_⟩
      have hr : (GeneratorGraph.graph (g ∘ e) h).Reachable ⟨y, hyf⟩ u :=
        SimpleGraph.ConnectedComponent.exact (hymk.trans hu.symm)
      have hr' : (GeneratorGraph.graph g h).Reachable (iso ⟨y, hyf⟩) (iso u) :=
        iso_map_reachable iso hr
      have heqv : (⟨e y, hprop⟩ : GeneratorGraph.Vertex g h) = iso ⟨y, hyf⟩ := Subtype.ext rfl
      rw [heqv]
      exact SimpleGraph.ConnectedComponent.sound hr'

theorem actPartition_injective (σ : Equiv.Perm (Fin 3)) (flip : Bool) :
    Function.Injective (actPartition σ flip) := by
  intro P₁ P₂ hEq
  have hinj : Function.Injective (fun A : Finset (Fin 6) => A.image (symPerm σ flip)) :=
    Finset.image_injective (symPerm σ flip).injective
  exact Finset.image_injective hinj hEq

theorem compPartition_eq_act_iff (g : Fin 6 → ℕ) (σ : Equiv.Perm (Fin 3)) (flip : Bool)
    (P : Finset (Finset (Fin 6))) (h : ℕ) :
    compPartition g h = actPartition σ flip P ↔ compPartition (g ∘ symPerm σ flip) h = P := by
  rw [compPartition_perm_eq g σ flip h]
  exact (actPartition_injective σ flip).eq_iff

/-! ### Component partition basic structural lemmas -/

theorem compVertices_nonempty {e : ℕ} (g : Fin e → ℕ) (h : ℕ)
    (C : (GeneratorGraph.graph g h).ConnectedComponent) :
    (compVertices g h C).Nonempty := by
  classical
  obtain ⟨v, hv⟩ := C.exists_rep
  exact ⟨v.val, by simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨v.property, hv⟩⟩

theorem compPartition_nonempty_mem {e : ℕ} {g : Fin e → ℕ} {h : ℕ}
    {A : Finset (Fin e)} (hA : A ∈ compPartition g h) : A.Nonempty := by
  obtain ⟨C, rfl⟩ := mem_compPartition_iff.mp hA
  exact compVertices_nonempty g h C

theorem compPartition_disjoint {e : ℕ} {g : Fin e → ℕ} {h : ℕ}
    {A B : Finset (Fin e)} (hA : A ∈ compPartition g h) (hB : B ∈ compPartition g h)
    (hAB : A ≠ B) : Disjoint A B := by
  classical
  obtain ⟨CA, rfl⟩ := mem_compPartition_iff.mp hA
  obtain ⟨CB, rfl⟩ := mem_compPartition_iff.mp hB
  rw [Finset.disjoint_left]
  intro i hiA hiB
  simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
  obtain ⟨hfA, hcA⟩ := hiA
  obtain ⟨hfB, hcB⟩ := hiB
  have hCA : CA = CB := hcA.symm.trans hcB
  exact hAB (congrArg (compVertices g h) hCA)

theorem sum_compPartition_card_le {e : ℕ} (g : Fin e → ℕ) (h : ℕ) :
    ∑ A ∈ compPartition g h, A.card ≤ e := by
  classical
  have hpw : (compPartition g h : Set (Finset (Fin e))).PairwiseDisjoint id := by
    intro A hA B hB hAB
    exact compPartition_disjoint hA hB hAB
  change ∑ A ∈ compPartition g h, (id A).card ≤ e
  rw [← Finset.card_biUnion hpw]
  exact (Finset.card_le_univ _).trans (by simp)

theorem exists_neighbor_in_comp {e : ℕ} {g : Fin e → ℕ} {h : ℕ}
    {A : Finset (Fin e)} (hA : A ∈ compPartition g h) (h2 : 2 ≤ A.card)
    {u : Fin e} (hu : u ∈ A) :
    ∃ v ∈ A, v ≠ u ∧ hasRosalesEdge g h u v := by
  classical
  obtain ⟨C, rfl⟩ := mem_compPartition_iff.mp hA
  have hother : ∃ w ∈ compVertices g h C, w ≠ u := by
    by_contra hno
    push Not at hno
    have hsub : compVertices g h C ⊆ {u} := fun w hw => Finset.mem_singleton.mpr (hno w hw)
    have hle := Finset.card_le_card hsub
    simp at hle
    omega
  obtain ⟨w, hw, hwu⟩ := hother
  simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
  obtain ⟨huf, humk⟩ := hu
  obtain ⟨hwf, hwmk⟩ := hw
  have hr : (GeneratorGraph.graph g h).Reachable ⟨u, huf⟩ ⟨w, hwf⟩ :=
    SimpleGraph.ConnectedComponent.exact (humk.trans hwmk.symm)
  obtain ⟨p⟩ := hr
  cases p with
  | nil => exact absurd rfl hwu
  | @cons _ v _ hadj _ =>
    have hvC : v.val ∈ compVertices g h C := by
      simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨v.property, (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans humk⟩
    have hvu : v.val ≠ u := fun heq => hadj.1 (Subtype.ext heq.symm)
    exact ⟨v.val, hvC, hvu, fun heq => hvu heq.symm, hadj.2⟩

theorem hasRosalesEdge_symm {e : ℕ} {g : Fin e → ℕ} {h : ℕ} {u v : Fin e}
    (he : hasRosalesEdge g h u v) : hasRosalesEdge g h v u :=
  ⟨he.1.symm, by simpa [Finset.pair_comm] using he.2⟩

theorem compCount_le_three_of_singletonFree {g : Fin 6 → ℕ} {h : ℕ}
    (hsf : IsSingletonFree g h) : compCount g h ≤ 3 := by
  have hsum := sum_compPartition_card_le g h
  have h2 : ∑ A ∈ compPartition g h, 2 ≤ ∑ A ∈ compPartition g h, A.card :=
    Finset.sum_le_sum fun A hA => hsf A hA
  rw [Finset.sum_const, smul_eq_mul, compPartition_card_eq_compCount] at h2
  omega

theorem rhoContrib_eq_sum {e : ℕ} (g : Fin e → ℕ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g)))
    (P : ℕ → Prop) [DecidablePred P] :
    rhoContrib g hc P = ∑ h ∈ (bettiFinset g hc).filter P, (compCount g h - 1) := by
  unfold rhoContrib
  congr 1
  ext x
  simp

theorem rhoContrib_mono {e : ℕ} (g : Fin e → ℕ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g)))
    {P Q : ℕ → Prop} (hPQ : ∀ h, IsBetti g h → P h → Q h)
    (hg : ∀ i, 0 < g i) :
    rhoContrib g hc P ≤ rhoContrib g hc Q := by
  classical
  rw [rhoContrib_eq_sum, rhoContrib_eq_sum]
  refine Finset.sum_le_sum_of_subset fun h hh => ?_
  simp only [Finset.mem_filter] at hh ⊢
  exact ⟨hh.1, hPQ h ((mem_bettiFinset_iff hg hc).mp hh.1) hh.2⟩

theorem rhoContrib_or_le {e : ℕ} (g : Fin e → ℕ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g)))
    (P Q : ℕ → Prop) :
    rhoContrib g hc (fun h => P h ∨ Q h) ≤ rhoContrib g hc P + rhoContrib g hc Q := by
  classical
  rw [rhoContrib_eq_sum, rhoContrib_eq_sum, rhoContrib_eq_sum]
  have hsub : (bettiFinset g hc).filter (fun h => P h ∨ Q h) ⊆
      (bettiFinset g hc).filter P ∪ (bettiFinset g hc).filter Q := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_union] at hh ⊢
    rcases hh.2 with hp | hq
    · exact Or.inl ⟨hh.1, hp⟩
    · exact Or.inr ⟨hh.1, hq⟩
  have hunion := Finset.sum_union_inter (s₁ := (bettiFinset g hc).filter P)
    (s₂ := (bettiFinset g hc).filter Q) (f := fun h => compCount g h - 1)
  have hle := Finset.sum_le_sum_of_subset (f := fun h => compCount g h - 1) hsub
  omega

/-! ### Running-text claim (Sec. 3 opening): Special four-sums contribute at most 6 -/

theorem special_foursums_budget_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (_hS : SixConstantStep H g F δ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    rhoContrib g hc (fun h => IsSingletonFree g h ∧ IsSpecialFourSum g h) ≤ 6 := by
  classical
  rw [rhoContrib_eq_sum]
  set S := (bettiFinset g hc).filter (fun h => IsSingletonFree g h ∧ IsSpecialFourSum g h)
  have hsub : S ⊆ {g 0 + g 3, g 0 + g 5, g 2 + g 5} := by
    intro h hh
    have hh' := Finset.mem_filter.mp hh
    simp only [IsSpecialFourSum, Finset.mem_insert, Finset.mem_singleton] at hh' ⊢
    exact hh'.2.2
  have hcard : S.card ≤ 3 :=
    (Finset.card_le_card hsub).trans (by
      calc ({g 0 + g 3, g 0 + g 5, g 2 + g 5} : Finset ℕ).card
          ≤ ({g 0 + g 5, g 2 + g 5} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({g 2 + g 5} : Finset ℕ).card + 1 + 1 := by
            have := Finset.card_insert_le (g 0 + g 5) {g 2 + g 5}; omega
        _ = 3 := by simp)
  have hterm : ∀ h ∈ S, compCount g h - 1 ≤ 2 := by
    intro h hh
    have hh' := (Finset.mem_filter.mp hh).2.1
    have hle3 := compCount_le_three_of_singletonFree hh'
    omega
  calc ∑ h ∈ S, (compCount g h - 1)
      ≤ ∑ _h ∈ S, 2 := Finset.sum_le_sum hterm
    _ = S.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 6 := by omega

/-! ### Lemma 3.1(1): Singleton-containing Betti elements contribute at most 12 -/

private theorem singleton_comp_is_multiple {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} {i : Fin 6}
    (hsing : {i} ∈ compPartition g h) :
    (∃ m : ℕ, 1 ≤ m ∧ h = m * g i) ∧
    (2 ≤ compCount g h → ∃ j : Fin 6, j ≠ i ∧ IntMem H ((h : ℤ) - g j)) := by
  have hmem_i : IntMem H ((h : ℤ) - g i) := by
    rw [← hS.generates]
    exact mem_rosales_of_mem_compPartition hsing (Finset.mem_singleton_self i)
  have hno_edge : ∀ j : Fin 6, j ≠ i → ¬ IntMem H ((h : ℤ) - g i - g j) := by
    intro j hji hface
    have hhi : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {i} := by
      rw [signedDivisorFace_singleton_iff, hS.generates]; exact hmem_i
    have hsub_j : IntMem H ((h : ℤ) - g j) := by
      obtain ⟨m, hm, heq⟩ := hface
      refine ⟨m + g i, H.add_mem hm (hS.gen_mem i), by omega⟩
    have hhj : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g h {j} := by
      rw [signedDivisorFace_singleton_iff, hS.generates]; exact hsub_j
    have hadj : (GeneratorGraph.graph g h).Adj ⟨i, hhi⟩ ⟨j, hhj⟩ := by
      refine ⟨fun heq => hji (congrArg Subtype.val heq).symm, ?_⟩
      rw [signedDivisorFace_pair_iff _ g h hji.symm, hS.generates]
      exact hface
    obtain ⟨C, hC⟩ := mem_compPartition_iff.mp hsing
    have hiC : i ∈ compVertices g h C := by rw [hC]; exact Finset.mem_singleton_self i
    classical
    simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hiC
    have hjC : j ∈ compVertices g h C := by
      simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hhj, (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans hiC.2⟩
    rw [hC, Finset.mem_singleton] at hjC
    exact hji hjC
  constructor
  · obtain ⟨r, hr, hreq⟩ := hmem_i
    have hr_cl : r ∈ AddSubmonoid.closure (Set.range g) := by rwa [hS.generates]
    obtain ⟨x, hx⟩ := (mem_closure_iff_weightedDegree g).mp hr_cl
    have hx0 : ∀ j : Fin 6, j ≠ i → x j = 0 := by
      intro j hji
      by_contra hne
      have hpos : 1 ≤ x j := by omega
      have hle : g j ≤ r := by
        calc g j ≤ x j * g j := Nat.le_mul_of_pos_left (g j) hpos
          _ ≤ weightedDegree g x :=
              Finset.single_le_sum (f := fun k => x k * g k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          _ = r := hx
      have hdiff_mem : r - g j ∈ H := by
        let x' : Fin 6 → ℕ := fun k => if k = j then x k - 1 else x k
        have hdeg : weightedDegree g x' + g j = weightedDegree g x := by
          unfold weightedDegree
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have hsum_eq : ∑ k ∈ Finset.univ.erase j, x' k * g k =
              ∑ k ∈ Finset.univ.erase j, x k * g k := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            simp [x', hkj]
          rw [hsum_eq]
          simp only [x', ↓reduceIte]
          have : (x j - 1) * g j + g j = x j * g j := by
            cases hxj : x j with
            | zero => omega
            | succ n => simp [Nat.succ_mul]
          omega
        have : r - g j = weightedDegree g x' := by omega
        rw [this, ← hS.generates]
        exact (mem_closure_iff_weightedDegree g).mpr ⟨x', rfl⟩
      apply hno_edge j hji
      exact ⟨r - g j, hdiff_mem, by omega⟩
    have hr_eq : r = x i * g i := by
      rw [← hx]
      unfold weightedDegree
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h0 : ∑ k ∈ Finset.univ.erase i, x k * g k = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [hx0 k (Finset.mem_erase.mp hk).1, zero_mul]
      omega
    refine ⟨x i + 1, by omega, ?_⟩
    have : h = r + g i := by omega
    rw [this, hr_eq, Nat.add_mul, one_mul]
  · intro h2
    have hcard : 2 ≤ (compPartition g h).card := by rwa [compPartition_card_eq_compCount]
    have hex : ∃ B ∈ compPartition g h, B ≠ {i} := by
      by_contra hno
      push Not at hno
      have hsub : compPartition g h ⊆ {{i}} := fun B hB => Finset.mem_singleton.mpr (hno B hB)
      have := Finset.card_le_card hsub
      simp at this; omega
    obtain ⟨B, hB, hBne⟩ := hex
    obtain ⟨j, hjB⟩ := compPartition_nonempty_mem hB
    have hji : j ≠ i := by
      intro heq
      subst heq
      have hdisj := compPartition_disjoint hB hsing hBne
      exact Finset.disjoint_left.mp hdisj hjB (Finset.mem_singleton_self j)
    refine ⟨j, hji, ?_⟩
    rw [← hS.generates]
    exact mem_rosales_of_mem_compPartition hB hjB

private theorem singleton_unique {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h₁ h₂ : ℕ} {i : Fin 6}
    (hb₁ : 2 ≤ compCount g h₁) (hb₂ : 2 ≤ compCount g h₂)
    (hs₁ : {i} ∈ compPartition g h₁) (hs₂ : {i} ∈ compPartition g h₂) :
    h₁ = h₂ := by
  obtain ⟨⟨m₁, hm₁, heq₁⟩, hj₁⟩ := singleton_comp_is_multiple hS hs₁
  obtain ⟨⟨m₂, hm₂, heq₂⟩, hj₂⟩ := singleton_comp_is_multiple hS hs₂
  have hlt_contra : ∀ (a b m n : ℕ), 1 ≤ m → m < n → a = m * g i → b = n * g i →
      2 ≤ compCount g a → {i} ∈ compPartition g a → {i} ∈ compPartition g b → False := by
    intro a b m n hm hmn ha hb hba hsa hsb
    obtain ⟨_, hja⟩ := singleton_comp_is_multiple hS hsa
    obtain ⟨j, hji, hjmem⟩ := hja hba
    obtain ⟨r, hr, hreq⟩ := hjmem
    have hgi_mem : (n - m - 1) * g i ∈ H := by
      induction (n - m - 1) with
      | zero => simp [H.zero_mem]
      | succ k ih => rw [Nat.succ_mul]; exact H.add_mem ih (hS.gen_mem i)
    have hface : IntMem H ((b : ℤ) - g i - g j) := by
      refine ⟨(n - m - 1) * g i + r, H.add_mem hgi_mem hr, ?_⟩
      have hmul : (n - m - 1) * g i + g i + m * g i = n * g i := by
        have : n - m - 1 + 1 + m = n := by omega
        calc (n - m - 1) * g i + g i + m * g i
            = (n - m - 1 + 1 + m) * g i := by ring
          _ = n * g i := by rw [this]
      omega
    have hhi : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g b {i} := by
      rw [signedDivisorFace_singleton_iff]
      exact mem_rosales_of_mem_compPartition hsb (Finset.mem_singleton_self i)
    have hhj : SignedDivisorFace (AddSubmonoid.closure (Set.range g)) g b {j} := by
      rw [signedDivisorFace_singleton_iff, hS.generates]
      obtain ⟨t, ht, hteq⟩ := hface
      exact ⟨t + g i, H.add_mem ht (hS.gen_mem i), by omega⟩
    have hadj : (GeneratorGraph.graph g b).Adj ⟨i, hhi⟩ ⟨j, hhj⟩ := by
      refine ⟨fun heq => hji (congrArg Subtype.val heq).symm, ?_⟩
      rw [signedDivisorFace_pair_iff _ g b hji.symm, hS.generates]
      exact hface
    obtain ⟨C, hC⟩ := mem_compPartition_iff.mp hsb
    have hiC : i ∈ compVertices g b C := by rw [hC]; exact Finset.mem_singleton_self i
    classical
    simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hiC
    have hjC : j ∈ compVertices g b C := by
      simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hhj, (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans hiC.2⟩
    rw [hC, Finset.mem_singleton] at hjC
    exact hji hjC
  rcases Nat.lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact absurd (hlt_contra h₁ h₂ m₁ m₂ hm₁ hlt heq₁ heq₂ hb₁ hs₁ hs₂) id
  · rw [heq₁, heq₂]
  · exact absurd (hlt_contra h₂ h₁ m₂ m₁ hm₂ hgt heq₂ heq₁ hb₂ hs₂ hs₁) id

theorem singleton_budget_le_12 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    rhoContrib g hc (IsSingletonContaining g) ≤ 12 := by
  classical
  rw [rhoContrib_eq_sum]
  set S := (bettiFinset g hc).filter (IsSingletonContaining g)
  let singOf (h : ℕ) : Finset (Fin 6) :=
    Finset.univ.filter (fun i => {i} ∈ compPartition g h)
  have hsing_card : ∀ h ∈ S,
      (singOf h).card = ((compPartition g h).filter (fun A => A.card = 1)).card := by
    intro h _
    apply Finset.card_bij (fun i _ => ({i} : Finset (Fin 6)))
    · intro i hi
      simp only [singOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi]
    · intro i₁ _ i₂ _ heq
      exact Finset.singleton_injective heq
    · intro A hA
      simp only [Finset.mem_filter] at hA
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hA.2
      exact ⟨i, by simp [singOf, hA.1], rfl⟩
  have hterm : ∀ h ∈ S, compCount g h - 1 ≤ 2 * (singOf h).card := by
    intro h hh
    have hh' := hh
    simp only [S, Finset.mem_filter, IsSingletonContaining] at hh'
    obtain ⟨A₀, hA₀, hA₀1⟩ := hh'.2
    set s := ((compPartition g h).filter (fun A => A.card = 1)).card
    set r := ((compPartition g h).filter (fun A => 2 ≤ A.card)).card
    have hs1 : 1 ≤ s := Finset.card_pos.mpr ⟨A₀, by simp [hA₀, hA₀1]⟩
    have hsplit : compCount g h = s + r := by
      rw [← compPartition_card_eq_compCount]
      have hdisj : Disjoint ((compPartition g h).filter (fun A => A.card = 1))
          ((compPartition g h).filter (fun A => 2 ≤ A.card)) := by
        rw [Finset.disjoint_left]; intro A h1 h2
        simp only [Finset.mem_filter] at h1 h2; omega
      have hunion : compPartition g h = (compPartition g h).filter (fun A => A.card = 1) ∪
          (compPartition g h).filter (fun A => 2 ≤ A.card) := by
        ext A; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hA
          have hne := (compPartition_nonempty_mem hA).card_pos
          by_cases h1 : A.card = 1
          · exact Or.inl ⟨hA, h1⟩
          · exact Or.inr ⟨hA, by omega⟩
        · rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hbound : s + 2 * r ≤ 6 := by
      have hsum := sum_compPartition_card_le g h
      have hdisj : Disjoint ((compPartition g h).filter (fun A => A.card = 1))
          ((compPartition g h).filter (fun A => 2 ≤ A.card)) := by
        rw [Finset.disjoint_left]; intro A h1 h2
        simp only [Finset.mem_filter] at h1 h2; omega
      have hunion : compPartition g h = (compPartition g h).filter (fun A => A.card = 1) ∪
          (compPartition g h).filter (fun A => 2 ≤ A.card) := by
        ext A; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hA
          have hne := (compPartition_nonempty_mem hA).card_pos
          by_cases h1 : A.card = 1
          · exact Or.inl ⟨hA, h1⟩
          · exact Or.inr ⟨hA, by omega⟩
        · rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA
      rw [hunion, Finset.sum_union hdisj] at hsum
      have h1 : s ≤ ∑ A ∈ (compPartition g h).filter (fun A => A.card = 1), A.card := by
        calc s = ∑ _A ∈ (compPartition g h).filter (fun A => A.card = 1), 1 := by simp [s]
          _ ≤ _ := Finset.sum_le_sum fun A hA => by simp only [Finset.mem_filter] at hA; omega
      have h2 : 2 * r ≤ ∑ A ∈ (compPartition g h).filter (fun A => 2 ≤ A.card), A.card := by
        calc 2 * r = ∑ _A ∈ (compPartition g h).filter (fun A => 2 ≤ A.card), 2 := by
              rw [Finset.sum_const, smul_eq_mul]; omega
          _ ≤ _ := Finset.sum_le_sum fun A hA => by simp only [Finset.mem_filter] at hA; exact hA.2
      omega
    rw [hsing_card h hh]
    omega
  have hpw : (S : Set ℕ).PairwiseDisjoint singOf := by
    intro h₁ hh₁ h₂ hh₂ hne
    change Disjoint (singOf h₁) (singOf h₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [singOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    simp only [S, Finset.mem_coe, Finset.mem_filter] at hh₁ hh₂
    have hb₁ := ((mem_bettiFinset_iff hS.gen_pos hc).mp hh₁.1).2
    have hb₂ := ((mem_bettiFinset_iff hS.gen_pos hc).mp hh₂.1).2
    exact hne (singleton_unique hS hb₁ hb₂ hi₁ hi₂)
  have hsum_sing : ∑ h ∈ S, (singOf h).card ≤ 6 := by
    rw [← Finset.card_biUnion hpw]
    exact (Finset.card_le_univ _).trans (by simp)
  calc ∑ h ∈ S, (compCount g h - 1)
      ≤ ∑ h ∈ S, 2 * (singOf h).card := Finset.sum_le_sum hterm
    _ = 2 * ∑ h ∈ S, (singOf h).card := by rw [Finset.mul_sum]
    _ ≤ 12 := by omega

/-! ### Lemma 3.1(2): Complete 13-orbit classification via finite decidable enumeration -/

/-- The matched-pair mate of `u ∈ Fin 6` (`2i ↔ 2i + 1`). -/
def pairMate (u : Fin 6) : Fin 6 :=
  ⟨2 * (u.val / 2) + (1 - u.val % 2), by omega⟩

/-- Purely combinatorial four-sum admissibility of a singleton-free partition `P` of `Fin 6`. -/
def IsAdmissiblePartition (P : Finset (Finset (Fin 6))) : Prop :=
  2 ≤ P.card ∧
  (∀ A ∈ P, 2 ≤ A.card) ∧
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
  (∀ A ∈ P, ∀ u ∈ A, ∃ v ∈ A, v ≠ u ∧
    ((u.val / 2 = v.val / 2 ∨ u.val % 2 = v.val % 2) ∨
     (pairMate u ∈ A ∧ pairMate v ∈ A)))

/-- Every singleton-free Betti element outside `{g₀+g₃, g₀+g₅, g₂+g₅}` has an
admissible component partition (by Lemma 2.1). -/
theorem compPartition_admissible {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ}
    (hbetti : IsBetti g h) (hsf : IsSingletonFree g h) (hnots : ¬ IsSpecialFourSum g h) :
    IsAdmissiblePartition (compPartition g h) := by
  refine ⟨by rw [compPartition_card_eq_compCount]; exact hbetti.2, hsf,
    fun A hA B hB hAB => compPartition_disjoint hA hB hAB, ?_⟩
  intro A hA u hu
  obtain ⟨v, hv, hvu, hedge⟩ := exists_neighbor_in_comp hA (hsf A hA) hu
  refine ⟨v, hv, hvu, ?_⟩
  by_cases hpair : u.val / 2 = v.val / 2
  · exact Or.inl (Or.inl hpair)
  · by_cases hpar : u.val % 2 = v.val % 2
    · exact Or.inl (Or.inr hpar)
    · right
      have hhH : h ∈ H := by
        have hmem := mem_rosales_of_mem_compPartition hA hu
        rw [hS.generates] at hmem
        obtain ⟨r, hr, hreq⟩ := hmem
        have : h = r + g u := by omega
        rw [this]; exact H.add_mem hr (hS.gen_mem u)
      have hcollapse : ∃ C ∈ compPartition g h,
          u ∈ C ∧ pairMate u ∈ C ∧ v ∈ C ∧ pairMate v ∈ C := by
        by_cases hu0 : u.val % 2 = 0
        · have hv1 : v.val % 2 = 1 := by omega
          set pi : Fin 3 := ⟨u.val / 2, by omega⟩
          set pj : Fin 3 := ⟨v.val / 2, by omega⟩
          have hpij : pi ≠ pj := fun hEq => hpair (congrArg Fin.val hEq)
          have hu_eq : u = ⟨2 * pi.val, by omega⟩ := Fin.ext (by simp [pi]; omega)
          have hv_eq : v = ⟨2 * pj.val + 1, by omega⟩ := Fin.ext (by simp [pj]; omega)
          have hmu_eq : pairMate u = ⟨2 * pi.val + 1, by omega⟩ := Fin.ext (by simp [pairMate, pi, hu0])
          have hmv_eq : pairMate v = ⟨2 * pj.val, by omega⟩ := Fin.ext (by simp [pairMate, pj, hv1])
          have hedge' : hasRosalesEdge g h ⟨2 * pi.val, by omega⟩ ⟨2 * pj.val + 1, by omega⟩ := by
            rwa [← hu_eq, ← hv_eq]
          obtain ⟨C, hC, h1, h2, h3, h4⟩ := lemma_2_1_edge_collapse_proved hS hhH hnots hpij hedge'
          exact ⟨C, hC, hu_eq ▸ h1, hmu_eq ▸ h2, hv_eq ▸ h4, hmv_eq ▸ h3⟩
        · have hu1 : u.val % 2 = 1 := by omega
          have hv0 : v.val % 2 = 0 := by omega
          set pi : Fin 3 := ⟨v.val / 2, by omega⟩
          set pj : Fin 3 := ⟨u.val / 2, by omega⟩
          have hpij : pi ≠ pj := fun hEq => hpair (congrArg Fin.val hEq).symm
          have hv_eq : v = ⟨2 * pi.val, by omega⟩ := Fin.ext (by simp [pi]; omega)
          have hu_eq : u = ⟨2 * pj.val + 1, by omega⟩ := Fin.ext (by simp [pj]; omega)
          have hmv_eq : pairMate v = ⟨2 * pi.val + 1, by omega⟩ := Fin.ext (by simp [pairMate, pi, hv0])
          have hmu_eq : pairMate u = ⟨2 * pj.val, by omega⟩ := Fin.ext (by simp [pairMate, pj, hu1])
          have hedge' : hasRosalesEdge g h ⟨2 * pi.val, by omega⟩ ⟨2 * pj.val + 1, by omega⟩ := by
            rw [← hv_eq, ← hu_eq]; exact hasRosalesEdge_symm hedge
          obtain ⟨C, hC, h1, h2, h3, h4⟩ := lemma_2_1_edge_collapse_proved hS hhH hnots hpij hedge'
          exact ⟨C, hC, hu_eq ▸ h4, hmu_eq ▸ h3, hv_eq ▸ h1, hmv_eq ▸ h2⟩
      obtain ⟨C, hC, huC, hmuC, _, hmvC⟩ := hcollapse
      have hCA : C = A := by
        by_contra hne
        exact Finset.disjoint_left.mp (compPartition_disjoint hC hA hne) huC hu
      subst hCA
      exact ⟨hmuC, hmvC⟩

/-- Explicit list of all 6 permutations of `Fin 3`. -/
def s3Perms : List (Equiv.Perm (Fin 3)) :=
  [ 1,
    Equiv.swap 0 1,
    Equiv.swap 0 2,
    Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 1 2 * Equiv.swap 0 1 ]

theorem mem_s3Perms (σ : Equiv.Perm (Fin 3)) : σ ∈ s3Perms := by
  have h012 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨
      (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨
      (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) := by decide
  have h01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
  have h02 : σ 0 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  have h12 : σ 1 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  rcases h012 (σ 0) (σ 1) (σ 2) h01 h02 h12 with
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · have : σ = 1 := by
      ext x; fin_cases x <;> simp [h0, h1, h2]
    subst this; simp [s3Perms]
  · have : σ = Equiv.swap 0 1 := by
      apply Equiv.ext; intro x; fin_cases x <;> (simp [h0, h1, h2]; try decide)
    subst this; simp [s3Perms]
  · have : σ = Equiv.swap 0 2 := by
      apply Equiv.ext; intro x; fin_cases x <;> (simp [h0, h1, h2]; try decide)
    subst this; simp [s3Perms]
  · have : σ = Equiv.swap 1 2 := by
      apply Equiv.ext; intro x; fin_cases x <;> (simp [h0, h1, h2]; try decide)
    subst this; simp [s3Perms]
  · have : σ = Equiv.swap 0 1 * Equiv.swap 1 2 := by
      apply Equiv.ext; intro x; fin_cases x <;> (simp [h0, h1, h2]; try decide)
    subst this; simp [s3Perms]
  · have : σ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
      apply Equiv.ext; intro x; fin_cases x <;> (simp [h0, h1, h2]; try decide)
    subst this; simp [s3Perms]

/-- Computable `InOrbit` check on concrete `Finset (Finset (Fin 6))` partitions. -/
private def inOrbitB (R P : Finset (Finset (Fin 6))) : Bool :=
  s3Perms.any fun σ =>
    decide (actPartition σ false R = P) || decide (actPartition σ true R = P)

private theorem inOrbit_iff_inOrbitB (R P : Finset (Finset (Fin 6))) :
    InOrbit R P ↔ inOrbitB R P = true := by
  simp only [InOrbit, inOrbitB, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨σ, flip, hEq⟩
    refine ⟨σ, mem_s3Perms σ, ?_⟩
    cases flip
    · exact Or.inl hEq
    · exact Or.inr hEq
  · rintro ⟨σ, _, hEq | hEq⟩
    · exact ⟨σ, false, hEq⟩
    · exact ⟨σ, true, hEq⟩

/-- Fast bitmask encoding of a subset of `Fin 6` (as a `Nat` in `0..63`) and
a partition coloring `Fin 6 → Fin 4` (decoded from `n < 4096`). -/
private def decodeColor (n : ℕ) (i : Fin 6) : Fin 4 :=
  ⟨(n / 4 ^ i.val) % 4, Nat.mod_lt _ (by omega)⟩

private def encodeColor (c : Fin 6 → Fin 4) : ℕ :=
  (c 0).val + 4 * (c 1).val + 16 * (c 2).val + 64 * (c 3).val + 256 * (c 4).val + 1024 * (c 5).val

private theorem decodeColor_encodeColor (c : Fin 6 → Fin 4) :
    decodeColor (encodeColor c) = c := by
  funext i
  ext
  have h0 := (c 0).isLt; have h1 := (c 1).isLt; have h2 := (c 2).isLt
  have h3 := (c 3).isLt; have h4 := (c 4).isLt; have h5 := (c 5).isLt
  fin_cases i <;> simp [decodeColor, encodeColor] <;> omega

private theorem encodeColor_lt (c : Fin 6 → Fin 4) : encodeColor c < 4096 := by
  have h0 := (c 0).isLt; have h1 := (c 1).isLt; have h2 := (c 2).isLt
  have h3 := (c 3).isLt; have h4 := (c 4).isLt; have h5 := (c 5).isLt
  unfold encodeColor; omega

private def colorCount (c : Fin 6 → Fin 4) (k : Fin 4) : ℕ :=
  (if c 0 == k then 1 else 0) + (if c 1 == k then 1 else 0) + (if c 2 == k then 1 else 0) +
  (if c 3 == k then 1 else 0) + (if c 4 == k then 1 else 0) + (if c 5 == k then 1 else 0)

private def firstIdx (c : Fin 6 → Fin 4) (k : Fin 4) : ℕ :=
  if c 0 == k then 0 else if c 1 == k then 1 else if c 2 == k then 2
  else if c 3 == k then 3 else if c 4 == k then 4 else if c 5 == k then 5 else 6

/-- Canonical admissible coloring predicate (matches exact partitions with 2 or 3 blocks of size ≥ 2
ordered by minimum vertex). -/
private def isCanAdmColor (c : Fin 6 → Fin 4) : Bool :=
  let c1 := colorCount c 1
  let c2 := colorCount c 2
  let c3 := colorCount c 3
  decide (2 ≤ c1) && decide (2 ≤ c2) && (decide (c3 = 0) || decide (2 ≤ c3)) &&
  decide (firstIdx c 1 < firstIdx c 2) &&
  (decide (c3 = 0) || decide (firstIdx c 2 < firstIdx c 3)) &&
  (List.finRange 6).all fun u =>
    c u == 0 ||
    (List.finRange 6).any fun v =>
      (v != u) && (c v == c u) &&
      ((u.val / 2 == v.val / 2) || (u.val % 2 == v.val % 2) ||
       ((c (pairMate u) == c u) && (c (pairMate v) == c u)))

/-- Direct fast representation of the 13 orbit representatives as `Fin 6 → Fin 4` colorings. -/
private def repColors : List (Fin 6 → Fin 4) :=
  [ ![1, 1, 2, 2, 3, 3], -- {{0,1},{2,3},{4,5}}
    ![1, 1, 2, 2, 0, 0], -- {{0,1},{2,3}}
    ![1, 1, 2, 2, 2, 2], -- {{0,1},{2,3,4,5}}
    ![1, 2, 1, 2, 0, 0], -- {{0,2},{1,3}}
    ![1, 2, 1, 2, 1, 2], -- {{0,2,4},{1,3,5}}
    ![1, 1, 2, 3, 2, 3], -- {{0,1},{2,4},{3,5}}
    ![1, 1, 1, 2, 2, 2], -- {{0,1,2},{3,4,5}}
    ![1, 2, 1, 0, 2, 2], -- {{0,2},{1,4,5}}
    ![1, 2, 1, 2, 0, 2], -- {{0,2},{1,3,5}}
    ![1, 2, 1, 2, 2, 2], -- {{0,2},{1,3,4,5}}
    ![1, 2, 1, 0, 0, 2], -- {{0,2},{1,5}}
    ![1, 1, 2, 0, 2, 0], -- {{0,1},{2,4}}
    ![1, 1, 2, 2, 2, 0]  -- {{0,1},{2,3,4}}
  ]

/-- Exact 6-element list of pair permutations as concrete functions `Fin 3 → Fin 3`. -/
private def s3Funs : List (Fin 3 → Fin 3) :=
  [ ![0, 1, 2], ![1, 0, 2], ![2, 1, 0], ![0, 2, 1], ![1, 2, 0], ![2, 0, 1] ]

private def symImg (f : Fin 3 → Fin 3) (flip : Bool) (i : Fin 6) : Fin 6 :=
  ⟨2 * (f ⟨i.val / 2, by omega⟩).val + (if flip then 1 - i.val % 2 else i.val % 2), by
    have := (f ⟨i.val / 2, by omega⟩).isLt; cases flip <;> simp <;> omega⟩

/-- Two colorings define the same partition of a subset of `Fin 6` under `(f, flip)`. -/
private def samePartAct (r c : Fin 6 → Fin 4) (f : Fin 3 → Fin 3) (flip : Bool) : Bool :=
  (List.finRange 6).all fun i =>
    let fi := symImg f flip i
    ((r i != 0) == (c fi != 0)) &&
    (List.finRange 6).all fun j =>
      let fj := symImg f flip j
      ((r i != 0 && r i == r j) == (c fi != 0 && c fi == c fj))

private def inAny13ColorB (c : Fin 6 → Fin 4) : Bool :=
  repColors.any fun r =>
    s3Funs.any fun f =>
      samePartAct r c f false || samePartAct r c f true

private def allPow2C : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, p => p lo
  | d + 1, lo, p => allPow2C d lo p && allPow2C d (lo + 2 ^ d) p

private theorem allPow2C_iff (d lo : ℕ) (p : ℕ → Bool) :
    allPow2C d lo p = true ↔ ∀ k, lo ≤ k → k < lo + 2 ^ d → p k = true := by
  induction d generalizing lo with
  | zero =>
    simp only [allPow2C, Nat.pow_zero]
    constructor
    · intro h k hlo hk; have : k = lo := by omega
      subst this; exact h
    · intro h; exact h lo le_rfl (by omega)
  | succ m ih =>
    simp only [allPow2C, Bool.and_eq_true, ih]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    constructor
    · rintro ⟨hL, hR⟩ k hlo hk
      by_cases hmid : k < lo + 2 ^ m
      · exact hL k hlo hmid
      · exact hR k (by omega) (by omega)
    · intro h
      exact ⟨fun k hlo hk => h k hlo (by omega), fun k hlo hk => h k (by omega) (by omega)⟩

private theorem check_all_4096_colors :
    allPow2C 12 0 (fun n => !isCanAdmColor (decodeColor n) || inAny13ColorB (decodeColor n)) = true := by
  decide

private theorem check_13_distinct :
    (List.finRange all13OrbitReps.length).all (fun i =>
      (List.finRange all13OrbitReps.length).all fun j =>
        (i == j) || !inOrbitB (all13OrbitReps.get i) (all13OrbitReps.get j)) = true := by
  decide

private def partOfColor (c : Fin 6 → Fin 4) : Finset (Finset (Fin 6)) :=
  (({1, 2, 3} : Finset (Fin 4)).filter (fun k => ∃ i : Fin 6, c i = k)).image
    (fun k => Finset.univ.filter (fun i : Fin 6 => c i = k))

private theorem repColors_match :
    (List.finRange 13).all (fun idx =>
      decide (partOfColor (repColors.get (idx.cast (by decide))) =
              all13OrbitReps.get (idx.cast (by decide)))) = true := by
  decide

private theorem s3Fun_exists_perm (f : Fin 3 → Fin 3) (hf : f ∈ s3Funs) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ x : Fin 3, σ x = f x := by
  simp only [s3Funs, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide⟩
  · exact ⟨Equiv.swap 0 2, by decide⟩
  · exact ⟨Equiv.swap 1 2, by decide⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide⟩
  · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, by decide⟩

private theorem actPartition_eq_of_samePartAct {r c : Fin 6 → Fin 4}
    {σ : Equiv.Perm (Fin 3)} {flip : Bool} {f : Fin 3 → Fin 3}
    (hσ : ∀ x : Fin 3, σ x = f x)
    (hsame : samePartAct r c f flip = true) :
    actPartition σ flip (partOfColor r) = partOfColor c := by
  have hsym : ∀ i : Fin 6, symPerm σ flip i = symImg f flip i := by
    intro i; ext; simp [symPerm, symImg, hσ]
  have hsame' : ∀ i : Fin 6,
      ((r i ≠ 0) ↔ (c (symPerm σ flip i) ≠ 0)) ∧
      ∀ j : Fin 6, ((r i ≠ 0 ∧ r i = r j) ↔ (c (symPerm σ flip i) ≠ 0 ∧ c (symPerm σ flip i) = c (symPerm σ flip j))) := by
    intro i
    simp only [samePartAct, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.and_eq_true, beq_iff_eq] at hsame
    have hi := hsame i
    rw [← hsym i] at hi
    refine ⟨by
      have h1 : (r i != 0) = true ↔ (c (symPerm σ flip i) != 0) = true := by rw [hi.1]
      simpa [bne_iff_ne] using h1, fun j => ?_⟩
    have hj := hi.2 j
    rw [← hsym j] at hj
    have hj' : (r i != 0 && r i == r j) = true ↔
        (c (symPerm σ flip i) != 0 && c (symPerm σ flip i) == c (symPerm σ flip j)) = true := by
      rw [hj]
    simpa [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using hj'
  set e := symPerm σ flip
  ext A
  simp only [actPartition, partOfColor, Finset.mem_image, Finset.mem_filter,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨B, ⟨k, ⟨hk123, i, hir⟩, rfl⟩, rfl⟩
    have hk0 : k ≠ 0 := by rcases hk123 with h | h | h <;> rw [h] <;> decide
    have hri0 : r i ≠ 0 := by rw [hir]; exact hk0
    have hci0 : c (e i) ≠ 0 := (hsame' i).1.mp hri0
    refine ⟨c (e i), ⟨?_, e i, rfl⟩, ?_⟩
    · have : ∀ x : Fin 4, x ≠ 0 → x = 1 ∨ x = 2 ∨ x = 3 := by decide
      exact this _ hci0
    · ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hcy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        have hce : c (e i) = c (e (e.symm y)) := by rw [e.apply_symm_apply, hcy]
        have := ((hsame' i).2 (e.symm y)).mpr ⟨hci0, hce⟩
        exact this.2.symm.trans hir
      · rintro ⟨j, hjr, rfl⟩
        have hrij : r i = r j := hir.trans hjr.symm
        exact ((hsame' i).2 j).mp ⟨hri0, hrij⟩ |>.2.symm
  · rintro ⟨k, ⟨hk123, y, hyk⟩, rfl⟩
    set i := e.symm y
    have hk0 : k ≠ 0 := by rcases hk123 with h | h | h <;> rw [h] <;> decide
    have hci0 : c (e i) ≠ 0 := by rw [e.apply_symm_apply, hyk]; exact hk0
    have hri0 : r i ≠ 0 := (hsame' i).1.mpr hci0
    refine ⟨Finset.univ.filter (fun j : Fin 6 => r j = r i), ⟨r i, ⟨?_, i, rfl⟩, rfl⟩, ?_⟩
    · have : ∀ x : Fin 4, x ≠ 0 → x = 1 ∨ x = 2 ∨ x = 3 := by decide
      exact this _ hri0
    · ext z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hjr, rfl⟩
        have := ((hsame' i).2 j).mp ⟨hri0, hjr.symm⟩
        rw [← this.2, e.apply_symm_apply, hyk]
      · intro hcz
        refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        have hce : c (e i) = c (e (e.symm z)) := by rw [e.apply_symm_apply, e.apply_symm_apply, hyk, hcz]
        exact (((hsame' i).2 (e.symm z)).mpr ⟨hci0, hce⟩).2.symm

theorem admissible_in_13_orbits {P : Finset (Finset (Fin 6))}
    (hadm : IsAdmissiblePartition P) :
    ∃ R ∈ all13OrbitReps, InOrbit R P := by
  classical
  rcases hadm with ⟨hcard2, hsz2, hdisj, hnbr⟩
  have hsum : ∑ A ∈ P, A.card ≤ 6 := by
    have hpw : (P : Set (Finset (Fin 6))).PairwiseDisjoint id := fun A hA B hB hne => hdisj A hA B hB hne
    change ∑ A ∈ P, (id A).card ≤ 6
    rw [← Finset.card_biUnion hpw]
    exact (Finset.card_le_univ _).trans (by simp)
  have hcard3 : P.card ≤ 3 := by
    have h2 : ∑ A ∈ P, 2 ≤ ∑ A ∈ P, A.card := Finset.sum_le_sum fun A hA => hsz2 A hA
    rw [Finset.sum_const, smul_eq_mul] at h2
    omega
  have hne : ∀ A ∈ P, A.Nonempty := fun A hA => Finset.card_pos.mp (by have := hsz2 A hA; omega)
  -- Construct canonical coloring `c : Fin 6 → Fin 4` ordered by minimum element of each block.
  have hblocks : ∃ (c : Fin 6 → Fin 4), partOfColor c = P ∧ isCanAdmColor c = true := by
    have h23 : P.card = 2 ∨ P.card = 3 := by omega
    rcases h23 with hc2 | hc3
    · obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp hc2
      have hA_ne : A.Nonempty := hne A (by simp)
      have hB_ne : B.Nonempty := hne B (by simp)
      have hAB_disj : Disjoint A B := hdisj A (by simp) B (by simp) hAB
      have hmin_ne : A.min' hA_ne ≠ B.min' hB_ne := fun hEq =>
        Finset.disjoint_left.mp hAB_disj (Finset.min'_mem A hA_ne) (hEq ▸ Finset.min'_mem B hB_ne)
      -- WLOG order A₁, A₂ so A₁.min' < A₂.min'
      have hex_ord : ∃ (A₁ A₂ : Finset (Fin 6)), {A, B} = ({A₁, A₂} : Finset (Finset (Fin 6))) ∧
          Disjoint A₁ A₂ ∧ 2 ≤ A₁.card ∧ 2 ≤ A₂.card ∧
          ∃ (h1 : A₁.Nonempty) (h2 : A₂.Nonempty), A₁.min' h1 < A₂.min' h2 := by
        rcases lt_or_gt_of_ne hmin_ne with hlt | hgt
        · exact ⟨A, B, rfl, hAB_disj, hsz2 A (by simp), hsz2 B (by simp), hA_ne, hB_ne, hlt⟩
        · exact ⟨B, A, Finset.pair_comm A B, hAB_disj.symm, hsz2 B (by simp), hsz2 A (by simp), hB_ne, hA_ne, hgt⟩
      obtain ⟨A₁, A₂, hPeq, hD12, hsz1, hsz2', h1ne, h2ne, hmin12⟩ := hex_ord
      let c : Fin 6 → Fin 4 := fun i => if i ∈ A₁ then 1 else if i ∈ A₂ then 2 else 0
      have hc1 : ∀ i, c i = 1 ↔ i ∈ A₁ := fun i => by
        simp only [c]; split_ifs with h1 h2 <;> simp [h1]
      have hc2' : ∀ i, c i = 2 ↔ i ∈ A₂ := fun i => by
        simp only [c]; split_ifs with h1 h2
        · constructor
          · intro h; exact absurd h (by decide)
          · intro hi2; exact absurd hi2 (Finset.disjoint_left.mp hD12 h1)
        · simp [h2]
        · simp [h2]
      have hc3' : ∀ i, c i ≠ 3 := fun i => by simp only [c]; split_ifs <;> decide
      have hpart : partOfColor c = {A, B} := by
        rw [hPeq]
        ext X
        simp only [partOfColor, Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨k, ⟨hk123, i, hik⟩, rfl⟩
          rcases hk123 with rfl | rfl | rfl
          · left; ext j; simp [hc1]
          · right; ext j; simp [hc2']
          · exact absurd hik (hc3' i)
        · rintro (rfl | rfl)
          · obtain ⟨i, hi⟩ := h1ne
            refine ⟨1, ⟨Or.inl rfl, i, (hc1 i).mpr hi⟩, ?_⟩
            ext j; simp [hc1]
          · obtain ⟨i, hi⟩ := h2ne
            refine ⟨2, ⟨Or.inr (Or.inl rfl), i, (hc2' i).mpr hi⟩, ?_⟩
            ext j; simp [hc2']
      have hcnt : ∀ k, colorCount c k = (Finset.univ.filter (fun i : Fin 6 => c i = k)).card := by
        intro k
        rw [Finset.card_filter, Fin.sum_univ_six]
        simp [colorCount, beq_iff_eq]
      have hcnt1 : colorCount c 1 = A₁.card := by
        rw [hcnt]; congr 1; ext i; simp [hc1]
      have hcnt2 : colorCount c 2 = A₂.card := by
        rw [hcnt]; congr 1; ext i; simp [hc2']
      have hcnt3 : colorCount c 3 = 0 := by
        rw [hcnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; exact hc3' i
      have hfirst : ∀ (X : Finset (Fin 6)) (hX : X.Nonempty) (k : Fin 4),
          (∀ i, c i = k ↔ i ∈ X) → firstIdx c k = (X.min' hX).val := by
        intro X hX k hck
        have hmem := Finset.min'_mem X hX
        have hle : ∀ i : Fin 6, i ∈ X → (X.min' hX).val ≤ i.val := fun i hi => Finset.min'_le X i hi
        have hck' : ∀ i : Fin 6, (c i == k) = true ↔ i ∈ X := fun i => by simp [beq_iff_eq, hck]
        unfold firstIdx
        by_cases h0 : (c 0 == k) = true
        · simp only [h0, ↓reduceIte]
          have := hle 0 ((hck' 0).mp h0); omega
        · simp only [Bool.not_eq_true] at h0; simp only [h0, Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : (c 1 == k) = true
          · simp only [h1, ↓reduceIte]
            have hle1 := hle 1 ((hck' 1).mp h1)
            have hne0 : X.min' hX ≠ 0 := fun heq => by
              have := (hck' 0).mpr (heq ▸ hmem); rw [h0] at this; exact absurd this (by decide)
            have : (X.min' hX).val ≠ 0 := fun h => hne0 (Fin.ext h)
            omega
          · simp only [Bool.not_eq_true] at h1; simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : (c 2 == k) = true
            · simp only [h2, ↓reduceIte]
              have hle2 := hle 2 ((hck' 2).mp h2)
              have hm0 : X.min' hX ≠ 0 := fun heq => by
                have := (hck' 0).mpr (heq ▸ hmem); rw [h0] at this; exact absurd this (by decide)
              have hm1 : X.min' hX ≠ 1 := fun heq => by
                have := (hck' 1).mpr (heq ▸ hmem); rw [h1] at this; exact absurd this (by decide)
              have : (X.min' hX).val ≠ 0 := fun h => hm0 (Fin.ext h)
              have : (X.min' hX).val ≠ 1 := fun h => hm1 (Fin.ext h)
              omega
            · simp only [Bool.not_eq_true] at h2; simp only [h2, Bool.false_eq_true, ↓reduceIte]
              by_cases h3 : (c 3 == k) = true
              · simp only [h3, ↓reduceIte]
                have hle3 := hle 3 ((hck' 3).mp h3)
                have hm0 : X.min' hX ≠ 0 := fun heq => by have := (hck' 0).mpr (heq ▸ hmem); rw [h0] at this; exact absurd this (by decide)
                have hm1 : X.min' hX ≠ 1 := fun heq => by have := (hck' 1).mpr (heq ▸ hmem); rw [h1] at this; exact absurd this (by decide)
                have hm2 : X.min' hX ≠ 2 := fun heq => by have := (hck' 2).mpr (heq ▸ hmem); rw [h2] at this; exact absurd this (by decide)
                have : (X.min' hX).val ≠ 0 := fun h => hm0 (Fin.ext h)
                have : (X.min' hX).val ≠ 1 := fun h => hm1 (Fin.ext h)
                have : (X.min' hX).val ≠ 2 := fun h => hm2 (Fin.ext h)
                omega
              · simp only [Bool.not_eq_true] at h3; simp only [h3, Bool.false_eq_true, ↓reduceIte]
                by_cases h4 : (c 4 == k) = true
                · simp only [h4, ↓reduceIte]
                  have hle4 := hle 4 ((hck' 4).mp h4)
                  have hm0 : X.min' hX ≠ 0 := fun heq => by have := (hck' 0).mpr (heq ▸ hmem); rw [h0] at this; exact absurd this (by decide)
                  have hm1 : X.min' hX ≠ 1 := fun heq => by have := (hck' 1).mpr (heq ▸ hmem); rw [h1] at this; exact absurd this (by decide)
                  have hm2 : X.min' hX ≠ 2 := fun heq => by have := (hck' 2).mpr (heq ▸ hmem); rw [h2] at this; exact absurd this (by decide)
                  have hm3 : X.min' hX ≠ 3 := fun heq => by have := (hck' 3).mpr (heq ▸ hmem); rw [h3] at this; exact absurd this (by decide)
                  have : (X.min' hX).val ≠ 0 := fun h => hm0 (Fin.ext h)
                  have : (X.min' hX).val ≠ 1 := fun h => hm1 (Fin.ext h)
                  have : (X.min' hX).val ≠ 2 := fun h => hm2 (Fin.ext h)
                  have : (X.min' hX).val ≠ 3 := fun h => hm3 (Fin.ext h)
                  omega
                · simp only [Bool.not_eq_true] at h4; simp only [h4, Bool.false_eq_true, ↓reduceIte]
                  have h5 : (c 5 == k) = true := by
                    have hval : X.min' hX = 5 := by
                      have hm0 : X.min' hX ≠ 0 := fun heq => by have := (hck' 0).mpr (heq ▸ hmem); rw [h0] at this; exact absurd this (by decide)
                      have hm1 : X.min' hX ≠ 1 := fun heq => by have := (hck' 1).mpr (heq ▸ hmem); rw [h1] at this; exact absurd this (by decide)
                      have hm2 : X.min' hX ≠ 2 := fun heq => by have := (hck' 2).mpr (heq ▸ hmem); rw [h2] at this; exact absurd this (by decide)
                      have hm3 : X.min' hX ≠ 3 := fun heq => by have := (hck' 3).mpr (heq ▸ hmem); rw [h3] at this; exact absurd this (by decide)
                      have hm4 : X.min' hX ≠ 4 := fun heq => by have := (hck' 4).mpr (heq ▸ hmem); rw [h4] at this; exact absurd this (by decide)
                      have hlt := (X.min' hX).isLt
                      apply Fin.ext; dsimp
                      have : (X.min' hX).val ≠ 0 := fun h => hm0 (Fin.ext h)
                      have : (X.min' hX).val ≠ 1 := fun h => hm1 (Fin.ext h)
                      have : (X.min' hX).val ≠ 2 := fun h => hm2 (Fin.ext h)
                      have : (X.min' hX).val ≠ 3 := fun h => hm3 (Fin.ext h)
                      have : (X.min' hX).val ≠ 4 := fun h => hm4 (Fin.ext h)
                      omega
                    exact (hck' 5).mpr (hval ▸ hmem)
                  simp only [h5, ↓reduceIte]
                  have hm0 : X.min' hX ≠ 0 := fun heq => by have := (hck' 0).mpr (heq ▸ hmem); rw [h0] at this; exact absurd this (by decide)
                  have hm1 : X.min' hX ≠ 1 := fun heq => by have := (hck' 1).mpr (heq ▸ hmem); rw [h1] at this; exact absurd this (by decide)
                  have hm2 : X.min' hX ≠ 2 := fun heq => by have := (hck' 2).mpr (heq ▸ hmem); rw [h2] at this; exact absurd this (by decide)
                  have hm3 : X.min' hX ≠ 3 := fun heq => by have := (hck' 3).mpr (heq ▸ hmem); rw [h3] at this; exact absurd this (by decide)
                  have hm4 : X.min' hX ≠ 4 := fun heq => by have := (hck' 4).mpr (heq ▸ hmem); rw [h4] at this; exact absurd this (by decide)
                  have hlt := (X.min' hX).isLt
                  have : (X.min' hX).val ≠ 0 := fun h => hm0 (Fin.ext h)
                  have : (X.min' hX).val ≠ 1 := fun h => hm1 (Fin.ext h)
                  have : (X.min' hX).val ≠ 2 := fun h => hm2 (Fin.ext h)
                  have : (X.min' hX).val ≠ 3 := fun h => hm3 (Fin.ext h)
                  have : (X.min' hX).val ≠ 4 := fun h => hm4 (Fin.ext h)
                  omega
      refine ⟨c, hpart, ?_⟩
      simp only [isCanAdmColor, hcnt1, hcnt2, hcnt3, hfirst A₁ h1ne 1 hc1, hfirst A₂ h2ne 2 hc2',
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
        List.mem_finRange, true_and, true_implies, beq_iff_eq, bne_iff_ne]
      refine ⟨⟨⟨⟨⟨hsz1, hsz2'⟩, Or.inl trivial⟩, hmin12⟩, Or.inl trivial⟩, fun u => ?_⟩
      by_cases hu0 : c u = 0
      · exact Or.inl hu0
      · right
        have hblk : (u ∈ A₁ ∧ c u = 1) ∨ (u ∈ A₂ ∧ c u = 2) := by
          simp only [c] at hu0 ⊢
          split_ifs at hu0 ⊢ with h1 h2
          · exact Or.inl ⟨h1, rfl⟩
          · exact Or.inr ⟨h2, rfl⟩
          · exact absurd rfl hu0
        rcases hblk with ⟨hu1, hcu⟩ | ⟨hu2, hcu⟩
        · have hA1mem : A₁ ∈ ({A, B} : Finset (Finset (Fin 6))) := by rw [hPeq]; simp
          obtain ⟨v, hv, hvu, hor⟩ := hnbr A₁ hA1mem u hu1
          refine ⟨v, ⟨hvu, (hc1 v).mpr hv |>.trans hcu.symm⟩, ?_⟩
          rcases hor with (hp | hpar) | ⟨hmu, hmv⟩
          · exact Or.inl (Or.inl hp)
          · exact Or.inl (Or.inr hpar)
          · exact Or.inr ⟨(hc1 _).mpr hmu |>.trans hcu.symm, (hc1 _).mpr hmv |>.trans hcu.symm⟩
        · have hA2mem : A₂ ∈ ({A, B} : Finset (Finset (Fin 6))) := by rw [hPeq]; simp
          obtain ⟨v, hv, hvu, hor⟩ := hnbr A₂ hA2mem u hu2
          refine ⟨v, ⟨hvu, (hc2' v).mpr hv |>.trans hcu.symm⟩, ?_⟩
          rcases hor with (hp | hpar) | ⟨hmu, hmv⟩
          · exact Or.inl (Or.inl hp)
          · exact Or.inl (Or.inr hpar)
          · exact Or.inr ⟨(hc2' _).mpr hmu |>.trans hcu.symm, (hc2' _).mpr hmv |>.trans hcu.symm⟩
    · obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := Finset.card_eq_three.mp hc3
      have hA_ne : A.Nonempty := hne A (by simp)
      have hB_ne : B.Nonempty := hne B (by simp)
      have hC_ne : C.Nonempty := hne C (by simp)
      have hDAB : Disjoint A B := hdisj A (by simp) B (by simp) hAB
      have hDAC : Disjoint A C := hdisj A (by simp) C (by simp) hAC
      have hDBC : Disjoint B C := hdisj B (by simp) C (by simp) hBC
      have hminAB : A.min' hA_ne ≠ B.min' hB_ne := fun h =>
        Finset.disjoint_left.mp hDAB (Finset.min'_mem A hA_ne) (h ▸ Finset.min'_mem B hB_ne)
      have hminAC : A.min' hA_ne ≠ C.min' hC_ne := fun h =>
        Finset.disjoint_left.mp hDAC (Finset.min'_mem A hA_ne) (h ▸ Finset.min'_mem C hC_ne)
      have hminBC : B.min' hB_ne ≠ C.min' hC_ne := fun h =>
        Finset.disjoint_left.mp hDBC (Finset.min'_mem B hB_ne) (h ▸ Finset.min'_mem C hC_ne)
      -- Sort the three blocks by their minimum elements
      have hex_ord : ∃ (A₁ A₂ A₃ : Finset (Fin 6)),
          ({A, B, C} : Finset (Finset (Fin 6))) = {A₁, A₂, A₃} ∧
          Disjoint A₁ A₂ ∧ Disjoint A₁ A₃ ∧ Disjoint A₂ A₃ ∧
          2 ≤ A₁.card ∧ 2 ≤ A₂.card ∧ 2 ≤ A₃.card ∧
          ∃ (h1 : A₁.Nonempty) (h2 : A₂.Nonempty) (h3 : A₃.Nonempty),
            A₁.min' h1 < A₂.min' h2 ∧ A₂.min' h2 < A₃.min' h3 := by
        have htr : ∀ {X Y Z : Finset (Fin 6)} (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty),
            X.min' hX ≠ Y.min' hY → X.min' hX ≠ Z.min' hZ → Y.min' hY ≠ Z.min' hZ →
            (X.min' hX < Y.min' hY ∧ Y.min' hY < Z.min' hZ) ∨
            (X.min' hX < Z.min' hZ ∧ Z.min' hZ < Y.min' hY) ∨
            (Y.min' hY < X.min' hX ∧ X.min' hX < Z.min' hZ) ∨
            (Y.min' hY < Z.min' hZ ∧ Z.min' hZ < X.min' hX) ∨
            (Z.min' hZ < X.min' hX ∧ X.min' hX < Y.min' hY) ∨
            (Z.min' hZ < Y.min' hY ∧ Y.min' hY < X.min' hX) := by
          intro X Y Z hX hY hZ h1 h2 h3
          rcases lt_or_gt_of_ne h1 with hxy | hyx <;>
          rcases lt_or_gt_of_ne h2 with hxz | hzx <;>
          rcases lt_or_gt_of_ne h3 with hyz | hzy <;> first | omega | tauto
        have hsA := hsz2 A (by simp); have hsB := hsz2 B (by simp); have hsC := hsz2 C (by simp)
        rcases htr hA_ne hB_ne hC_ne hminAB hminAC hminBC with
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨A, B, C, rfl, hDAB, hDAC, hDBC, hsA, hsB, hsC, hA_ne, hB_ne, hC_ne, h1, h2⟩
        · exact ⟨A, C, B, by ext X; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by tauto, by tauto⟩, hDAC, hDAB, hDBC.symm, hsA, hsC, hsB, hA_ne, hC_ne, hB_ne, h1, h2⟩
        · exact ⟨B, A, C, by ext X; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by tauto, by tauto⟩, hDAB.symm, hDBC, hDAC, hsB, hsA, hsC, hB_ne, hA_ne, hC_ne, h1, h2⟩
        · exact ⟨B, C, A, by ext X; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by tauto, by tauto⟩, hDBC, hDAB.symm, hDAC.symm, hsB, hsC, hsA, hB_ne, hC_ne, hA_ne, h1, h2⟩
        · exact ⟨C, A, B, by ext X; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by tauto, by tauto⟩, hDAC.symm, hDBC.symm, hDAB, hsC, hsA, hsB, hC_ne, hA_ne, hB_ne, h1, h2⟩
        · exact ⟨C, B, A, by ext X; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by tauto, by tauto⟩, hDBC.symm, hDAC.symm, hDAB.symm, hsC, hsB, hsA, hC_ne, hB_ne, hA_ne, h1, h2⟩
      obtain ⟨A₁, A₂, A₃, hPeq, hD12, hD13, hD23, hsz1, hsz2', hsz3, h1ne, h2ne, h3ne, hmin12, hmin23⟩ := hex_ord
      let c : Fin 6 → Fin 4 := fun i => if i ∈ A₁ then 1 else if i ∈ A₂ then 2 else if i ∈ A₃ then 3 else 0
      have hc1 : ∀ i, c i = 1 ↔ i ∈ A₁ := fun i => by simp only [c]; split_ifs with h1 h2 h3 <;> simp [h1]
      have hc2' : ∀ i, c i = 2 ↔ i ∈ A₂ := fun i => by
        simp only [c]; split_ifs with h1 h2 h3
        · exact ⟨fun h => absurd h (by decide), fun hi2 => absurd hi2 (Finset.disjoint_left.mp hD12 h1)⟩
        · simp [h2]
        · simp [h2]
        · simp [h2]
      have hc3' : ∀ i, c i = 3 ↔ i ∈ A₃ := fun i => by
        simp only [c]; split_ifs with h1 h2 h3
        · exact ⟨fun h => absurd h (by decide), fun hi3 => absurd hi3 (Finset.disjoint_left.mp hD13 h1)⟩
        · exact ⟨fun h => absurd h (by decide), fun hi3 => absurd hi3 (Finset.disjoint_left.mp hD23 h2)⟩
        · simp [h3]
        · simp [h3]
      have hpart : partOfColor c = {A, B, C} := by
        rw [hPeq]
        ext X
        simp only [partOfColor, Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨k, ⟨hk123, _, _⟩, rfl⟩
          rcases hk123 with rfl | rfl | rfl
          · left; ext j; simp [hc1]
          · right; left; ext j; simp [hc2']
          · right; right; ext j; simp [hc3']
        · rintro (rfl | rfl | rfl)
          · obtain ⟨i, hi⟩ := h1ne
            exact ⟨1, ⟨Or.inl rfl, i, (hc1 i).mpr hi⟩, by ext j; simp [hc1]⟩
          · obtain ⟨i, hi⟩ := h2ne
            exact ⟨2, ⟨Or.inr (Or.inl rfl), i, (hc2' i).mpr hi⟩, by ext j; simp [hc2']⟩
          · obtain ⟨i, hi⟩ := h3ne
            exact ⟨3, ⟨Or.inr (Or.inr rfl), i, (hc3' i).mpr hi⟩, by ext j; simp [hc3']⟩
      have hcnt : ∀ k, colorCount c k = (Finset.univ.filter (fun i : Fin 6 => c i = k)).card := by
        intro k; rw [Finset.card_filter, Fin.sum_univ_six]; simp [colorCount, beq_iff_eq]
      have hcnt1 : colorCount c 1 = A₁.card := by rw [hcnt]; congr 1; ext i; simp [hc1]
      have hcnt2 : colorCount c 2 = A₂.card := by rw [hcnt]; congr 1; ext i; simp [hc2']
      have hcnt3 : colorCount c 3 = A₃.card := by rw [hcnt]; congr 1; ext i; simp [hc3']
      have hfirst : ∀ (X : Finset (Fin 6)) (hX : X.Nonempty) (k : Fin 4),
          (∀ i, c i = k ↔ i ∈ X) → firstIdx c k = (X.min' hX).val := by
        intro X hX k hck
        have hmem := Finset.min'_mem X hX
        have hle : ∀ i : Fin 6, i ∈ X → (X.min' hX).val ≤ i.val := fun i hi => Finset.min'_le X i hi
        have hck' : ∀ i : Fin 6, (c i == k) = true ↔ i ∈ X := fun i => by simp [beq_iff_eq, hck]
        unfold firstIdx
        by_cases h0 : (c 0 == k) = true
        · simp only [h0, ↓reduceIte]; have := hle 0 ((hck' 0).mp h0); omega
        · simp only [Bool.not_eq_true] at h0; simp only [h0, Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : (c 1 == k) = true
          · simp only [h1, ↓reduceIte]
            have hle1 := hle 1 ((hck' 1).mp h1)
            have hm0 : (X.min' hX).val ≠ 0 := fun h => by
              have := (hck' 0).mpr ((Fin.ext h : X.min' hX = 0) ▸ hmem); rw [h0] at this; exact absurd this (by decide)
            omega
          · simp only [Bool.not_eq_true] at h1; simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : (c 2 == k) = true
            · simp only [h2, ↓reduceIte]
              have hle2 := hle 2 ((hck' 2).mp h2)
              have hm0 : (X.min' hX).val ≠ 0 := fun h => by have := (hck' 0).mpr ((Fin.ext h : X.min' hX = 0) ▸ hmem); rw [h0] at this; exact absurd this (by decide)
              have hm1 : (X.min' hX).val ≠ 1 := fun h => by have := (hck' 1).mpr ((Fin.ext h : X.min' hX = 1) ▸ hmem); rw [h1] at this; exact absurd this (by decide)
              omega
            · simp only [Bool.not_eq_true] at h2; simp only [h2, Bool.false_eq_true, ↓reduceIte]
              by_cases h3 : (c 3 == k) = true
              · simp only [h3, ↓reduceIte]
                have hle3 := hle 3 ((hck' 3).mp h3)
                have hm0 : (X.min' hX).val ≠ 0 := fun h => by have := (hck' 0).mpr ((Fin.ext h : X.min' hX = 0) ▸ hmem); rw [h0] at this; exact absurd this (by decide)
                have hm1 : (X.min' hX).val ≠ 1 := fun h => by have := (hck' 1).mpr ((Fin.ext h : X.min' hX = 1) ▸ hmem); rw [h1] at this; exact absurd this (by decide)
                have hm2 : (X.min' hX).val ≠ 2 := fun h => by have := (hck' 2).mpr ((Fin.ext h : X.min' hX = 2) ▸ hmem); rw [h2] at this; exact absurd this (by decide)
                omega
              · simp only [Bool.not_eq_true] at h3; simp only [h3, Bool.false_eq_true, ↓reduceIte]
                by_cases h4 : (c 4 == k) = true
                · simp only [h4, ↓reduceIte]
                  have hle4 := hle 4 ((hck' 4).mp h4)
                  have hm0 : (X.min' hX).val ≠ 0 := fun h => by have := (hck' 0).mpr ((Fin.ext h : X.min' hX = 0) ▸ hmem); rw [h0] at this; exact absurd this (by decide)
                  have hm1 : (X.min' hX).val ≠ 1 := fun h => by have := (hck' 1).mpr ((Fin.ext h : X.min' hX = 1) ▸ hmem); rw [h1] at this; exact absurd this (by decide)
                  have hm2 : (X.min' hX).val ≠ 2 := fun h => by have := (hck' 2).mpr ((Fin.ext h : X.min' hX = 2) ▸ hmem); rw [h2] at this; exact absurd this (by decide)
                  have hm3 : (X.min' hX).val ≠ 3 := fun h => by have := (hck' 3).mpr ((Fin.ext h : X.min' hX = 3) ▸ hmem); rw [h3] at this; exact absurd this (by decide)
                  omega
                · simp only [Bool.not_eq_true] at h4; simp only [h4, Bool.false_eq_true, ↓reduceIte]
                  have hlt := (X.min' hX).isLt
                  have hm0 : (X.min' hX).val ≠ 0 := fun h => by have := (hck' 0).mpr ((Fin.ext h : X.min' hX = 0) ▸ hmem); rw [h0] at this; exact absurd this (by decide)
                  have hm1 : (X.min' hX).val ≠ 1 := fun h => by have := (hck' 1).mpr ((Fin.ext h : X.min' hX = 1) ▸ hmem); rw [h1] at this; exact absurd this (by decide)
                  have hm2 : (X.min' hX).val ≠ 2 := fun h => by have := (hck' 2).mpr ((Fin.ext h : X.min' hX = 2) ▸ hmem); rw [h2] at this; exact absurd this (by decide)
                  have hm3 : (X.min' hX).val ≠ 3 := fun h => by have := (hck' 3).mpr ((Fin.ext h : X.min' hX = 3) ▸ hmem); rw [h3] at this; exact absurd this (by decide)
                  have hm4 : (X.min' hX).val ≠ 4 := fun h => by have := (hck' 4).mpr ((Fin.ext h : X.min' hX = 4) ▸ hmem); rw [h4] at this; exact absurd this (by decide)
                  have h5val : X.min' hX = 5 := Fin.ext (by omega)
                  have h5 : (c 5 == k) = true := (hck' 5).mpr (h5val ▸ hmem)
                  simp only [h5, ↓reduceIte]
                  omega
      refine ⟨c, hpart, ?_⟩
      simp only [isCanAdmColor, hcnt1, hcnt2, hcnt3, hfirst A₁ h1ne 1 hc1, hfirst A₂ h2ne 2 hc2',
        hfirst A₃ h3ne 3 hc3', Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.any_eq_true, List.mem_finRange, true_and, true_implies,
        beq_iff_eq, bne_iff_ne]
      refine ⟨⟨⟨⟨⟨hsz1, hsz2'⟩, Or.inr hsz3⟩, hmin12⟩, Or.inr hmin23⟩, fun u => ?_⟩
      by_cases hu0 : c u = 0
      · exact Or.inl hu0
      · right
        have hblk : (u ∈ A₁ ∧ c u = 1) ∨ (u ∈ A₂ ∧ c u = 2) ∨ (u ∈ A₃ ∧ c u = 3) := by
          simp only [c] at hu0 ⊢
          split_ifs at hu0 ⊢ with h1 h2 h3
          · exact Or.inl ⟨h1, rfl⟩
          · exact Or.inr (Or.inl ⟨h2, rfl⟩)
          · exact Or.inr (Or.inr ⟨h3, rfl⟩)
          · exact absurd rfl hu0
        rcases hblk with ⟨hu1, hcu⟩ | ⟨hu2, hcu⟩ | ⟨hu3, hcu⟩
        · have hmem : A₁ ∈ ({A, B, C} : Finset (Finset (Fin 6))) := by rw [hPeq]; simp
          obtain ⟨v, hv, hvu, hor⟩ := hnbr A₁ hmem u hu1
          refine ⟨v, ⟨hvu, (hc1 v).mpr hv |>.trans hcu.symm⟩, ?_⟩
          rcases hor with (hp | hpar) | ⟨hmu, hmv⟩
          · exact Or.inl (Or.inl hp)
          · exact Or.inl (Or.inr hpar)
          · exact Or.inr ⟨(hc1 _).mpr hmu |>.trans hcu.symm, (hc1 _).mpr hmv |>.trans hcu.symm⟩
        · have hmem : A₂ ∈ ({A, B, C} : Finset (Finset (Fin 6))) := by rw [hPeq]; simp
          obtain ⟨v, hv, hvu, hor⟩ := hnbr A₂ hmem u hu2
          refine ⟨v, ⟨hvu, (hc2' v).mpr hv |>.trans hcu.symm⟩, ?_⟩
          rcases hor with (hp | hpar) | ⟨hmu, hmv⟩
          · exact Or.inl (Or.inl hp)
          · exact Or.inl (Or.inr hpar)
          · exact Or.inr ⟨(hc2' _).mpr hmu |>.trans hcu.symm, (hc2' _).mpr hmv |>.trans hcu.symm⟩
        · have hmem : A₃ ∈ ({A, B, C} : Finset (Finset (Fin 6))) := by rw [hPeq]; simp
          obtain ⟨v, hv, hvu, hor⟩ := hnbr A₃ hmem u hu3
          refine ⟨v, ⟨hvu, (hc3' v).mpr hv |>.trans hcu.symm⟩, ?_⟩
          rcases hor with (hp | hpar) | ⟨hmu, hmv⟩
          · exact Or.inl (Or.inl hp)
          · exact Or.inl (Or.inr hpar)
          · exact Or.inr ⟨(hc3' _).mpr hmu |>.trans hcu.symm, (hc3' _).mpr hmv |>.trans hcu.symm⟩
  obtain ⟨c, hpart, hcan⟩ := hblocks
  have hchk := (allPow2C_iff 12 0 _).mp check_all_4096_colors (encodeColor c) (Nat.zero_le _) (by
    have := encodeColor_lt c; omega)
  rw [decodeColor_encodeColor] at hchk
  simp only [Bool.or_eq_true, Bool.not_eq_true', hcan] at hchk
  have hin := hchk.resolve_left (by decide)
  simp only [inAny13ColorB, List.any_eq_true, Bool.or_eq_true] at hin
  obtain ⟨r, hr_mem, f, hf_mem, hsame⟩ := hin
  obtain ⟨σ, hσ⟩ := s3Fun_exists_perm f hf_mem
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hr_mem
  have hidx13 : idx.val < 13 := by simpa [repColors] using idx.isLt
  have hmatch := (List.all_eq_true.mp repColors_match) ⟨idx.val, hidx13⟩ (List.mem_finRange _)
  simp only [decide_eq_true_eq] at hmatch
  have hr_part : partOfColor r = all13OrbitReps.get ⟨idx.val, by simpa [all13OrbitReps, pureMatchedReps, witnessOrbitReps, remainingOrbitReps] using hidx13⟩ := by
    rw [← hidx]; exact hmatch
  refine ⟨all13OrbitReps.get ⟨idx.val, by simpa [all13OrbitReps, pureMatchedReps, witnessOrbitReps, remainingOrbitReps] using hidx13⟩,
    List.get_mem _ _, ?_⟩
  rw [← hr_part, ← hpart]
  rcases hsame with hF | hT
  · exact ⟨σ, false, actPartition_eq_of_samePartAct hσ hF⟩
  · exact ⟨σ, true, actPartition_eq_of_samePartAct hσ hT⟩

theorem lemma_3_1_orbits13_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    rhoContrib g hc (IsSingletonContaining g) ≤ 12 ∧
    all13OrbitReps.length = 13 ∧
    (∀ i j : Fin all13OrbitReps.length, i ≠ j →
      ¬ InOrbit (all13OrbitReps.get i) (all13OrbitReps.get j)) ∧
    (∀ h : ℕ, IsBetti g h → IsSingletonFree g h → ¬ IsSpecialFourSum g h →
      ∃ R ∈ all13OrbitReps, InOrbit R (compPartition g h)) := by
  refine ⟨singleton_budget_le_12 hS hc, by decide, ?_, ?_⟩
  · intro i j hij
    rw [inOrbit_iff_inOrbitB]
    have h := List.all_eq_true.mp (List.all_eq_true.mp check_13_distinct i (List.mem_finRange _)) j (List.mem_finRange _)
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    have hf := h.resolve_left hij
    rw [hf]; decide
  · intro h hb hsf hnots
    exact admissible_in_13_orbits (compPartition_admissible hS hb hsf hnots)

end BresinskyB.Proofs
