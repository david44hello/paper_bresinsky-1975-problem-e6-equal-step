/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.FinitePresentation
public import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.Tactic.Ring

/-! # Finite presentations under odd gluing -/

@[expose] public section

namespace Bresinsky.GluingPresentation

abbrev Factors (e : ℕ) := Fin e → ℕ
abbrev Pairs (A : Type*) := Finset (A × A)

abbrev generated {A : Type*} [Add A] (R : Pairs A) : AddCon A :=
  addConGen (fun x y ↦ (x, y) ∈ R)

/-- The same degree-kernel condition as `Bresinsky.IsPresentation`, also
usable on the product of the old factors and the new coordinate. -/
def Presents {A : Type*} [Add A] (f : A → ℕ) (R : Pairs A) : Prop :=
  ∀ x y, generated R x y ↔ f x = f y

theorem rule {A : Type*} [Add A] {R : Pairs A} {x y : A} (h : (x, y) ∈ R) :
    generated R x y := AddConGen.Rel.of _ _ h

theorem map_generated {A B : Type*} [AddMonoid A] [AddMonoid B]
    {R : Pairs A} (f : A →+ B) (C : AddCon B)
    (h : ∀ x y, (x, y) ∈ R → C (f x) (f y)) {x y : A} (hxy : generated R x y) :
    C (f x) (f y) := by
  have hle : generated R ≤ C.comap f (map_add f) := AddCon.addConGen_le.mpr h
  exact hle hxy

theorem sound {A : Type*} [AddMonoid A] {R : Pairs A} (f : A →+ ℕ)
    (h : ∀ x y, (x, y) ∈ R → f x = f y) {x y : A} (hxy : generated R x y) :
    f x = f y := by
  have hle : generated R ≤ AddCon.ker f := AddCon.addConGen_le.mpr h
  exact hle hxy

variable {e : ℕ}

def weight (g : Factors e) : Factors e →+ ℕ where
  toFun := weightedDegree g
  map_zero' := by simp [weightedDegree]
  map_add' x y := by simp [weightedDegree, add_mul, Finset.sum_add_distrib]

def eval (f : Factors e →+ ℕ) (d : ℕ) : (Factors e × ℕ) →+ ℕ where
  toFun p := 2 * f p.1 + p.2 * d
  map_zero' := by simp
  map_add' a b := by
    change 2 * f (a.1 + b.1) + (a.2 + b.2) * d = _
    simp only [map_add, Nat.add_mul, Nat.mul_add]
    omega

def includeOld : Factors e →+ (Factors e × ℕ) where
  toFun x := (x, 0)
  map_zero' := rfl
  map_add' _ _ := rfl

def squareRule (v : Factors e) : (Factors e × ℕ) × (Factors e × ℕ) :=
  ((0, 2), (v, 0))

def liftPair (p : Factors e × Factors e) : (Factors e × ℕ) × (Factors e × ℕ) :=
  ((p.1, 0), (p.2, 0))

noncomputable def lifted (R : Pairs (Factors e)) (v : Factors e) : Pairs (Factors e × ℕ) := by
  classical exact insert (squareRule v) (R.image liftPair)

theorem lifted_card (R : Pairs (Factors e)) (v : Factors e) :
    (lifted R v).card ≤ R.card + 1 := by
  classical
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)

def normalize (v : Factors e) (p : Factors e × ℕ) : Factors e :=
  p.1 + (p.2 / 2) • v

/-- Apply the square relation once for each pair in the last coordinate. -/
theorem reduce_square (C : AddCon (Factors e × ℕ)) {v : Factors e}
    (hs : C (0, 2) (v, 0)) (p : Factors e × ℕ) :
    C p (normalize v p, p.2 % 2) := by
  obtain ⟨x, k⟩ := p
  have h := C.add (C.refl (x, k % 2)) (C.nsmul (k / 2) hs)
  simp only [Prod.smul_mk, Prod.mk_add_mk] at h
  have hk : k % 2 + k / 2 * 2 = k := by omega
  have ht : (k / 2) • (2 : ℕ) = k / 2 * 2 := nsmul_eq_mul _ _
  simpa only [smul_zero, add_zero, ht, hk, normalize] using h

theorem parity_of_eval_eq {f : Factors e →+ ℕ} {d : ℕ} (ho : Odd d)
    {a b : Factors e × ℕ} (he : eval f d a = eval f d b) : a.2 % 2 = b.2 % 2 := by
  obtain ⟨j, hj⟩ := ho
  have expand (k : ℕ) : k * d = 2 * (k * j) + k := by rw [hj]; ring
  change 2 * f a.1 + a.2 * d = 2 * f b.1 + b.2 * d at he
  simp only [expand] at he
  omega

theorem eval_normalize (f : Factors e →+ ℕ) {v : Factors e} {d : ℕ}
    (hv : f v = d) (p : Factors e × ℕ) :
    eval f d p = 2 * f (normalize v p) + (p.2 % 2) * d := by
  have hk : p.2 = 2 * (p.2 / 2) + p.2 % 2 := by omega
  calc
    eval f d p = 2 * f p.1 + (2 * (p.2 / 2) + p.2 % 2) * d :=
      congrArg (fun k ↦ 2 * f p.1 + k * d) hk
    _ = _ := by
      rw [normalize, map_add, map_nsmul, hv, Nat.nsmul_eq_mul]
      ring

theorem normalize_degree_eq {f : Factors e →+ ℕ} {v : Factors e} {d : ℕ}
    (hv : f v = d) (ho : Odd d) {a b : Factors e × ℕ} (he : eval f d a = eval f d b) :
    f (normalize v a) = f (normalize v b) := by
  have hpar := parity_of_eval_eq ho he
  rw [eval_normalize f hv a, eval_normalize f hv b, hpar] at he
  omega

theorem lifted_presents {f : Factors e →+ ℕ} {R : Pairs (Factors e)}
    (hR : IsPresentation f R) {v : Factors e} {d : ℕ} (hv : f v = d) (ho : Odd d) :
    Presents (eval f d) (lifted R v) := by
  classical
  let C := generated (lifted R v)
  have hsq : C (0, 2) (v, 0) :=
    rule (R := lifted R v) (Finset.mem_insert_self (squareRule v) (R.image liftPair))
  have hold (x y : Factors e) (h : (x, y) ∈ R) : C (includeOld x) (includeOld y) :=
    rule (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x, y), h, rfl⟩))
  intro a b
  constructor
  · intro hab
    refine sound (eval f d) ?_ hab
    intro x y h
    change (x, y) ∈ insert (squareRule v) (R.image liftPair) at h
    rcases Finset.mem_insert.mp h with hs | hl
    · have hx := congrArg Prod.fst hs
      have hy := congrArg Prod.snd hs
      change x = (0, 2) at hx
      change y = (v, 0) at hy
      simp [hx, hy, eval, hv]
    · obtain ⟨⟨u, w⟩, huw, he⟩ := Finset.mem_image.mp hl
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      change (u, 0) = x at hx
      change (w, 0) = y at hy
      simp [← hx, ← hy, eval, hR.degree_eq huw]
  · intro he
    have hr := parity_of_eval_eq ho he
    have hn := (hR _ _).mpr (normalize_degree_eq hv ho he)
    have h0 := map_generated includeOld C hold hn
    have hshift : C ((normalize v a, 0) + (0, a.2 % 2))
        ((normalize v b, 0) + (0, a.2 % 2)) := C.add h0 (C.refl (0, a.2 % 2))
    have hm : C (normalize v a, a.2 % 2) (normalize v b, b.2 % 2) := by
      simpa only [Prod.mk_add_mk, add_zero, zero_add, hr] using hshift
    exact C.trans (reduce_square C hsq a) (C.trans hm (C.symm (reduce_square C hsq b)))

/-- The new coordinate occupies index zero and the old coordinates occupy the successors. -/
def headFactors (e : ℕ) : Factors (e + 1) ≃+ (Factors e × ℕ) where
  toFun x := (fun i ↦ x i.succ, x 0)
  invFun p := Fin.cons p.2 p.1
  left_inv x := Fin.cons_self_tail x
  right_inv p := by ext <;> simp [Fin.cons_succ, Fin.cons_zero]
  map_add' _ _ := rfl

theorem weight_cons (g : Factors e) (d : ℕ) (x : Factors (e + 1)) :
    weightedDegree (Fin.cons d (fun i ↦ 2 * g i)) x =
      eval (weight g) d (headFactors e x) := by
  change (∑ i, x i * Fin.cons (α := fun _ : Fin (e + 1) ↦ ℕ) d (fun j ↦ 2 * g j) i) =
    2 * (∑ i : Fin e, x i.succ * g i) + x 0 * d
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [add_comm (x 0 * d)]
  apply congrArg (fun n : ℕ ↦ n + x 0 * d)
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Testing a setoid after every common translation gives an additive congruence,
even when the observation function is not additive. -/
private def translated {A B : Type*} [AddCommMonoid A] (s : Setoid B) (observe : A → B) :
    AddCon A where
  r x y := ∀ w, s.r (observe (w + x)) (observe (w + y))
  iseqv := {
    refl := fun _ _ ↦ s.refl' _
    symm := fun h w ↦ s.symm' (h w)
    trans := fun h k w ↦ s.trans' (h w) (k w) }
  add' := by
    intro a b c d hab hcd w
    have h₁ : s.r (observe (w + (a + c))) (observe (w + (b + c))) := by
      simpa only [add_assoc, add_comm, add_left_comm] using hab (w + c)
    have h₂ : s.r (observe (w + (b + c))) (observe (w + (b + d))) := by
      simpa only [add_assoc] using hcd (w + b)
    exact s.trans' h₁ h₂

theorem of_translated_rules {A B : Type*} [AddCommMonoid A] {R : Pairs A}
    (s : Setoid B) (observe : A → B)
    (h : ∀ x y, (x, y) ∈ R → ∀ w, s.r (observe (w + x)) (observe (w + y)))
    {a b : A} (hab : generated R a b) : s.r (observe a) (observe b) := by
  have hle : generated R ≤ translated s observe := AddCon.addConGen_le.mpr h
  have h0 : s.r (observe (0 + a)) (observe (0 + b)) := (hle hab) 0
  simpa only [zero_add] using h0

/-- A congruence proof leaving `a` must use some translated rule that moves `a`.
Otherwise the singleton predicate at `a` is invariant under all rewrites. -/
theorem first_move {A : Type*} [AddCommMonoid A] {R : Pairs A} {a b : A}
    (hab : generated R a b) (hne : a ≠ b) :
    ∃ w p q, ((p, q) ∈ R ∨ (q, p) ∈ R) ∧ a = w + p ∧ a ≠ w + q := by
  classical
  by_contra hmiss
  have fixed (w p q : A) (hr : (p, q) ∈ R ∨ (q, p) ∈ R) (hp : a = w + p) :
      a = w + q := by
    by_contra hq
    exact hmiss ⟨w, p, q, hr, hp, hq⟩
  have h : (a = a) = (a = b) := by
    refine of_translated_rules (R := R) (Setoid.ker (fun z : A ↦ a = z)) id ?_ hab
    intro p q hr w
    exact propext ⟨fixed w p q (Or.inl hr), fixed w q p (Or.inr hr)⟩
  exact hne (h.mp rfl)

/-- The first nontrivial move of the pure square has zero translation and ends
at an old factorization of `d`. The rule may occur in either orientation. -/
theorem exists_square_rule {f : Factors e →+ ℕ} {d : ℕ} {R : Pairs (Factors e × ℕ)}
    (hR : Presents (eval f d) R) (ho : Odd d) (hz : ∀ x, f x = 0 → x = 0)
    {v : Factors e} (hv : f v = d) :
    ∃ u, f u = d ∧ (squareRule u ∈ R ∨ (squareRule u).swap ∈ R) := by
  have hdeg : eval f d (0, 2) = eval f d (v, 0) := by simp [eval, hv]
  have hne : ((0, 2) : Factors e × ℕ) ≠ (v, 0) := by
    intro h
    have hn : (2 : ℕ) = 0 := congrArg Prod.snd h
    omega
  obtain ⟨w, ⟨p, k⟩, ⟨q, l⟩, hr, hstart, hend⟩ :=
    first_move ((hR _ _).mpr hdeg) hne
  have he : eval f d (p, k) = eval f d (q, l) := by
    rcases hr with h | h
    · exact (hR _ _).mp (rule h)
    · exact ((hR _ _).mp (rule h)).symm
  have hsum : f 0 = f (w.1 + p) := congrArg (fun t : Factors e × ℕ ↦ f t.1) hstart
  rw [map_zero, map_add] at hsum
  have hp : p = 0 := hz p (by omega)
  have hk : 2 = w.2 + k := congrArg Prod.snd hstart
  have hpar : k % 2 = l % 2 := parity_of_eval_eq ho he
  have he' : k * d = 2 * f q + l * d := by simpa [eval, hp] using he
  have hdpos : 0 < d := by obtain ⟨j, hj⟩ := ho; omega
  have hle : l ≤ k := by
    by_contra hn
    have ht := Nat.mul_lt_mul_of_pos_right (show k < l by omega) hdpos
    omega
  have hdiff : l ≠ k := by
    intro hl
    rw [hl] at he'
    have hq := hz q (by omega)
    exact hend (by simpa only [hp, hq, hl] using hstart)
  have hk2 : k = 2 := by omega
  have hl0 : l = 0 := by omega
  rw [hk2, hl0, Nat.zero_mul, Nat.add_zero] at he'
  refine ⟨q, by omega, ?_⟩
  simpa only [squareRule, Prod.swap, hp, hk2, hl0] using hr

/-- Normalizing a sum contributes one extra copy of `v` precisely when the
two remainders add to two. -/
theorem normalize_add (v : Factors e) (w p : Factors e × ℕ) :
    normalize v (w + p) = normalize v w + normalize v p +
      ((w.2 % 2 + p.2 % 2) / 2) • v := by
  have hh : (w.2 + p.2) / 2 =
      (w.2 / 2 + p.2 / 2) + (w.2 % 2 + p.2 % 2) / 2 := by omega
  simp only [normalize, Prod.fst_add, Prod.snd_add, hh, add_nsmul]
  ac_rfl

noncomputable def projected (v : Factors e) (R : Pairs (Factors e × ℕ))
    (t : (Factors e × ℕ) × (Factors e × ℕ)) : Pairs (Factors e) := by
  classical exact (R.erase t).image (fun p ↦ (normalize v p.1, normalize v p.2))

/-- Project every rule except one whose two normalizations agree. -/
theorem projected_presents {f : Factors e →+ ℕ} {d : ℕ} {v : Factors e}
    {R : Pairs (Factors e × ℕ)} (hR : Presents (eval f d) R) (hv : f v = d) (ho : Odd d)
    {t : (Factors e × ℕ) × (Factors e × ℕ)} (ht : normalize v t.1 = normalize v t.2) :
    IsPresentation f (projected v R t) := by
  classical
  let C := generated (projected v R t)
  have baseRule (a b : Factors e × ℕ) (hab : (a, b) ∈ R) :
      C (normalize v a) (normalize v b) := by
    by_cases he : (a, b) = t
    · have h := ht
      rw [← he] at h
      rw [show normalize v a = normalize v b from h]
      exact C.refl _
    · exact rule (Finset.mem_image.mpr ⟨(a, b), Finset.mem_erase.mpr ⟨he, hab⟩, rfl⟩)
  have project {a b : Factors e × ℕ} (hab : generated R a b) : C (normalize v a) (normalize v b) := by
    refine of_translated_rules C.toSetoid (normalize v) ?_ hab
    intro x y hxy w
    change C (normalize v (w + x)) (normalize v (w + y))
    have hpar := parity_of_eval_eq ho ((hR _ _).mp (rule hxy))
    rw [normalize_add v w x, normalize_add v w y, hpar]
    exact C.add (C.add (C.refl _) (baseRule x y hxy)) (C.refl _)
  intro x y
  constructor
  · intro hxy
    refine sound f ?_ hxy
    intro a b hab
    change (a, b) ∈ (R.erase t).image (fun p ↦ (normalize v p.1, normalize v p.2)) at hab
    obtain ⟨⟨u, w⟩, hp, he⟩ := Finset.mem_image.mp hab
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact normalize_degree_eq hv ho ((hR _ _).mp (rule (Finset.mem_erase.mp hp).2))
  · intro he
    have hxy : generated R (x, 0) (y, 0) := (hR _ _).mpr (by simp [eval, he])
    simpa [normalize] using project hxy

theorem extract_smaller {f : Factors e →+ ℕ} {d : ℕ} {v : Factors e}
    {R : Pairs (Factors e × ℕ)} (hR : Presents (eval f d) R)
    (hv : f v = d) (ho : Odd d) (hz : ∀ x, f x = 0 → x = 0) :
    ∃ P, IsPresentation f P ∧ P.card + 1 ≤ R.card := by
  classical
  obtain ⟨u, hu, huR⟩ := exists_square_rule hR ho hz hv
  have chooseRule : ∃ t ∈ R, normalize u t.1 = normalize u t.2 := by
    rcases huR with h | h
    · exact ⟨squareRule u, h, by simp [squareRule, normalize]⟩
    · exact ⟨(squareRule u).swap, h, by simp [squareRule, normalize]⟩
  obtain ⟨t, ht, he⟩ := chooseRule
  refine ⟨projected u R t, projected_presents hR hu ho he, ?_⟩
  have hc : (projected u R t).card ≤ (R.erase t).card := Finset.card_image_le
  calc
    (projected u R t).card + 1 ≤ (R.erase t).card + 1 := Nat.add_le_add_right hc 1
    _ = R.card := Finset.card_erase_add_one ht

/-- Relabel both endpoints of each rule by an additive equivalence. -/
theorem transfer {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (E : A ≃+ B) {f : A → ℕ} {g : B → ℕ} (hdeg : ∀ x, f x = g (E x))
    {R : Pairs A} (hR : Presents f R) : ∃ Q, Presents g Q ∧ Q.card ≤ R.card := by
  classical
  let Q := R.image (fun p ↦ (E p.1, E p.2))
  have forward (a b : A) (hr : (a, b) ∈ R) : generated Q (E a) (E b) :=
    rule (Finset.mem_image.mpr ⟨(a, b), hr, rfl⟩)
  have backward (a b : B) (hr : (a, b) ∈ Q) : generated R (E.symm a) (E.symm b) := by
    obtain ⟨⟨u, w⟩, huw, he⟩ := Finset.mem_image.mp hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    simpa only [E.symm_apply_apply] using (rule huw)
  have hd (x : B) : f (E.symm x) = g x := by
    simpa only [E.apply_symm_apply] using hdeg (E.symm x)
  refine ⟨Q, ?_, Finset.card_image_le⟩
  intro x y
  constructor
  · intro hxy
    have hr := map_generated E.symm.toAddMonoidHom (generated R) backward hxy
    rw [← hd x, ← hd y]
    exact (hR (E.symm x) (E.symm y)).mp hr
  · intro hxy
    have hr := (hR (E.symm x) (E.symm y)).mpr (by simpa only [hd] using hxy)
    have h := map_generated E.toAddMonoidHom (generated Q) forward hr
    change generated Q (E (E.symm x)) (E (E.symm y)) at h
    simpa only [E.apply_symm_apply] using h

theorem weight_zero_only {g : Factors e} (hg : ∀ i, 0 < g i) (x : Factors e)
    (hx : weight g x = 0) : x = 0 := by
  funext i
  change x i = 0
  have hle : x i * g i ≤ weight g x :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (x j * g j)) (Finset.mem_univ i)
  have hp : x i * g i = 0 := by omega
  rcases Nat.mul_eq_zero.mp hp with h | h
  · exact h
  · have := hg i
    omega

/-- Exact increment for the project's minimum presentation cardinality.
This is the generator order in the successor equation for `gluedGen`. -/
theorem presentationNumber_cons {g : Factors e} (hg : ∀ i, 0 < g i)
    {d : ℕ} (ho : Odd d) {v : Factors e} (hv : weightedDegree g v = d) :
    presentationNumber (Fin.cons d (fun i ↦ 2 * g i)) = presentationNumber g + 1 := by
  let G : Factors (e + 1) := Fin.cons d (fun i ↦ 2 * g i)
  let E := headFactors e
  have hf : weight g v = d := hv
  have hd (x : Factors (e + 1)) : weightedDegree G x = eval (weight g) d (E x) :=
    weight_cons g d x
  have hi (p : Factors e × ℕ) : eval (weight g) d p = weightedDegree G (E.symm p) := by
    simpa only [E.apply_symm_apply] using (hd (E.symm p)).symm
  change presentationNumber G = presentationNumber g + 1
  apply Nat.le_antisymm
  · obtain ⟨R, hR, hc⟩ := presentationNumber_attained g
    have hL := lifted_presents (f := weight g) hR hf ho
    obtain ⟨Q, hQ, hcard⟩ := transfer E.symm hi hL
    calc
      presentationNumber G ≤ Q.card := presentationNumber_le (g := G) hQ
      _ ≤ (lifted R v).card := hcard
      _ ≤ R.card + 1 := lifted_card R v
      _ = presentationNumber g + 1 := by rw [hc]
  · obtain ⟨R, hR, hc⟩ := presentationNumber_attained G
    obtain ⟨Q, hQ, hcard⟩ := transfer E hd hR
    obtain ⟨P, hP, hsmall⟩ := extract_smaller hQ hf ho (weight_zero_only hg)
    have hmin := presentationNumber_le (g := g) hP
    omega

end Bresinsky.GluingPresentation
