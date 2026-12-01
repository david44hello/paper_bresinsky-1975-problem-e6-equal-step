/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.CubeBox
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Disconnected factorization graphs for the explicit degrees in Theorem 1.1(3) -/

@[expose] public section

namespace Bresinsky

def witness (m k : ℕ) := (m+1) * base m + k * layer m + m*(m+1)

theorem witness_strictMono (m : ℕ) : StrictMono (witness m) := by
  intro i j hij
  have hd : 0 < layer m := by unfold layer; positivity
  unfold witness
  have := Nat.mul_lt_mul_of_pos_right hij hd
  omega

theorem base_identity (m : ℕ) : base m = m * layer m + m*(m+1) := by
  unfold base layer; ring

private theorem witness_length {m k L r p q : ℕ} (hk : 1 ≤ k) (hkm : k < m)
    (hr : r ≤ L) (hp : p ≤ L) (hq : q ≤ L)
    (hv : boxValue m L r p q = witness m k) : L = m+1 := by
  have hd : 0 < layer m := by unfold layer; positivity
  have hstep := Nat.mul_lt_mul_of_pos_right hkm hd
  have hhi : witness m k < (m+2) * base m := by
    unfold witness
    nlinarith only [hstep, base_identity m]
  have hlo : m * (base m + layer m + 2*m + 1) < witness m k := by
    have hD : layer m ≤ k * layer m := by simpa using Nat.mul_le_mul_right (layer m) hk
    unfold witness
    unfold base layer at *
    nlinarith only [hD]
  have upper : boxValue m L r p q ≤ L * (base m + layer m + 2*m+1) := by
    unfold boxValue
    nlinarith only [Nat.mul_le_mul_right (layer m) hr, Nat.mul_le_mul_right m hp,
      Nat.mul_le_mul_right (m+1) hq]
  have lower : L * base m ≤ boxValue m L r p q := by unfold boxValue; omega
  by_contra! h
  rcases lt_or_gt_of_ne h with h | h
  · have := Nat.mul_le_mul_right (base m + layer m + 2*m+1) (show L ≤ m by omega)
    omega
  · have := Nat.mul_le_mul_right (base m) (show m+2 ≤ L by omega)
    omega

/-- Euclidean division first determines the upper-layer count, then the
second bit count. The two possible horizontal supports do not intersect. -/
theorem witness_box_cases {m k L r p q : ℕ} (hk : 1 ≤ k) (hkm : k < m)
    (hr : r ≤ L) (hp : p ≤ L) (hq : q ≤ L)
    (hv : boxValue m L r p q = witness m k) :
    L = m+1 ∧ r = k ∧ ((p = m+1 ∧ q = 0) ∨ (p = 0 ∧ q = m)) := by
  have hL := witness_length hk hkm hr hp hq hv
  subst L
  have hsmall : p*m + q*(m+1) < layer m := by
    unfold layer
    nlinarith only [Nat.mul_le_mul_right m hp, Nat.mul_le_mul_right (m+1) hq]
  have ht : m*(m+1) < layer m := by unfold layer; nlinarith
  have hrem : r * layer m + (p*m + q*(m+1)) = k * layer m + m*(m+1) := by
    unfold boxValue witness at hv; omega
  have hu := congrArg (· % layer m) hrem
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt ht] at hu
  have hd : 0 < layer m := by unfold layer; positivity
  have hrk : r = k := Nat.eq_of_mul_eq_mul_right hd (by omega)
  refine ⟨rfl, hrk, ?_⟩
  have hw : (p+q)*m + q = (m+1)*m := by nlinarith only [hu]
  have hdiv : m ∣ q := by
    apply (Nat.dvd_add_iff_right (dvd_mul_left m (p+q))).mpr
    exact hw ▸ dvd_mul_left m (m+1)
  obtain ⟨t, rfl⟩ := hdiv
  have htwo : m * t < m*2 := by omega
  have ht2 : t < 2 := (Nat.mul_lt_mul_left (by omega : 0 < m)).mp htwo
  rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
  · left
    simp only [Nat.mul_zero, zero_mul, add_zero] at hu ⊢
    constructor
    · apply Nat.eq_of_mul_eq_mul_right (show 0 < m by omega)
      nlinarith only [hu]
    · trivial
  · right
    simp only [Nat.mul_one] at hu ⊢
    have : p*m = 0 := by omega
    have hm : m ≠ 0 := by omega
    exact ⟨(Nat.mul_eq_zero.mp this).resolve_right hm, trivial⟩

def factGraph (m h : ℕ) : SimpleGraph {c : Fin 8 → ℕ // degree m c = h} where
  Adj x y := x ≠ y ∧ ∃ i, 0 < x.val i ∧ 0 < y.val i
  symm := ⟨by rintro x y ⟨hne, i, hx, hy⟩; exact ⟨hne.symm, i, hy, hx⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def leftWitness (m k : ℕ) : Fin 8 → ℕ := ![0, m+1-k, 0, 0, 0, k, 0, 0]
private def rightWitness (m k : ℕ) : Fin 8 → ℕ := ![1, 0, m-k, 0, 0, 0, k, 0]

private theorem left_degree {m k : ℕ} (hk : k < m) :
    degree m (leftWitness m k) = witness m k := by
  rw [degree_box]
  simp [length8, upperCount, firstCount, secondCount, leftWitness, boxValue, witness,
    Nat.sub_add_cancel (show k ≤ m+1 by omega), Nat.mul_comm]

private theorem right_degree {m k : ℕ} (hk : k < m) :
    degree m (rightWitness m k) = witness m k := by
  rw [degree_box]
  simp [length8, upperCount, firstCount, secondCount, rightWitness, boxValue, witness,
    Nat.add_assoc, Nat.sub_add_cancel hk.le, Nat.add_comm 1]
  omega

/-- The first displayed factorization is isolated. Every other factorization
has zero coefficient on both vertices of its support. -/
private theorem eq_left_of_overlap {m k : ℕ} (hk : 1 ≤ k) (hkm : k < m)
    {c : Fin 8 → ℕ} (hc : degree m c = witness m k) (ho : 0 < c 1 ∨ 0 < c 5) :
    c = leftWitness m k := by
  obtain ⟨hL, hr, hcase⟩ := witness_box_cases hk hkm
    (show upperCount c ≤ length8 c by unfold upperCount length8; omega)
    (show firstCount c ≤ length8 c by unfold firstCount length8; omega)
    (show secondCount c ≤ length8 c by unfold secondCount length8; omega)
    ((degree_box m c).symm.trans hc)
  unfold length8 at hL
  unfold upperCount at hr
  unfold firstCount secondCount at hcase
  rcases hcase with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · funext i
    fin_cases i <;> dsimp [leftWitness] <;> omega
  · omega

theorem witness_disconnected {m k : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    witness m k ∈ H8 m ∧ ¬ (factGraph m (witness m k)).Preconnected := by
  refine ⟨mem_iff_degree.mpr ⟨_, left_degree hkm⟩, ?_⟩
  let x : {c : Fin 8 → ℕ // degree m c = witness m k} := ⟨_, left_degree hkm⟩
  let y : {c : Fin 8 → ℕ // degree m c = witness m k} := ⟨_, right_degree hkm⟩
  have hxy : x ≠ y := by
    intro heq
    have := congrArg (fun w : {c : Fin 8 → ℕ // degree m c = witness m k} ↦ w.val 0) heq
    exact Nat.zero_ne_one this
  have isolated : ∀ w, ¬ (factGraph m (witness m k)).Adj x w := by
    rintro w ⟨hne, i, hx, hw⟩
    have overlap : 0 < w.val 1 ∨ 0 < w.val 5 := by
      fin_cases i <;> first | exact Or.inl hw | exact Or.inr hw | contradiction
    exact hne (Subtype.ext (eq_left_of_overlap hk hkm w.property overlap).symm)
  intro hc
  suffices ∀ z, (factGraph m (witness m k)).Reachable x z → x = z from hxy (this y (hc x y))
  rintro z ⟨path⟩
  cases path with
  | nil => rfl
  | cons hadj _ => exact (isolated _ hadj).elim

end Bresinsky
