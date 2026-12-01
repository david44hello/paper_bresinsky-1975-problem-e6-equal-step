/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.Cube
public import Bresinsky.Type

/-! # Odd gluing of additive submonoids of the naturals

Two copies of the new generator can be absorbed into the doubled old monoid.
This gives two parity classes, including for membership questions in ℤ.
-/

@[expose] public section

namespace Bresinsky

/-- The submonoid `2S + ℕd`, given by its explicit representations. -/
def oddGluing (S : AddSubmonoid ℕ) (d : ℕ) : AddSubmonoid ℕ where
  carrier := {n | ∃ x ∈ S, ∃ k : ℕ, n = 2 * x + k * d}
  zero_mem' := ⟨0, S.zero_mem, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, k, rfl⟩ ⟨y, hy, l, rfl⟩
    exact ⟨x + y, S.add_mem hx hy, k + l, by rw [Nat.add_mul k l d]; omega⟩

variable {S : AddSubmonoid ℕ} {d : ℕ}

theorem oddGluing_double_mem (d : ℕ) {x : ℕ} (hx : x ∈ S) :
    2 * x ∈ oddGluing S d :=
  ⟨x, hx, 0, by simp⟩

theorem oddGluing_shift_double_mem (d : ℕ) {x : ℕ} (hx : x ∈ S) :
    d + 2 * x ∈ oddGluing S d :=
  ⟨x, hx, 1, by simp [add_comm]⟩

theorem oddGluing_self_mem (S : AddSubmonoid ℕ) (d : ℕ) : d ∈ oddGluing S d :=
  ⟨0, S.zero_mem, 1, by simp⟩

/-- Reduce the coefficient of `d` to zero or one by absorbing pairs. -/
theorem oddGluing_mem_iff (hd : d ∈ S) {n : ℕ} :
    n ∈ oddGluing S d ↔
      (∃ x ∈ S, n = 2 * x) ∨ (∃ x ∈ S, n = d + 2 * x) := by
  constructor
  · rintro ⟨x, hx, k, rfl⟩
    induction k with
    | zero => exact Or.inl ⟨x, hx, by simp⟩
    | succ k ih =>
      have step : 2 * x + k.succ * d = (2 * x + k * d) + d := by
        rw [Nat.succ_mul k d, Nat.add_assoc]
      rcases ih with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
      · refine Or.inr ⟨a, ha, ?_⟩
        rw [step, he, Nat.add_comm (2 * a) d]
      · refine Or.inl ⟨a + d, S.add_mem ha hd, ?_⟩
        rw [step, he]
        omega
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact oddGluing_double_mem d hx
    · exact oddGluing_shift_double_mem d hx

/-- The set of integers satisfying the shared signed membership predicate. -/
abbrev integerImage (S : AddSubmonoid ℕ) : Set ℤ :=
  IntMem S

@[simp] theorem mem_integerImage_natCast {n : ℕ} :
    (n : ℤ) ∈ integerImage S ↔ n ∈ S := by
  constructor
  · rintro ⟨a, ha, he⟩
    have e : a = n := Int.ofNat.inj he
    exact e ▸ ha
  · intro hn
    exact ⟨n, hn, rfl⟩

theorem oddGluing_int_double_mem_iff (hd : d ∈ S) (ho : Odd d) (x : ℤ) :
    2 * x ∈ integerImage (oddGluing S d) ↔ x ∈ integerImage S := by
  constructor
  · rintro ⟨n, hn, he⟩
    change (n : ℤ) = 2 * x at he
    obtain ⟨k, hk⟩ := ho
    rcases (oddGluing_mem_iff hd).mp hn with ⟨a, ha, h⟩ | ⟨a, ha, h⟩
    · exact ⟨a, ha, by change (a : ℤ) = x; omega⟩
    · omega
  · rintro ⟨a, ha, rfl⟩
    exact ⟨2 * a, oddGluing_double_mem d ha, by change ((2 * a : ℕ) : ℤ) = 2 * (a : ℤ); omega⟩

theorem oddGluing_int_shift_double_mem_iff (hd : d ∈ S) (ho : Odd d) (x : ℤ) :
    (d : ℤ) + 2 * x ∈ integerImage (oddGluing S d) ↔ x ∈ integerImage S := by
  constructor
  · rintro ⟨n, hn, he⟩
    change (n : ℤ) = (d : ℤ) + 2 * x at he
    obtain ⟨k, hk⟩ := ho
    rcases (oddGluing_mem_iff hd).mp hn with ⟨a, ha, h⟩ | ⟨a, ha, h⟩
    · omega
    · exact ⟨a, ha, by change (a : ℤ) = x; omega⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨d + 2 * a, oddGluing_shift_double_mem d ha,
      by change ((d + 2 * a : ℕ) : ℤ) = (d : ℤ) + 2 * (a : ℤ); omega⟩

theorem oddGluing_double_mem_iff (hd : d ∈ S) (ho : Odd d) (x : ℕ) :
    2 * x ∈ oddGluing S d ↔ x ∈ S := by
  have e : 2 * (x : ℤ) = ((2 * x : ℕ) : ℤ) := by omega
  simpa only [e, mem_integerImage_natCast] using oddGluing_int_double_mem_iff hd ho (x : ℤ)

theorem oddGluing_shift_double_mem_iff (hd : d ∈ S) (ho : Odd d) (x : ℕ) :
    d + 2 * x ∈ oddGluing S d ↔ x ∈ S := by
  have e : (d : ℤ) + 2 * (x : ℤ) = ((d + 2 * x : ℕ) : ℤ) := by omega
  simpa only [e, mem_integerImage_natCast] using oddGluing_int_shift_double_mem_iff hd ho (x : ℤ)

private theorem int_parity_forms (ho : Odd d) (z : ℤ) :
    (∃ x : ℤ, z = 2 * x) ∨ (∃ x : ℤ, z = (d : ℤ) + 2 * x) := by
  obtain ⟨k, hk⟩ := ho
  by_cases he : z % 2 = 0
  · exact Or.inl ⟨z / 2, by omega⟩
  · exact Or.inr ⟨z / 2 - (k : ℤ), by omega⟩

/-- Reflection about `F` pairs every integer member with an integer gap. -/
abbrev SignedSymmetricAt (S : AddSubmonoid ℕ) (F : ℤ) : Prop := SymmetricAt S F

theorem oddGluing_signedSymmetricAt (hd : d ∈ S) (ho : Odd d) {F : ℤ}
    (hF : SignedSymmetricAt S F) : SignedSymmetricAt (oddGluing S d) (2 * F + d) := by
  intro z
  change z ∈ integerImage (oddGluing S d) ↔ 2 * F + (d : ℤ) - z ∉ integerImage (oddGluing S d)
  rcases int_parity_forms ho z with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [show 2 * F + (d : ℤ) - 2 * x = (d : ℤ) + 2 * (F - x) by omega,
      oddGluing_int_double_mem_iff hd ho, oddGluing_int_shift_double_mem_iff hd ho]
    exact hF x
  · rw [show 2 * F + (d : ℤ) - ((d : ℤ) + 2 * x) = 2 * (F - x) by omega,
      oddGluing_int_shift_double_mem_iff hd ho, oddGluing_int_double_mem_iff hd ho]
    exact hF x

theorem SignedSymmetricAt.isGreatest_gap {F : ℤ} (hF : SignedSymmetricAt S F) :
    IsGreatest {z : ℤ | z ∉ integerImage S} F := by
  exact SymmetricAt.greatest_gap hF

/-- The greatest signed gap also transports for semigroups without symmetry. -/
theorem oddGluing_isGreatest_gap (hd : d ∈ S) (ho : Odd d) {F : ℤ}
    (hF : IsGreatest {z : ℤ | z ∉ integerImage S} F) :
    IsGreatest {z : ℤ | z ∉ integerImage (oddGluing S d)} (2 * F + d) := by
  rw [add_comm (2 * F) (d : ℤ)]
  refine ⟨fun h ↦ hF.1 ((oddGluing_int_shift_double_mem_iff hd ho F).mp h), ?_⟩
  intro z hz
  rcases int_parity_forms ho z with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · have hx : x ∉ integerImage S := fun h ↦ hz ((oddGluing_int_double_mem_iff hd ho x).mpr h)
    have hle : x ≤ F := hF.2 hx
    omega
  · have hx : x ∉ integerImage S := fun h ↦ hz ((oddGluing_int_shift_double_mem_iff hd ho x).mpr h)
    have hle : x ≤ F := hF.2 hx
    omega

theorem frobeniusNumber_iff_isGreatest_int_gap (S : AddSubmonoid ℕ) (F : ℕ) :
    FrobeniusNumber F (S : Set ℕ) ↔ IsGreatest {z : ℤ | z ∉ integerImage S} (F : ℤ) := by
  rw [frobeniusNumber_iff, AddSubmonoid.closure_eq]
  constructor
  · rintro ⟨hgap, hlarge⟩
    refine ⟨fun h ↦ hgap (mem_integerImage_natCast.mp h), ?_⟩
    intro z hz
    by_contra hlt
    exact hz ⟨z.toNat, hlarge _ (by omega), by change (z.toNat : ℤ) = z; omega⟩
  · intro h
    refine ⟨fun hm ↦ h.1 (mem_integerImage_natCast.mpr hm), ?_⟩
    intro n hlt
    by_contra hgap
    have hn : (n : ℤ) ∉ integerImage S := fun hm ↦ hgap (mem_integerImage_natCast.mp hm)
    have hle : (n : ℤ) ≤ (F : ℤ) := h.2 hn
    omega

theorem oddGluing_frobeniusNumber (hd : d ∈ S) (ho : Odd d) {F : ℕ}
    (hF : FrobeniusNumber F (S : Set ℕ)) :
    FrobeniusNumber (2 * F + d) (oddGluing S d : Set ℕ) := by
  apply (frobeniusNumber_iff_isGreatest_int_gap _ _).mpr
  have h := oddGluing_isGreatest_gap hd ho ((frobeniusNumber_iff_isGreatest_int_gap S F).mp hF)
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h

/-- The new odd generator is an atom. -/
theorem oddGluing_self_atom (hd : d ∈ S) (ho : Odd d) : d ∈ atoms (oddGluing S d) := by
  obtain ⟨k, hk⟩ := ho
  refine ⟨oddGluing_self_mem S d, by omega, ?_⟩
  intro y hy z hz he
  rcases (oddGluing_mem_iff hd).mp hy with ⟨u, hu, h₁⟩ | ⟨u, hu, h₁⟩ <;>
    rcases (oddGluing_mem_iff hd).mp hz with ⟨v, hv, h₂⟩ | ⟨v, hv, h₂⟩ <;> omega

/-- Two odd summands of a doubled element produce a copy of `d` after halving.
A positive splitting of that copy gives a positive splitting in the old monoid. -/
theorem oddGluing_double_atom_iff (ho : Odd d)
    (hsplit : ∃ p ∈ S, ∃ q ∈ S, 0 < p ∧ 0 < q ∧ d = p + q) (x : ℕ) :
    2 * x ∈ atoms (oddGluing S d) ↔ x ∈ atoms S := by
  obtain ⟨p, hp, q, hq, hp0, hq0, hpq⟩ := hsplit
  have hd : d ∈ S := by rw [hpq]; exact S.add_mem hp hq
  constructor
  · rintro ⟨hm, hn, hi⟩
    refine ⟨(oddGluing_double_mem_iff hd ho x).mp hm, by omega, ?_⟩
    intro y hy z hz he
    have h := hi (2 * y) (oddGluing_double_mem d hy) (2 * z) (oddGluing_double_mem d hz) (by omega)
    omega
  · rintro ⟨hm, hn, hi⟩
    refine ⟨oddGluing_double_mem d hm, by omega, ?_⟩
    intro y hy z hz he
    obtain ⟨k, hk⟩ := ho
    rcases (oddGluing_mem_iff hd).mp hy with ⟨u, hu, h₁⟩ | ⟨u, hu, h₁⟩ <;>
      rcases (oddGluing_mem_iff hd).mp hz with ⟨v, hv, h₂⟩ | ⟨v, hv, h₂⟩
    · have h := hi u hu v hv (by omega)
      omega
    · omega
    · omega
    · have h := hi (u + p) (S.add_mem hu hp) (v + q) (S.add_mem hv hq) (by omega)
      omega

theorem oddGluing_atoms (ho : Odd d)
    (hsplit : ∃ p ∈ S, ∃ q ∈ S, 0 < p ∧ 0 < q ∧ d = p + q) :
    atoms (oddGluing S d) = insert d ((fun x : ℕ ↦ 2 * x) '' atoms S) := by
  have hd : d ∈ S := by
    obtain ⟨p, hp, q, hq, _, _, rfl⟩ := hsplit
    exact S.add_mem hp hq
  ext n
  rw [Set.mem_insert_iff]
  constructor
  · intro hn
    rcases (oddGluing_mem_iff hd).mp hn.1 with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, (oddGluing_double_atom_iff ho hsplit x).mp hn, rfl⟩
    · have he := hn.2.2 d (oddGluing_self_mem S d) (2 * x) (oddGluing_double_mem d hx) rfl
      obtain ⟨k, hk⟩ := ho
      exact Or.inl (by omega)
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact oddGluing_self_atom hd ho
    · exact (oddGluing_double_atom_iff ho hsplit x).mpr hx

theorem oddGluing_atoms_ncard (ho : Odd d)
    (hsplit : ∃ p ∈ S, ∃ q ∈ S, 0 < p ∧ 0 < q ∧ d = p + q) (hfin : (atoms S).Finite) :
    (atoms (oddGluing S d)).ncard = (atoms S).ncard + 1 := by
  have hnew : d ∉ (fun x : ℕ ↦ 2 * x) '' atoms S := by
    rintro ⟨a, _, he⟩
    change 2 * a = d at he
    obtain ⟨k, hk⟩ := ho
    omega
  have hinj : Function.Injective (fun x : ℕ ↦ 2 * x) := by
    intro a b he
    change 2 * a = 2 * b at he
    omega
  rw [oddGluing_atoms ho hsplit, Set.ncard_insert_of_notMem hnew (hfin.image _),
    Set.ncard_image_of_injective _ hinj]

end Bresinsky
