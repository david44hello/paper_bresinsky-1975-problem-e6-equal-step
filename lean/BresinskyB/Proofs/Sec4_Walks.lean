/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import BresinskyB.Proofs.Sec2_BoxDual
import all Bresinsky.GeneratorGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Section 4 (Part 1): Walk-Count Collapse (`lem:walklock`, `lem:opp3`, `lem:gaplock`, `lem:gaplock_dn`)

Proves Lemma 4.1 (`lemma_4_1_walklock`), Lemma 4.2 (`lemma_4_2_opp3`),
Lemma 4.3 (`lemma_4_3_gaplock`), and Lemma 4.4 (`lemma_4_4_gaplock_dn`).
-/

@[expose] public section

namespace BresinskyB.Proofs.Sec4

open Bresinsky BresinskyB BresinskyB.Proofs

/-! ### Shared local helpers for `B0145` -/

private theorem linComb_mem {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (x0 x1 x2 x3 x4 x5 : ℕ) :
    x0 * g 0 + x1 * g 1 + x2 * g 2 + x3 * g 3 + x4 * g 4 + x5 * g 5 ∈ H :=
  H.add_mem (H.add_mem (H.add_mem (H.add_mem (H.add_mem
    (H.nsmul_mem (hS.gen_mem 0) x0) (H.nsmul_mem (hS.gen_mem 1) x1))
    (H.nsmul_mem (hS.gen_mem 2) x2)) (H.nsmul_mem (hS.gen_mem 3) x3))
    (H.nsmul_mem (hS.gen_mem 4) x4)) (H.nsmul_mem (hS.gen_mem 5) x5)

private theorem pair_lin_mem {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (u v : Fin 6) (a b : ℕ) :
    a * g u + b * g v ∈ H :=
  H.add_mem (H.nsmul_mem (hS.gen_mem u) a) (H.nsmul_mem (hS.gen_mem v) b)

theorem cLo_cHi_dvd_of_mul_eq {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (i : Fin 3) {p q : ℤ}
    (hEq : p * (g ⟨2 * i.val, by omega⟩ : ℤ) = q * (g ⟨2 * i.val + 1, by omega⟩ : ℤ)) :
    ∃ t : ℤ, p = t * (cLo6 g i : ℤ) ∧ q = t * (cHi6 g i : ℤ) := by
  have hgcd_pos : 0 < pairGcd6 g i := pairGcd_pos (k := 3) hS i
  have h0 : g ⟨2 * i.val, by omega⟩ = pairGcd6 g i * cHi6 g i :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have h1 : g ⟨2 * i.val + 1, by omega⟩ = pairGcd6 g i * cLo6 g i :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hred : p * (cHi6 g i : ℤ) = q * (cLo6 g i : ℤ) := by
    have hEq' : (pairGcd6 g i : ℤ) * (p * (cHi6 g i : ℤ)) =
        (pairGcd6 g i : ℤ) * (q * (cLo6 g i : ℤ)) := by
      have h0z : (g ⟨2 * i.val, by omega⟩ : ℤ) = (pairGcd6 g i : ℤ) * (cHi6 g i : ℤ) := by exact_mod_cast h0
      have h1z : (g ⟨2 * i.val + 1, by omega⟩ : ℤ) = (pairGcd6 g i : ℤ) * (cLo6 g i : ℤ) := by exact_mod_cast h1
      rw [h0z, h1z] at hEq; linarith only [hEq]
    exact mul_left_cancel₀ (by positivity) hEq'
  have hcop : IsCoprime (cLo6 g i : ℤ) (cHi6 g i : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr (cHi_coprime_cLo (k := 3) hS i)).symm
  have hdvd : (cLo6 g i : ℤ) ∣ p := by
    apply hcop.dvd_of_dvd_mul_right
    exact ⟨q, by linarith only [hred]⟩
  obtain ⟨t, ht⟩ := hdvd
  refine ⟨t, by linarith only [ht], ?_⟩
  have hclo_pos : (0 : ℤ) < (cLo6 g i : ℤ) := by
    have : 0 < cHi6 g i := cHi_pos (k := 3) hS i; have : cHi6 g i < cLo6 g i := cHi_lt_cLo (k := 3) hS i; omega
  exact mul_left_cancel₀ (ne_of_gt hclo_pos) (by rw [ht] at hred; linarith only [hred])

theorem nowrap_pair_int {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (p : Fin 3) {h : ℕ}
    (hno_cross : ∀ u ∈ matchedPairK (k := 3) p, ∀ v : Fin 6, v ∉ matchedPairK (k := 3) p →
      ¬ IntMem H ((h : ℤ) - g u - g v))
    (hout : ∃ v : Fin 6, v ∉ matchedPairK (k := 3) p ∧ IntMem H ((h : ℤ) - g v))
    (a b : ℕ) (hab : a * g ⟨2 * p.val, by omega⟩ + b * g ⟨2 * p.val + 1, by omega⟩ = h) :
    a < cLo6 g p ∧ b < cHi6 g p :=
  nowrap_pair (k := 3) hS p (fun u hu v hv ⟨hne, hf⟩ =>
    hno_cross u hu v hv (by rwa [signedDivisorFace_pair_iff _ g h hne, hS.generates] at hf))
    hout a b hab

private theorem B0145_spec {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hh : h ∈ B0145 g) :
    h ∈ H ∧
    IntMem H ((h : ℤ) - g 0) ∧ IntMem H ((h : ℤ) - g 1) ∧
    IntMem H ((h : ℤ) - g 4) ∧ IntMem H ((h : ℤ) - g 5) ∧
    ¬ IntMem H ((h : ℤ) - g 2) ∧ ¬ IntMem H ((h : ℤ) - g 3) ∧
    (∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair 2, ¬ IntMem H ((h : ℤ) - g u - g v)) := by
  have hp0 : matchedPair 0 ∈ compPartition g h := by rw [hh]; simp
  have hp2 : matchedPair 2 ∈ compPartition g h := by rw [hh]; simp
  have hv0 : IntMem H ((h : ℤ) - g 0) := by
    rw [← hS.generates]; exact mem_rosales_of_mem_compPartition hp0 (by decide)
  have hv1 : IntMem H ((h : ℤ) - g 1) := by
    rw [← hS.generates]; exact mem_rosales_of_mem_compPartition hp0 (by decide)
  have hv4 : IntMem H ((h : ℤ) - g 4) := by
    rw [← hS.generates]; exact mem_rosales_of_mem_compPartition hp2 (by decide)
  have hv5 : IntMem H ((h : ℤ) - g 5) := by
    rw [← hS.generates]; exact mem_rosales_of_mem_compPartition hp2 (by decide)
  have hh_mem : h ∈ H := by
    obtain ⟨m, hm, hmeq⟩ := hv0
    have : h = m + g 0 := by omega
    rw [this]; exact H.add_mem hm (hS.gen_mem 0)
  have hno2 : ¬ IntMem H ((h : ℤ) - g 2) := by
    rw [← hS.generates]
    apply not_mem_rosales_of_not_in_compPartition
    intro A hA
    rw [show compPartition g h = {matchedPair 0, matchedPair 2} from hh] at hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl <;> decide
  have hno3 : ¬ IntMem H ((h : ℤ) - g 3) := by
    rw [← hS.generates]
    apply not_mem_rosales_of_not_in_compPartition
    intro A hA
    rw [show compPartition g h = {matchedPair 0, matchedPair 2} from hh] at hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl <;> decide
  have hnc : ∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair 2, ¬ IntMem H ((h : ℤ) - g u - g v) := by
    intro u hu v hv hm
    have hne : u ≠ v := by
      simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
    apply no_edge_between_distinct_comps hp0 hp2 (by decide) hu hv
    refine ⟨hne, ?_⟩
    rw [signedDivisorFace_pair_iff _ g h hne, hS.generates]; exact hm
  exact ⟨hh_mem, hv0, hv1, hv4, hv5, hno2, hno3, hnc⟩

private theorem B0145_reps {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hh : h ∈ B0145 g) :
    (∃ a b : ℕ, IsUnwrappedRep6 g 0 h a b ∧ 1 ≤ a ∧ 1 ≤ b) ∧
    (∃ c d : ℕ, IsUnwrappedRep6 g 2 h c d ∧ 1 ≤ c ∧ 1 ≤ d) := by
  obtain ⟨⟨⟨a, b⟩, hab, _⟩, ⟨⟨c, d⟩, hcd, _⟩, _⟩ := (corollary_2_3_nowrap_x_proved hS).2.1 h hh
  exact ⟨⟨a, b, hab⟩, ⟨c, d, hcd⟩⟩

private theorem B0145_rep_pos {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hh : h ∈ B0145 g) :
    (∀ a b, IsUnwrappedRep6 g 0 h a b → 1 ≤ a ∧ 1 ≤ b) ∧
    (∀ c d, IsUnwrappedRep6 g 2 h c d → 1 ≤ c ∧ 1 ≤ d) := by
  obtain ⟨⟨a₀, b₀, hr0, ha0, hb0⟩, ⟨c₀, d₀, hr2, hc0, hd0⟩⟩ := B0145_reps hS hh
  refine ⟨fun a b hr => ?_, fun c d hr => ?_⟩
  · have hu := unwrapped_unique (k := 3) hS 0 hr hr0; omega
  · have hu := unwrapped_unique (k := 3) hS 2 hr hr2; omega

/-- Every two distinct elements of `B0145 g` are incomparable on pair `0` and on pair `2`
(strict antichain on both pairs). -/
private theorem B0145_pair_antichain {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h₁ h₂ : ℕ} (hh₁ : h₁ ∈ B0145 g) (hh₂ : h₂ ∈ B0145 g)
    (hne : h₁ ≠ h₂) {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ}
    (hr1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hr1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hr2_0 : IsUnwrappedRep6 g 0 h₂ a₂ b₂) (hr2_2 : IsUnwrappedRep6 g 2 h₂ c₂ d₂) :
    ((a₁ < a₂ ∧ b₂ < b₁) ∨ (a₂ < a₁ ∧ b₁ < b₂)) ∧
    ((c₁ < c₂ ∧ d₂ < d₁) ∨ (c₂ < c₁ ∧ d₁ < d₂)) := by
  have hno_dom0 : ∀ {x y ax bx ay by_ : ℕ}, x ∈ B0145 g → y ∈ B0145 g → x ≠ y →
      IsUnwrappedRep6 g 0 x ax bx → IsUnwrappedRep6 g 0 y ay by_ → ¬ (ax ≤ ay ∧ bx ≤ by_) := by
    intro x y ax bx ay by_ hx hy hxy hrx hry ⟨ha, hb⟩
    obtain ⟨cx, dx, hrx2, hcx1, hdx1⟩ := (B0145_reps hS hx).2
    have hnc_y := (B0145_spec hS hy).2.2.2.2.2.2.2
    have ex : ax * g 0 + bx * g 1 = x := hrx.2.2
    have ey : ay * g 0 + by_ * g 1 = y := hry.2.2
    have ex2 : cx * g 4 + dx * g 5 = x := hrx2.2.2
    have hdiff_pos : 1 ≤ (ay - ax) + (by_ - bx) := by
      by_contra h0
      have hax : ax = ay := by omega
      have hbx : bx = by_ := by omega
      apply hxy; rw [← ex, ← ey, hax, hbx]
    have hsub : y = (ay - ax) * g 0 + (by_ - bx) * g 1 + cx * g 4 + dx * g 5 := by
      have ha' : ay * g 0 = ax * g 0 + (ay - ax) * g 0 := by
        have : ay = ax + (ay - ax) := by omega
        conv_lhs => rw [this, add_mul]
      have hb' : by_ * g 1 = bx * g 1 + (by_ - bx) * g 1 := by
        have : by_ = bx + (by_ - bx) := by omega
        conv_lhs => rw [this, add_mul]
      omega
    by_cases h1 : 1 ≤ ay - ax
    · apply hnc_y 0 (by decide) 4 (by decide)
      refine ⟨(ay - ax - 1) * g 0 + (by_ - bx) * g 1 + (cx - 1) * g 4 + dx * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using
          linComb_mem hS (ay - ax - 1) (by_ - bx) 0 0 (cx - 1) dx, ?_⟩
      have hA : (ay - ax) * g 0 = (ay - ax - 1) * g 0 + g 0 := by
        have : ay - ax = (ay - ax - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hC : cx * g 4 = (cx - 1) * g 4 + g 4 := by
        have : cx = (cx - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      omega
    · have h2 : 1 ≤ by_ - bx := by omega
      apply hnc_y 1 (by decide) 4 (by decide)
      refine ⟨(ay - ax) * g 0 + (by_ - bx - 1) * g 1 + (cx - 1) * g 4 + dx * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using
          linComb_mem hS (ay - ax) (by_ - bx - 1) 0 0 (cx - 1) dx, ?_⟩
      have hB : (by_ - bx) * g 1 = (by_ - bx - 1) * g 1 + g 1 := by
        have : by_ - bx = (by_ - bx - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hC : cx * g 4 = (cx - 1) * g 4 + g 4 := by
        have : cx = (cx - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      omega
  have hno_dom2 : ∀ {x y cx dx cy dy : ℕ}, x ∈ B0145 g → y ∈ B0145 g → x ≠ y →
      IsUnwrappedRep6 g 2 x cx dx → IsUnwrappedRep6 g 2 y cy dy → ¬ (cx ≤ cy ∧ dx ≤ dy) := by
    intro x y cx dx cy dy hx hy hxy hrx hry ⟨hc, hd⟩
    obtain ⟨ax, bx, hrx0, hax1, hbx1⟩ := (B0145_reps hS hx).1
    have hnc_y := (B0145_spec hS hy).2.2.2.2.2.2.2
    have ex : cx * g 4 + dx * g 5 = x := hrx.2.2
    have ey : cy * g 4 + dy * g 5 = y := hry.2.2
    have ex0 : ax * g 0 + bx * g 1 = x := hrx0.2.2
    have hdiff_pos : 1 ≤ (cy - cx) + (dy - dx) := by
      by_contra h0
      have hcxy : cx = cy := by omega
      have hdxy : dx = dy := by omega
      apply hxy; rw [← ex, ← ey, hcxy, hdxy]
    have hsub : y = ax * g 0 + bx * g 1 + (cy - cx) * g 4 + (dy - dx) * g 5 := by
      have hc' : cy * g 4 = cx * g 4 + (cy - cx) * g 4 := by
        have : cy = cx + (cy - cx) := by omega
        conv_lhs => rw [this, add_mul]
      have hd' : dy * g 5 = dx * g 5 + (dy - dx) * g 5 := by
        have : dy = dx + (dy - dx) := by omega
        conv_lhs => rw [this, add_mul]
      omega
    by_cases h1 : 1 ≤ cy - cx
    · apply hnc_y 0 (by decide) 4 (by decide)
      refine ⟨(ax - 1) * g 0 + bx * g 1 + (cy - cx - 1) * g 4 + (dy - dx) * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using
          linComb_mem hS (ax - 1) bx 0 0 (cy - cx - 1) (dy - dx), ?_⟩
      have hA : ax * g 0 = (ax - 1) * g 0 + g 0 := by
        have : ax = (ax - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hC : (cy - cx) * g 4 = (cy - cx - 1) * g 4 + g 4 := by
        have : cy - cx = (cy - cx - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      omega
    · have h2 : 1 ≤ dy - dx := by omega
      apply hnc_y 0 (by decide) 5 (by decide)
      refine ⟨(ax - 1) * g 0 + bx * g 1 + (cy - cx) * g 4 + (dy - dx - 1) * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using
          linComb_mem hS (ax - 1) bx 0 0 (cy - cx) (dy - dx - 1), ?_⟩
      have hA : ax * g 0 = (ax - 1) * g 0 + g 0 := by
        have : ax = (ax - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hD : (dy - dx) * g 5 = (dy - dx - 1) * g 5 + g 5 := by
        have : dy - dx = (dy - dx - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      omega
  have h1 := hno_dom0 hh₁ hh₂ hne hr1_0 hr2_0
  have h2 := hno_dom0 hh₂ hh₁ hne.symm hr2_0 hr1_0
  have h3 := hno_dom2 hh₁ hh₂ hne hr1_2 hr2_2
  have h4 := hno_dom2 hh₂ hh₁ hne.symm hr2_2 hr1_2
  constructor <;> omega

/-! ### Lemma 4.1: Same-Orientation Walk Lock -/

theorem lemma_4_1_walklock_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h h' a b c d a' b' c' d' : ℕ}
    (hh : h ∈ B0145 g) (hh' : h' ∈ B0145 g)
    (hab : IsUnwrappedRep6 g 0 h a b) (hcd : IsUnwrappedRep6 g 2 h c d)
    (hab' : IsUnwrappedRep6 g 0 h' a' b') (hcd' : IsUnwrappedRep6 g 2 h' c' d')
    (ha : a' < a) (hb : b < b') (hc : c' < c) (hd : d < d') :
    h' = h + (a - a') * δ ∧ a - a' = c - c' := by
  obtain ⟨ha1, hb1⟩ := (B0145_rep_pos hS hh).1 a b hab
  obtain ⟨hc1, hd1⟩ := (B0145_rep_pos hS hh).2 c d hcd
  obtain ⟨ha'1, hb'1⟩ := (B0145_rep_pos hS hh').1 a' b' hab'
  obtain ⟨hc'1, hd'1⟩ := (B0145_rep_pos hS hh').2 c' d' hcd'
  have hnc := (B0145_spec hS hh).2.2.2.2.2.2.2
  have hnc' := (B0145_spec hS hh').2.2.2.2.2.2.2
  have hs0 : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hS.step 0
  have hs2 : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hS.step 2
  set k₁ := a - a'; set k₂ := b' - b; set m₁ := c - c'; set m₂ := d' - d
  have e0 : (a : ℤ) * g 0 + b * g 1 = h := by exact_mod_cast hab.2.2
  have e2 : (c : ℤ) * g 4 + d * g 5 = h := by exact_mod_cast hcd.2.2
  have e0' : (a' : ℤ) * g 0 + b' * g 1 = h' := by exact_mod_cast hab'.2.2
  have e2' : (c' : ℤ) * g 4 + d' * g 5 = h' := by exact_mod_cast hcd'.2.2
  have hdiff0 : (h' : ℤ) - h = (k₂ : ℤ) * g 1 - k₁ * g 0 := by
    have _c1 : (k₁ : ℤ) = (a : ℤ) - a' := by omega
    have _c2 : (k₂ : ℤ) = (b' : ℤ) - b := by omega
    rw [_c1, _c2]; linarith only [e0, e0']
  have hdiff2 : (h' : ℤ) - h = (m₂ : ℤ) * g 5 - m₁ * g 4 := by
    have _c1 : (m₁ : ℤ) = (c : ℤ) - c' := by omega
    have _c2 : (m₂ : ℤ) = (d' : ℤ) - d := by omega
    rw [_c1, _c2]; linarith only [e2, e2']
  have hkeq : k₁ = k₂ ∧ m₁ = m₂ := by
    by_contra hne
    by_cases h1 : k₁ < k₂ ∧ m₁ < m₂
    · by_cases hkc : k₁ ≤ c
      · apply hnc' 1 (by decide) 5 (by decide)
        refine ⟨(k₂ - k₁ - 1) * g 1 + (c - k₁) * g 4 + (d + k₁ - 1) * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using
            linComb_mem hS 0 (k₂ - k₁ - 1) 0 0 (c - k₁) (d + k₁ - 1), ?_⟩
        have _c0 : ((k₂ - k₁ - 1 : ℕ) : ℤ) = (k₂ : ℤ) - k₁ - 1 := by omega
        have _c1 : ((c - k₁ : ℕ) : ℤ) = (c : ℤ) - k₁ := by omega
        have _c2 : ((d + k₁ - 1 : ℕ) : ℤ) = (d : ℤ) + k₁ - 1 := by omega
        push_cast; simp only [_c0, _c1, _c2, hs0, hs2] at hdiff0 e2 ⊢
        ring_nf at hdiff0 e2 ⊢; linarith only [hdiff0, e2]
      · have hma : m₁ ≤ a := by omega
        apply hnc' 1 (by decide) 5 (by decide)
        refine ⟨(a - m₁) * g 0 + (b + m₁ - 1) * g 1 + (m₂ - m₁ - 1) * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using
            linComb_mem hS (a - m₁) (b + m₁ - 1) 0 0 0 (m₂ - m₁ - 1), ?_⟩
        have _c0 : ((a - m₁ : ℕ) : ℤ) = (a : ℤ) - m₁ := by omega
        have _c1 : ((b + m₁ - 1 : ℕ) : ℤ) = (b : ℤ) + m₁ - 1 := by omega
        have _c2 : ((m₂ - m₁ - 1 : ℕ) : ℤ) = (m₂ : ℤ) - m₁ - 1 := by omega
        push_cast; simp only [_c0, _c1, _c2, hs0, hs2] at hdiff2 e0 ⊢
        ring_nf at hdiff2 e0 ⊢; linarith only [hdiff2, e0]
    · by_cases h2 : k₂ < k₁ ∧ m₂ < m₁
      · by_cases hkd : k₂ ≤ d'
        · apply hnc 0 (by decide) 4 (by decide)
          refine ⟨(k₁ - k₂ - 1) * g 0 + (c' + k₂ - 1) * g 4 + (d' - k₂) * g 5,
            by simpa only [zero_mul, add_zero, zero_add] using
              linComb_mem hS (k₁ - k₂ - 1) 0 0 0 (c' + k₂ - 1) (d' - k₂), ?_⟩
          have _c0 : ((k₁ - k₂ - 1 : ℕ) : ℤ) = (k₁ : ℤ) - k₂ - 1 := by omega
          have _c1 : ((c' + k₂ - 1 : ℕ) : ℤ) = (c' : ℤ) + k₂ - 1 := by omega
          have _c2 : ((d' - k₂ : ℕ) : ℤ) = (d' : ℤ) - k₂ := by omega
          push_cast; simp only [_c0, _c1, _c2, hs0, hs2] at hdiff0 e2' ⊢
          ring_nf at hdiff0 e2' ⊢; linarith only [hdiff0, e2']
        · have hmb : m₂ ≤ b' := by omega
          apply hnc 0 (by decide) 4 (by decide)
          refine ⟨(a' + m₂ - 1) * g 0 + (b' - m₂) * g 1 + (m₁ - m₂ - 1) * g 4,
            by simpa only [zero_mul, add_zero, zero_add] using
              linComb_mem hS (a' + m₂ - 1) (b' - m₂) 0 0 (m₁ - m₂ - 1) 0, ?_⟩
          have _c0 : ((a' + m₂ - 1 : ℕ) : ℤ) = (a' : ℤ) + m₂ - 1 := by omega
          have _c1 : ((b' - m₂ : ℕ) : ℤ) = (b' : ℤ) - m₂ := by omega
          have _c2 : ((m₁ - m₂ - 1 : ℕ) : ℤ) = (m₁ : ℤ) - m₂ - 1 := by omega
          push_cast; simp only [_c0, _c1, _c2, hs0, hs2] at hdiff2 e0' ⊢
          ring_nf at hdiff2 e0' ⊢; linarith only [hdiff2, e0']
      · by_cases h3 : k₁ ≤ k₂ ∧ m₂ ≤ m₁
        · have hδ_rel : ((m₂ : ℤ) - k₁) * δ = ((k₂ - k₁ : ℕ) : ℤ) * g 1 + ((m₁ - m₂ : ℕ) : ℤ) * g 4 := by
            have _c1 : ((k₂ - k₁ : ℕ) : ℤ) = (k₂ : ℤ) - k₁ := by omega
            have _c2 : ((m₁ - m₂ : ℕ) : ℤ) = (m₁ : ℤ) - m₂ := by omega
            rw [_c1, _c2]; simp only [hs0, hs2] at hdiff0 hdiff2 ⊢
            ring_nf at hdiff0 hdiff2 ⊢; linarith only [hdiff0, hdiff2]
          have hpos : (0 : ℤ) < ((m₂ : ℤ) - k₁) * δ := by
            have hg1 := hS.gen_pos 1; have hg4 := hS.gen_pos 4
            by_cases hk : k₁ < k₂
            · have : (0 : ℤ) < ((k₂ - k₁ : ℕ) : ℤ) * g 1 := mul_pos (by omega) (by exact_mod_cast hg1)
              have : (0 : ℤ) ≤ ((m₁ - m₂ : ℕ) : ℤ) * g 4 := by positivity
              linarith only [hδ_rel, ‹(0 : ℤ) < _›, ‹(0 : ℤ) ≤ _›]
            · have hm : m₂ < m₁ := by omega
              have : (0 : ℤ) ≤ ((k₂ - k₁ : ℕ) : ℤ) * g 1 := by positivity
              have : (0 : ℤ) < ((m₁ - m₂ : ℕ) : ℤ) * g 4 := mul_pos (by omega) (by exact_mod_cast hg4)
              linarith only [hδ_rel, ‹(0 : ℤ) ≤ _›, ‹(0 : ℤ) < _›]
          have hm2_gt : k₁ < m₂ := by
            have hδp : (0 : ℤ) < δ := by exact_mod_cast hS.hδ
            by_contra hle; have : ((m₂ : ℤ) - k₁) * δ ≤ 0 := by nlinarith only [hle, hδp]
            linarith only [hpos, this]
          by_cases hk : k₁ < k₂
          · apply hnc' 1 (by decide) 4 (by decide)
            refine ⟨(k₂ - k₁ - 1) * g 1 + (c' + (m₁ - k₁) - 1) * g 4 + (d' - (m₂ - k₁)) * g 5,
              by simpa only [zero_mul, add_zero, zero_add] using
                linComb_mem hS 0 (k₂ - k₁ - 1) 0 0 (c' + (m₁ - k₁) - 1) (d' - (m₂ - k₁)), ?_⟩
            have _c0 : ((k₂ - k₁ - 1 : ℕ) : ℤ) = (k₂ : ℤ) - k₁ - 1 := by omega
            have _c1 : ((m₁ - k₁ : ℕ) : ℤ) = (m₁ : ℤ) - k₁ := by omega
            have _c2 : ((c' + (m₁ - k₁) - 1 : ℕ) : ℤ) = (c' : ℤ) + ((m₁ : ℤ) - k₁) - 1 := by omega
            have _c3 : ((d' - (m₂ - k₁) : ℕ) : ℤ) = (d' : ℤ) - ((m₂ : ℤ) - k₁) := by omega
            have _c4 : ((k₂ - k₁ : ℕ) : ℤ) = (k₂ : ℤ) - k₁ := by omega
            have _c5 : ((m₁ - m₂ : ℕ) : ℤ) = (m₁ : ℤ) - m₂ := by omega
            rw [_c4, _c5] at hδ_rel
            push_cast; simp only [_c0, _c2, _c3, hs0, hs2] at hδ_rel e2' ⊢
            ring_nf at hδ_rel e2' ⊢; linarith only [hδ_rel, e2']
          · have hk_eq : k₁ = k₂ := by omega
            have hmul : ((m₁ - k₁ : ℕ) : ℤ) * g 4 = ((m₂ - k₁ : ℕ) : ℤ) * g 5 := by
              have _c1 : ((m₁ - k₁ : ℕ) : ℤ) = (m₁ : ℤ) - k₁ := by omega
              have _c2 : ((m₂ - k₁ : ℕ) : ℤ) = (m₂ : ℤ) - k₁ := by omega
              have _c5 : ((m₁ - m₂ : ℕ) : ℤ) = (m₁ : ℤ) - m₂ := by omega
              have _c6 : (k₁ : ℤ) = (k₂ : ℤ) := by exact_mod_cast hk_eq
              have _c7 : ((k₂ - k₁ : ℕ) : ℤ) = 0 := by omega
              rw [_c7, _c5, zero_mul, zero_add] at hδ_rel
              rw [_c1, _c2]; simp only [hs2]; rw [_c6] at hδ_rel ⊢; linarith only [hδ_rel]
            obtain ⟨t, _, ht2⟩ := cLo_cHi_dvd_of_mul_eq hS 2 hmul
            have hchi_pos : (0 : ℤ) < cHi6 g 2 := by exact_mod_cast cHi_pos (k := 3) hS 2
            have ht_pos : 1 ≤ t := by
              have : (0 : ℤ) < t * cHi6 g 2 := by omega
              nlinarith only [this, hchi_pos]
            have hd'_lt : (d' : ℤ) < cHi6 g 2 := by exact_mod_cast hcd'.2.1
            have hle : ((m₂ - k₁ : ℕ) : ℤ) ≤ d' := by exact_mod_cast (show m₂ - k₁ ≤ d' by omega)
            have hmono : (cHi6 g 2 : ℤ) ≤ t * cHi6 g 2 := le_mul_of_one_le_left (le_of_lt hchi_pos) ht_pos
            linarith only [ht2, hle, hmono, hd'_lt]
        · -- Mirror Case 4: `k₂ ≤ k₁ ∧ m₁ ≤ m₂`
          have h4 : k₂ ≤ k₁ ∧ m₁ ≤ m₂ := by omega
          have hδ_rel : ((k₂ : ℤ) - m₁) * δ = ((m₂ - m₁ : ℕ) : ℤ) * g 5 + ((k₁ - k₂ : ℕ) : ℤ) * g 0 := by
            have _c1 : ((m₂ - m₁ : ℕ) : ℤ) = (m₂ : ℤ) - m₁ := by omega
            have _c2 : ((k₁ - k₂ : ℕ) : ℤ) = (k₁ : ℤ) - k₂ := by omega
            rw [_c1, _c2]; simp only [hs0, hs2] at hdiff0 hdiff2 ⊢
            ring_nf at hdiff0 hdiff2 ⊢; linarith only [hdiff0, hdiff2]
          have hpos : (0 : ℤ) < ((k₂ : ℤ) - m₁) * δ := by
            have hg5 := hS.gen_pos 5; have hg0 := hS.gen_pos 0
            by_cases hm : m₁ < m₂
            · have : (0 : ℤ) < ((m₂ - m₁ : ℕ) : ℤ) * g 5 := mul_pos (by omega) (by exact_mod_cast hg5)
              have : (0 : ℤ) ≤ ((k₁ - k₂ : ℕ) : ℤ) * g 0 := by positivity
              linarith only [hδ_rel, ‹(0 : ℤ) < _›, ‹(0 : ℤ) ≤ _›]
            · have hk : k₂ < k₁ := by omega
              have : (0 : ℤ) ≤ ((m₂ - m₁ : ℕ) : ℤ) * g 5 := by positivity
              have : (0 : ℤ) < ((k₁ - k₂ : ℕ) : ℤ) * g 0 := mul_pos (by omega) (by exact_mod_cast hg0)
              linarith only [hδ_rel, ‹(0 : ℤ) ≤ _›, ‹(0 : ℤ) < _›]
          have hk2_gt : m₁ < k₂ := by
            have hδp : (0 : ℤ) < δ := by exact_mod_cast hS.hδ
            by_contra hle; have : ((k₂ : ℤ) - m₁) * δ ≤ 0 := by nlinarith only [hle, hδp]
            linarith only [hpos, this]
          by_cases hm : m₁ < m₂
          · apply hnc' 0 (by decide) 5 (by decide)
            refine ⟨(a' + (k₁ - m₁) - 1) * g 0 + (b' - (k₂ - m₁)) * g 1 + (m₂ - m₁ - 1) * g 5,
              by simpa only [zero_mul, add_zero, zero_add] using
                linComb_mem hS (a' + (k₁ - m₁) - 1) (b' - (k₂ - m₁)) 0 0 0 (m₂ - m₁ - 1), ?_⟩
            have _c0 : ((m₂ - m₁ - 1 : ℕ) : ℤ) = (m₂ : ℤ) - m₁ - 1 := by omega
            have _c2 : ((a' + (k₁ - m₁) - 1 : ℕ) : ℤ) = (a' : ℤ) + ((k₁ : ℤ) - m₁) - 1 := by omega
            have _c3 : ((b' - (k₂ - m₁) : ℕ) : ℤ) = (b' : ℤ) - ((k₂ : ℤ) - m₁) := by omega
            have _c4 : ((m₂ - m₁ : ℕ) : ℤ) = (m₂ : ℤ) - m₁ := by omega
            have _c5 : ((k₁ - k₂ : ℕ) : ℤ) = (k₁ : ℤ) - k₂ := by omega
            rw [_c4, _c5] at hδ_rel
            push_cast; simp only [_c0, _c2, _c3, hs0, hs2] at hδ_rel e0' ⊢
            ring_nf at hδ_rel e0' ⊢; linarith only [hδ_rel, e0']
          · have hm_eq : m₁ = m₂ := by omega
            have hmul : ((k₁ - m₁ : ℕ) : ℤ) * g 0 = ((k₂ - m₁ : ℕ) : ℤ) * g 1 := by
              have _c1 : ((k₁ - m₁ : ℕ) : ℤ) = (k₁ : ℤ) - m₁ := by omega
              have _c2 : ((k₂ - m₁ : ℕ) : ℤ) = (k₂ : ℤ) - m₁ := by omega
              have _c5 : ((k₁ - k₂ : ℕ) : ℤ) = (k₁ : ℤ) - k₂ := by omega
              have _c6 : (m₁ : ℤ) = (m₂ : ℤ) := by exact_mod_cast hm_eq
              have _c7 : ((m₂ - m₁ : ℕ) : ℤ) = 0 := by omega
              rw [_c7, _c5, zero_mul, zero_add] at hδ_rel
              rw [_c1, _c2]; simp only [hs0]; rw [_c6] at hδ_rel ⊢; linarith only [hδ_rel]
            obtain ⟨t, _, ht2⟩ := cLo_cHi_dvd_of_mul_eq hS 0 hmul
            have hchi_pos : (0 : ℤ) < cHi6 g 0 := by exact_mod_cast cHi_pos (k := 3) hS 0
            have ht_pos : 1 ≤ t := by
              have : (0 : ℤ) < t * cHi6 g 0 := by omega
              nlinarith only [this, hchi_pos]
            have hb'_lt : (b' : ℤ) < cHi6 g 0 := by exact_mod_cast hab'.2.1
            have hle : ((k₂ - m₁ : ℕ) : ℤ) ≤ b' := by exact_mod_cast (show k₂ - m₁ ≤ b' by omega)
            have hmono : (cHi6 g 0 : ℤ) ≤ t * cHi6 g 0 := le_mul_of_one_le_left (le_of_lt hchi_pos) ht_pos
            linarith only [ht2, hle, hmono, hb'_lt]
  have h1 : (h' : ℤ) = (h : ℤ) + (k₁ : ℤ) * δ := by
    rw [← hkeq.1] at hdiff0; rw [hs0] at hdiff0; linarith only [hdiff0]
  have h2 : (h' : ℤ) = (h : ℤ) + (m₁ : ℤ) * δ := by
    rw [← hkeq.2] at hdiff2; rw [hs2] at hdiff2; linarith only [hdiff2]
  have hkm : k₁ = m₁ := by
    have hδp : (0 : ℤ) < δ := by exact_mod_cast hS.hδ
    have : ((k₁ : ℤ) - m₁) * δ = 0 := by linarith only [h1, h2]
    have := mul_eq_zero.mp this
    rcases this with h0 | h0 <;> omega
  exact ⟨by exact_mod_cast h1, hkm⟩

/-! ### Galvin's Dilworth Theorem on Finite Posets -/

private theorem exists_maximal_finset {α : Type*} [DecidableEq α] (lt : α → α → Prop)
    [DecidableRel lt] (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    {S : Finset α} (hS : S.Nonempty) : ∃ a ∈ S, ∀ y ∈ S, ¬ lt a y := by
  obtain ⟨a, haS, hmin⟩ := S.exists_min_image (fun x => (S.filter (fun y => lt x y)).card) hS
  refine ⟨a, haS, fun y hyS hlt => ?_⟩
  have hsub : S.filter (fun z => lt y z) ⊂ S.filter (fun z => lt a z) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨y, Finset.mem_filter.mpr ⟨hyS, hlt⟩, fun hm => hirr y (Finset.mem_filter.mp hm).2⟩
    · intro z hz
      obtain ⟨hzS, hzy⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hzS, htrans a y z hlt hzy⟩
  have hlt_card := Finset.card_lt_card hsub
  have hle := hmin y hyS
  omega

private theorem dilworth_finset {α : Type*} [DecidableEq α] (lt : α → α → Prop)
    [DecidableRel lt] (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z) :
    ∀ (k : ℕ) (S : Finset α),
      (∀ A ⊆ S, (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ lt x y) → A.card ≤ k) →
      ∃ (m : ℕ) (Cs : Fin m → Finset α), m ≤ k ∧
        (∀ i, ∀ x ∈ Cs i, ∀ y ∈ Cs i, x = y ∨ lt x y ∨ lt y x) ∧
        (∀ i j, i ≠ j → Disjoint (Cs i) (Cs j)) ∧
        (∀ x, x ∈ S ↔ ∃ i, x ∈ Cs i) := by
  intro k
  induction k with
  | zero =>
    intro S hW
    have hSe : S = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have := hW {x} (Finset.singleton_subset_iff.mpr hx) (by simp)
      simp at this
    exact ⟨0, Fin.elim0, le_rfl, fun i => i.elim0, fun i => i.elim0, fun x => by simp [hSe]⟩
  | succ k ih_k =>
    intro S
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | _ n ih_n =>
      intro hW
      by_cases hSe : S = ∅
      · exact ⟨0, Fin.elim0, by omega, fun i => i.elim0, fun i => i.elim0, fun x => by simp [hSe]⟩
      · obtain ⟨a, haS, ha_max⟩ := exists_maximal_finset lt hirr htrans (Finset.nonempty_iff_ne_empty.mpr hSe)
        let S' := S.erase a
        have hS'_sub : S' ⊆ S := Finset.erase_subset a S
        have hS'_card : S'.card < n := by
          change (S.erase a).card < n
          have := Finset.card_erase_lt_of_mem haS; omega
        have hW' : ∀ A ⊆ S', (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ lt x y) → A.card ≤ k + 1 :=
          fun A hA => hW A (hA.trans hS'_sub)
        -- Helper: append one disjoint chain `K0` to a partition `(m', Cs')`
        have append_chain : ∀ (K0 : Finset α) (m' : ℕ) (Cs' : Fin m' → Finset α),
            m' ≤ k →
            (∀ x ∈ K0, ∀ y ∈ K0, x = y ∨ lt x y ∨ lt y x) →
            (∀ i, ∀ x ∈ Cs' i, ∀ y ∈ Cs' i, x = y ∨ lt x y ∨ lt y x) →
            (∀ i j, i ≠ j → Disjoint (Cs' i) (Cs' j)) →
            (∀ i, Disjoint K0 (Cs' i)) →
            (∀ x, x ∈ S ↔ x ∈ K0 ∨ ∃ i, x ∈ Cs' i) →
            ∃ (m : ℕ) (Cs : Fin m → Finset α), m ≤ k + 1 ∧
              (∀ i, ∀ x ∈ Cs i, ∀ y ∈ Cs i, x = y ∨ lt x y ∨ lt y x) ∧
              (∀ i j, i ≠ j → Disjoint (Cs i) (Cs j)) ∧
              (∀ x, x ∈ S ↔ ∃ i, x ∈ Cs i) := by
          intro K0 m' Cs' hm' hK0 hCs' hdisj' hdisjK hcov
          refine ⟨m' + 1, Fin.cons K0 Cs', by omega, ?_, ?_, ?_⟩
          · intro i; refine Fin.cases ?_ ?_ i
            · exact hK0
            · exact hCs'
          · intro i j
            refine Fin.cases ?_ ?_ i
            · refine Fin.cases ?_ ?_ j
              · intro hij; exact (hij rfl).elim
              · intro j' _; exact hdisjK j'
            · intro i'
              refine Fin.cases ?_ ?_ j
              · intro _; exact (hdisjK i').symm
              · intro j' hij; exact hdisj' i' j' (fun h => hij (congrArg Fin.succ h))
          · intro x; rw [hcov]; constructor
            · rintro (hx | ⟨i, hxi⟩)
              · exact ⟨0, hx⟩
              · exact ⟨i.succ, hxi⟩
            · rintro ⟨i, hxi⟩
              refine Fin.cases (fun h => Or.inl h) (fun i' h => Or.inr ⟨i', h⟩) i hxi
        classical
        by_cases hsmall : ∀ A ⊆ S', (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ lt x y) → A.card ≤ k
        · obtain ⟨m', Cs', hm', hch', hdisj', hcov'⟩ := ih_k S' hsmall
          exact append_chain {a} m' Cs' hm' (by simp) hch' hdisj'
            (fun i => Finset.disjoint_singleton_left.mpr fun ha' =>
              (Finset.notMem_erase a S) ((hcov' a).mpr ⟨i, ha'⟩))
            (fun x => by
              rw [Finset.mem_singleton, ← hcov' x]
              by_cases hxa : x = a
              · subst hxa; simp [haS]
              · simp [S', hxa])
        · push Not at hsmall
          obtain ⟨A₀, hA₀_sub, hA₀_anti, hA₀_gt⟩ := hsmall
          have hA₀_card : A₀.card = k + 1 := by have := hW' A₀ hA₀_sub hA₀_anti; omega
          obtain ⟨m', Cs', hm', hch', hdisj', hcov'⟩ := ih_n S'.card hS'_card S' rfl hW'
          -- Helper: any `(k+1)`-antichain in `S'` meets every chain `Cs' i`
          have hanti_hits : ∀ (A : Finset α), A ⊆ S' →
              (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ lt x y) → A.card = k + 1 →
              m' = k + 1 ∧ ∀ i : Fin m', (A ∩ Cs' i).Nonempty := by
            intro A hA_sub hA_anti hA_c
            have hle1 (i : Fin m') : (A ∩ Cs' i).card ≤ 1 := by
              rw [Finset.card_le_one]
              intro x hx y hy
              obtain ⟨hxA, hxC⟩ := Finset.mem_inter.mp hx
              obtain ⟨hyA, hyC⟩ := Finset.mem_inter.mp hy
              by_contra hxy
              rcases hch' i x hxC y hyC with rfl | hlt | hlt
              · exact hxy rfl
              · exact hA_anti x hxA y hyA hxy hlt
              · exact hA_anti y hyA x hxA (Ne.symm hxy) hlt
            have hA_eq : A = Finset.univ.biUnion (fun i : Fin m' => A ∩ Cs' i) := by
              ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
              constructor
              · intro hxA; obtain ⟨i, hxi⟩ := (hcov' x).mp (hA_sub hxA); exact ⟨i, hxA, hxi⟩
              · rintro ⟨_, hxA, _⟩; exact hxA
            have hsum_eq : A.card = ∑ i : Fin m', (A ∩ Cs' i).card := by
              conv_lhs => rw [hA_eq]
              exact Finset.card_biUnion fun i _ j _ hij =>
                Finset.disjoint_of_subset_left Finset.inter_subset_right
                  (Finset.disjoint_of_subset_right Finset.inter_subset_right (hdisj' i j hij))
            have hsum_le : ∑ i : Fin m', (A ∩ Cs' i).card ≤ m' := by
              calc ∑ i : Fin m', (A ∩ Cs' i).card ≤ ∑ _i : Fin m', 1 :=
                    Finset.sum_le_sum fun i _ => hle1 i
                _ = m' := by simp
            have hm'_eq : m' = k + 1 := by omega
            refine ⟨hm'_eq, fun i => ?_⟩
            by_contra hempty
            have h0 : (A ∩ Cs' i).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hempty)
            have hsum_lt : ∑ j : Fin m', (A ∩ Cs' j).card ≤ m' - 1 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h0, zero_add]
              calc ∑ j ∈ Finset.univ.erase i, (A ∩ Cs' j).card
                  ≤ ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum fun j _ => hle1 j
                _ = (Finset.univ.erase i).card := by simp
                _ = m' - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
            omega
          have hm'_eq : m' = k + 1 := (hanti_hits A₀ hA₀_sub hA₀_anti hA₀_card).1
          let inMaxAnti (x : α) : Prop :=
            ∃ A ⊆ S', (∀ u ∈ A, ∀ v ∈ A, u ≠ v → ¬ lt u v) ∧ A.card = k + 1 ∧ x ∈ A
          let M (i : Fin m') : Finset α := (Cs' i).filter inMaxAnti
          have hM_ne (i : Fin m') : (M i).Nonempty := by
            obtain ⟨z, hz⟩ := (hanti_hits A₀ hA₀_sub hA₀_anti hA₀_card).2 i
            obtain ⟨hzA, hzC⟩ := Finset.mem_inter.mp hz
            exact ⟨z, Finset.mem_filter.mpr ⟨hzC, ⟨A₀, hA₀_sub, hA₀_anti, hA₀_card, hzA⟩⟩⟩
          have hM_max (i : Fin m') : ∃ x ∈ M i, ∀ y ∈ M i, y = x ∨ lt y x := by
            obtain ⟨x, hxM, hxmax⟩ := exists_maximal_finset lt hirr htrans (hM_ne i)
            refine ⟨x, hxM, fun y hyM => ?_⟩
            rcases hch' i x (Finset.mem_filter.mp hxM).1 y (Finset.mem_filter.mp hyM).1 with rfl | hlt | hlt
            · exact Or.inl rfl
            · exact (hxmax y hyM hlt).elim
            · exact Or.inr hlt
          choose x hxM hx_max using hM_max
          have hx_in_C (i : Fin m') : x i ∈ Cs' i := (Finset.mem_filter.mp (hxM i)).1
          have hx_in_S' (i : Fin m') : x i ∈ S' := (hcov' (x i)).mpr ⟨i, hx_in_C i⟩
          have hx_inj : Function.Injective x := fun i j hij => by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj' i j hne) (hx_in_C i) (hij ▸ hx_in_C j)
          have hx_anti : ∀ i j : Fin m', i ≠ j → ¬ lt (x i) (x j) := by
            intro i j hij hlt
            obtain ⟨A, hA_sub, hA_anti, hA_c, hxjA⟩ := (Finset.mem_filter.mp (hxM j)).2
            obtain ⟨y, hy⟩ := (hanti_hits A hA_sub hA_anti hA_c).2 i
            obtain ⟨hyA, hyC⟩ := Finset.mem_inter.mp hy
            have hyM : y ∈ M i := Finset.mem_filter.mpr ⟨hyC, ⟨A, hA_sub, hA_anti, hA_c, hyA⟩⟩
            have hy_ne_xj : y ≠ x j := fun heq =>
              Finset.disjoint_left.mp (hdisj' i j hij) hyC (heq ▸ hx_in_C j)
            rcases hx_max i y hyM with rfl | hlt'
            · exact hA_anti (x i) hyA (x j) hxjA hy_ne_xj hlt
            · exact hA_anti y hyA (x j) hxjA hy_ne_xj (htrans y (x i) (x j) hlt' hlt)
          -- `insert a (univ.image x)` has card `k + 2`, so `lt (x i₀) a` for some `i₀`!
          have hex_below_a : ∃ i₀ : Fin m', lt (x i₀) a := by
            by_contra hnone; push Not at hnone
            let X := Finset.univ.image x
            have ha_not_X : a ∉ X := by
              intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
              have hmem_i : x i ∈ S.erase a := hx_in_S' i
              rw [hi] at hmem_i
              exact Finset.notMem_erase a S hmem_i
            have hcard_ins : (insert a X).card = k + 2 := by
              rw [Finset.card_insert_of_notMem ha_not_X, Finset.card_image_of_injective _ hx_inj,
                Finset.card_fin, hm'_eq]
            have hle := hW (insert a X) (by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzX
              · exact haS
              · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzX; exact hS'_sub (hx_in_S' i))
              (fun u hu v hv huv => by
                rcases Finset.mem_insert.mp hu with rfl | huX <;>
                rcases Finset.mem_insert.mp hv with rfl | hvX
                · exact (huv rfl).elim
                · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvX
                  exact ha_max (x j) (hS'_sub (hx_in_S' j))
                · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huX
                  exact hnone i
                · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huX
                  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvX
                  exact hx_anti i j (fun h => huv (congrArg x h)))
            omega
          obtain ⟨i₀, hi₀_lt⟩ := hex_below_a
          let K0 : Finset α := insert a ((Cs' i₀).filter (fun z => z = x i₀ ∨ lt z (x i₀)))
          have hK0_sub : K0 ⊆ S := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact haS
            · exact hS'_sub ((hcov' z).mpr ⟨i₀, (Finset.mem_filter.mp hz').1⟩)
          have hK0_chain : ∀ u ∈ K0, ∀ v ∈ K0, u = v ∨ lt u v ∨ lt v u := by
            intro u hu v hv
            rcases Finset.mem_insert.mp hu with rfl | hu' <;>
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact Or.inl rfl
            · right; right
              rcases (Finset.mem_filter.mp hv').2 with rfl | hlt'
              · exact hi₀_lt
              · exact htrans v (x i₀) _ hlt' hi₀_lt
            · right; left
              rcases (Finset.mem_filter.mp hu').2 with rfl | hlt'
              · exact hi₀_lt
              · exact htrans u (x i₀) _ hlt' hi₀_lt
            · exact hch' i₀ u (Finset.mem_filter.mp hu').1 v (Finset.mem_filter.mp hv').1
          have hrem_width : ∀ A ⊆ S \ K0, (∀ u ∈ A, ∀ v ∈ A, u ≠ v → ¬ lt u v) → A.card ≤ k := by
            intro A hA_sub hA_anti
            have hA_sub_S' : A ⊆ S' := fun z hz => by
              have h1 := Finset.mem_sdiff.mp (hA_sub hz)
              have hne : z ≠ a := fun heq => h1.2 (heq ▸ Finset.mem_insert_self _ _)
              exact Finset.mem_erase.mpr ⟨hne, h1.1⟩
            have hle := hW' A hA_sub_S' hA_anti
            by_contra hgt
            have hAc : A.card = k + 1 := by omega
            obtain ⟨z, hz⟩ := (hanti_hits A hA_sub_S' hA_anti hAc).2 i₀
            obtain ⟨hzA, hzC⟩ := Finset.mem_inter.mp hz
            have hzM : z ∈ M i₀ := Finset.mem_filter.mpr ⟨hzC, ⟨A, hA_sub_S', hA_anti, hAc, hzA⟩⟩
            have hzK0 : z ∈ K0 := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzC, hx_max i₀ z hzM⟩)
            exact (Finset.mem_sdiff.mp (hA_sub hzA)).2 hzK0
          obtain ⟨m'', Cs'', hm'', hch'', hdisj'', hcov''⟩ := ih_k (S \ K0) hrem_width
          exact append_chain K0 m'' Cs'' hm'' hK0_chain hch'' hdisj''
            (fun i => Finset.disjoint_left.mpr fun z hzK hzC =>
              (Finset.mem_sdiff.mp ((hcov'' z).mpr ⟨i, hzC⟩)).2 hzK)
            (fun z => by
              by_cases hzK : z ∈ K0
              · simp [hzK, hK0_sub hzK]
              · simp [hzK, ← hcov'' z])

/-! ### Lemma 4.2: At Most Three Same-Orientation Chains of Walks -/

/-- Type 1/2/3 analysis of an opposite-orientation pair `(h_i, h_j)` with `a_i < a_j, b_i > b_j, c_i > c_j, d_i < d_j`. -/
private theorem opp_pair_types {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {hi hj ai bi ci di aj bj cj dj : ℕ}
    (hhi : hi ∈ B0145 g) (hhj : hj ∈ B0145 g)
    (hri0 : IsUnwrappedRep6 g 0 hi ai bi) (hri2 : IsUnwrappedRep6 g 2 hi ci di)
    (hrj0 : IsUnwrappedRep6 g 0 hj aj bj) (hrj2 : IsUnwrappedRep6 g 2 hj cj dj)
    (ha : ai < aj) (hb : bj < bi) (hc : cj < ci) (hd : di < dj) :
    -- Type 1: `A > B ∧ C > D` implies `B > di ∧ D > bj`
    (bi - bj < aj - ai ∧ dj - di < ci - cj → di < bi - bj ∧ bj < dj - di) ∧
    -- Type 2: `A > B ∧ C ≤ D` implies `B > di` and for any third `hk` with `aj < ak` (opp), `D > (ak - aj) + ai`
    (bi - bj < aj - ai ∧ ci - cj ≤ dj - di →
      di < bi - bj ∧
      ∀ hk ak bk : ℕ, hk ∈ B0145 g → IsUnwrappedRep6 g 0 hk ak bk → aj < ak →
        (ak - aj) + ai < dj - di) ∧
    -- Type 3: `A ≤ B ∧ C > D` implies `D > bj` and for any earlier `hl` with `ci < cl` (opp), `B > (cl - ci) + cj`
    (aj - ai ≤ bi - bj ∧ dj - di < ci - cj →
      bj < dj - di ∧
      ∀ hl cl dl : ℕ, hl ∈ B0145 g → IsUnwrappedRep6 g 2 hl cl dl → ci < cl →
        (cl - ci) + cj < bi - bj) ∧
    -- Cannot have `A ≤ B ∧ C ≤ D`
    ¬ (aj - ai ≤ bi - bj ∧ ci - cj ≤ dj - di) := by
  have hs0 : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hS.step 0
  have hs2 : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hS.step 2
  have hnc_i := (B0145_spec hS hhi).2.2.2.2.2.2.2
  have hnc_j := (B0145_spec hS hhj).2.2.2.2.2.2.2
  obtain ⟨hai1, hbi1⟩ := (B0145_rep_pos hS hhi).1 ai bi hri0
  obtain ⟨hci1, hdi1⟩ := (B0145_rep_pos hS hhi).2 ci di hri2
  obtain ⟨haj1, hbj1⟩ := (B0145_rep_pos hS hhj).1 aj bj hrj0
  obtain ⟨hcj1, hdj1⟩ := (B0145_rep_pos hS hhj).2 cj dj hrj2
  set A := aj - ai; set B := bi - bj; set C := ci - cj; set D := dj - di
  have ei0 : (ai : ℤ) * g 0 + bi * g 1 = hi := by exact_mod_cast hri0.2.2
  have ei2 : (ci : ℤ) * g 4 + di * g 5 = hi := by exact_mod_cast hri2.2.2
  have ej0 : (aj : ℤ) * g 0 + bj * g 1 = hj := by exact_mod_cast hrj0.2.2
  have ej2 : (cj : ℤ) * g 4 + dj * g 5 = hj := by exact_mod_cast hrj2.2.2
  have hdiff_master : ((A : ℤ) - B) * g 0 + ((C : ℤ) - D) * g 4 = ((B : ℤ) + D) * δ := by
    have _cA : (A : ℤ) = (aj : ℤ) - ai := by omega
    have _cB : (B : ℤ) = (bi : ℤ) - bj := by omega
    have _cC : (C : ℤ) = (ci : ℤ) - cj := by omega
    have _cD : (D : ℤ) = (dj : ℤ) - di := by omega
    rw [_cA, _cB, _cC, _cD]; simp only [hs0, hs2] at ei0 ei2 ej0 ej2 ⊢
    ring_nf at ei0 ei2 ej0 ej2 ⊢; linarith only [ei0, ei2, ej0, ej2]
  have hB_gt_di (hAB : B < A) : di < B := by
    by_contra hle
    -- `hj = (A - B) g 0 + (ci + B) g 4 + (di - B) g 5` -> `(0, 4)` edge in `hj`!
    apply hnc_j 0 (by decide) 4 (by decide)
    refine ⟨(A - B - 1) * g 0 + (ci + B - 1) * g 4 + (di - B) * g 5,
      by simpa only [zero_mul, add_zero, zero_add] using
        linComb_mem hS (A - B - 1) 0 0 0 (ci + B - 1) (di - B), ?_⟩
    have _c0 : ((A - B - 1 : ℕ) : ℤ) = (aj : ℤ) - ai - (bi - bj) - 1 := by omega
    have _c1 : ((ci + B - 1 : ℕ) : ℤ) = (ci : ℤ) + (bi - bj) - 1 := by omega
    have _c2 : ((di - B : ℕ) : ℤ) = (di : ℤ) - (bi - bj) := by omega
    push_cast; simp only [_c0, _c1, _c2, hs0, hs2] at ei0 ei2 ej0 ⊢
    ring_nf at ei0 ei2 ej0 ⊢; linarith only [ei0, ei2, ej0]
  have hD_gt_bj (hCD : D < C) : bj < D := by
    by_contra hle
    -- `hi = (aj + D) g 0 + (bj - D) g 1 + (C - D) g 4` -> `(0, 4)` edge in `hi`!
    apply hnc_i 0 (by decide) 4 (by decide)
    refine ⟨(aj + D - 1) * g 0 + (bj - D) * g 1 + (C - D - 1) * g 4,
      by simpa only [zero_mul, add_zero, zero_add] using
        linComb_mem hS (aj + D - 1) (bj - D) 0 0 (C - D - 1) 0, ?_⟩
    have _c0 : ((aj + D - 1 : ℕ) : ℤ) = (aj : ℤ) + (dj - di) - 1 := by omega
    have _c1 : ((bj - D : ℕ) : ℤ) = (bj : ℤ) - (dj - di) := by omega
    have _c2 : ((C - D - 1 : ℕ) : ℤ) = (ci : ℤ) - cj - (dj - di) - 1 := by omega
    push_cast; simp only [_c0, _c1, _c2, hs0, hs2] at ei2 ej0 ej2 ⊢
    ring_nf at ei2 ej0 ej2 ⊢; linarith only [ei2, ej0, ej2]
  refine ⟨fun ⟨hAB, hCD⟩ => ⟨hB_gt_di hAB, hD_gt_bj hCD⟩, ?_, ?_, ?_⟩
  · -- Type 2
    rintro ⟨hAB, hCD⟩
    refine ⟨hB_gt_di hAB, fun hk ak bk hhk hrk0 hajak => ?_⟩
    by_contra hle
    have hBD_le : B + D ≤ ak - (A - B) := by omega
    have hp_pos : 1 ≤ A - B := by omega
    have hnc_k := (B0145_spec hS hhk).2.2.2.2.2.2.2
    obtain ⟨hak1, hbk1⟩ := (B0145_rep_pos hS hhk).1 ak bk hrk0
    have ek0 : (ak : ℤ) * g 0 + bk * g 1 = hk := by exact_mod_cast hrk0.2.2
    -- `(A - B) g 0 = (D - C) g 4 + (B + D) δ`
    have hrel_t2 : ((A - B : ℕ) : ℤ) * g 0 = ((D - C : ℕ) : ℤ) * g 4 + ((B + D : ℕ) : ℤ) * δ := by
      have _c1 : ((A - B : ℕ) : ℤ) = (A : ℤ) - B := by omega
      have _c2 : ((D - C : ℕ) : ℤ) = (D : ℤ) - C := by omega
      push_cast; rw [_c1, _c2]; linarith only [hdiff_master]
    by_cases hr : 1 ≤ D - C
    · apply hnc_k 1 (by decide) 4 (by decide)
      refine ⟨(ak - (A - B) - (B + D)) * g 0 + (bk + (B + D) - 1) * g 1 + (D - C - 1) * g 4,
        by simpa only [zero_mul, add_zero, zero_add] using
          linComb_mem hS (ak - (A - B) - (B + D)) (bk + (B + D) - 1) 0 0 (D - C - 1) 0, ?_⟩
      have _c0 : ((ak - (A - B) - (B + D) : ℕ) : ℤ) = (ak : ℤ) - (A - B : ℕ) - (B + D : ℕ) := by omega
      have _c1 : ((bk + (B + D) - 1 : ℕ) : ℤ) = (bk : ℤ) + (B + D : ℕ) - 1 := by omega
      have _c2 : ((D - C - 1 : ℕ) : ℤ) = ((D - C : ℕ) : ℤ) - 1 := by omega
      push_cast; simp only [_c0, _c1, _c2, hs0] at ek0 hrel_t2 ⊢
      ring_nf at ek0 hrel_t2 ⊢; linarith only [ek0, hrel_t2]
    · have hr0 : D - C = 0 := by omega
      rw [hr0, Nat.cast_zero, zero_mul, zero_add] at hrel_t2
      have hmul : (((A - B) + (B + D) : ℕ) : ℤ) * g 0 = ((B + D : ℕ) : ℤ) * g 1 := by
        push_cast at hrel_t2 ⊢; simp only [hs0]; ring_nf at hrel_t2 ⊢; linarith only [hrel_t2]
      obtain ⟨t, ht1, _⟩ := cLo_cHi_dvd_of_mul_eq hS 0 hmul
      have hclo_pos : (0 : ℤ) < cLo6 g 0 := by
        have : 0 < cHi6 g 0 := cHi_pos (k := 3) hS 0; have : cHi6 g 0 < cLo6 g 0 := cHi_lt_cLo (k := 3) hS 0; omega
      have ht_pos : 1 ≤ t := by
        have : (0 : ℤ) < t * cLo6 g 0 := by omega
        nlinarith only [this, hclo_pos]
      have hak_lt : (ak : ℤ) < cLo6 g 0 := by exact_mod_cast hrk0.1
      have hle2 : (((A - B) + (B + D) : ℕ) : ℤ) ≤ ak := by exact_mod_cast (show (A - B) + (B + D) ≤ ak by omega)
      have hmono : (cLo6 g 0 : ℤ) ≤ t * cLo6 g 0 := le_mul_of_one_le_left (le_of_lt hclo_pos) ht_pos
      linarith only [ht1, hle2, hmono, hak_lt]
  · -- Type 3 (mirror)
    rintro ⟨hAB, hCD⟩
    refine ⟨hD_gt_bj hCD, fun hl cl dl hhl hrl2 hcicl => ?_⟩
    by_contra hle
    have hBD_le : B + D ≤ cl - (C - D) := by omega
    have hq_pos : 1 ≤ C - D := by omega
    have hnc_l := (B0145_spec hS hhl).2.2.2.2.2.2.2
    obtain ⟨hcl1, hdl1⟩ := (B0145_rep_pos hS hhl).2 cl dl hrl2
    have el2 : (cl : ℤ) * g 4 + dl * g 5 = hl := by exact_mod_cast hrl2.2.2
    have hrel_t3 : ((C - D : ℕ) : ℤ) * g 4 = ((B - A : ℕ) : ℤ) * g 0 + ((B + D : ℕ) : ℤ) * δ := by
      have _c1 : ((C - D : ℕ) : ℤ) = (C : ℤ) - D := by omega
      have _c2 : ((B - A : ℕ) : ℤ) = (B : ℤ) - A := by omega
      push_cast; rw [_c1, _c2]; linarith only [hdiff_master]
    by_cases hr : 1 ≤ B - A
    · apply hnc_l 0 (by decide) 5 (by decide)
      refine ⟨(B - A - 1) * g 0 + (cl - (C - D) - (B + D)) * g 4 + (dl + (B + D) - 1) * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using
          linComb_mem hS (B - A - 1) 0 0 0 (cl - (C - D) - (B + D)) (dl + (B + D) - 1), ?_⟩
      have _c0 : ((cl - (C - D) - (B + D) : ℕ) : ℤ) = (cl : ℤ) - (C - D : ℕ) - (B + D : ℕ) := by omega
      have _c1 : ((dl + (B + D) - 1 : ℕ) : ℤ) = (dl : ℤ) + (B + D : ℕ) - 1 := by omega
      have _c2 : ((B - A - 1 : ℕ) : ℤ) = ((B - A : ℕ) : ℤ) - 1 := by omega
      push_cast; simp only [_c0, _c1, _c2, hs2] at el2 hrel_t3 ⊢
      ring_nf at el2 hrel_t3 ⊢; linarith only [el2, hrel_t3]
    · have hr0 : B - A = 0 := by omega
      rw [hr0, Nat.cast_zero, zero_mul, zero_add] at hrel_t3
      have hmul : (((C - D) + (B + D) : ℕ) : ℤ) * g 4 = ((B + D : ℕ) : ℤ) * g 5 := by
        push_cast at hrel_t3 ⊢; simp only [hs2]; ring_nf at hrel_t3 ⊢; linarith only [hrel_t3]
      obtain ⟨t, ht1, _⟩ := cLo_cHi_dvd_of_mul_eq hS 2 hmul
      have hclo_pos : (0 : ℤ) < cLo6 g 2 := by
        have : 0 < cHi6 g 2 := cHi_pos (k := 3) hS 2; have : cHi6 g 2 < cLo6 g 2 := cHi_lt_cLo (k := 3) hS 2; omega
      have ht_pos : 1 ≤ t := by
        have : (0 : ℤ) < t * cLo6 g 2 := by omega
        nlinarith only [this, hclo_pos]
      have hcl_lt : (cl : ℤ) < cLo6 g 2 := by exact_mod_cast hrl2.1
      have hle2 : (((C - D) + (B + D) : ℕ) : ℤ) ≤ cl := by exact_mod_cast (show (C - D) + (B + D) ≤ cl by omega)
      have hmono : (cLo6 g 2 : ℤ) ≤ t * cLo6 g 2 := le_mul_of_one_le_left (le_of_lt hclo_pos) ht_pos
      linarith only [ht1, hle2, hmono, hcl_lt]
  · rintro ⟨hAB, hCD⟩
    have hg0 : (0 : ℤ) < g 0 := by exact_mod_cast hS.gen_pos 0
    have hg4 : (0 : ℤ) < g 4 := by exact_mod_cast hS.gen_pos 4
    have hδ : (0 : ℤ) < δ := by exact_mod_cast hS.hδ
    have hL1 : ((A : ℤ) - B) * g 0 ≤ 0 := by nlinarith only [hAB, hg0]
    have hL2 : ((C : ℤ) - D) * g 4 ≤ 0 := by nlinarith only [hCD, hg4]
    have hR : (0 : ℤ) < ((B : ℤ) + D) * δ := by
      have : (0 : ℤ) < (B : ℤ) + D := by omega
      nlinarith only [this, hδ]
    linarith only [hdiff_master, hL1, hL2, hR]

/-- No 4-element pairwise opposite-orientation set exists in `B0145 g`. -/
private theorem no_opp4 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ)
    {h1 h2 h3 h4 a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 a4 b4 c4 d4 : ℕ}
    (hh1 : h1 ∈ B0145 g) (hh2 : h2 ∈ B0145 g) (hh3 : h3 ∈ B0145 g) (hh4 : h4 ∈ B0145 g)
    (r10 : IsUnwrappedRep6 g 0 h1 a1 b1) (r12 : IsUnwrappedRep6 g 2 h1 c1 d1)
    (r20 : IsUnwrappedRep6 g 0 h2 a2 b2) (r22 : IsUnwrappedRep6 g 2 h2 c2 d2)
    (r30 : IsUnwrappedRep6 g 0 h3 a3 b3) (r32 : IsUnwrappedRep6 g 2 h3 c3 d3)
    (r40 : IsUnwrappedRep6 g 0 h4 a4 b4) (r42 : IsUnwrappedRep6 g 2 h4 c4 d4)
    (ha12 : a1 < a2) (ha23 : a2 < a3) (ha34 : a3 < a4)
    (hb12 : b2 < b1) (hb23 : b3 < b2) (hb34 : b4 < b3)
    (hc12 : c2 < c1) (hc23 : c3 < c2) (hc34 : c4 < c3)
    (hd12 : d1 < d2) (hd23 : d2 < d3) (hd34 : d3 < d4) : False := by
  -- Helper: on any opposite triple `(x, y, z)`, `(x, y)` must be Type 2 and `(y, z)` must be Type 3!
  have htriple : ∀ {x y z ax bx cx dx ay by_ cy dy az bz cz dz : ℕ},
      x ∈ B0145 g → y ∈ B0145 g → z ∈ B0145 g →
      IsUnwrappedRep6 g 0 x ax bx → IsUnwrappedRep6 g 2 x cx dx →
      IsUnwrappedRep6 g 0 y ay by_ → IsUnwrappedRep6 g 2 y cy dy →
      IsUnwrappedRep6 g 0 z az bz → IsUnwrappedRep6 g 2 z cz dz →
      ax < ay → ay < az → by_ < bx → bz < by_ → cy < cx → cz < cy → dx < dy → dy < dz →
      (bx - by_ < ay - ax ∧ cx - cy ≤ dy - dx) ∧ (az - ay ≤ by_ - bz ∧ dz - dy < cy - cz) := by
    intro x y z ax bx cx dx ay by_ cy dy az bz cz dz hx hy hz rx0 rx2 ry0 ry2 rz0 rz2
      haxy hayz hbxy hbyz hcxy hcyz hdxy hdyz
    have h12 := opp_pair_types hS hx hy rx0 rx2 ry0 ry2 haxy hbxy hcxy hdxy
    have h23 := opp_pair_types hS hy hz ry0 ry2 rz0 rz2 hayz hbyz hcyz hdyz
    -- Eliminate all 8 pairs other than `(Type 2, Type 3)`
    by_cases h1A : bx - by_ < ay - ax <;> by_cases h1C : dy - dx < cx - cy
    · -- (1, *)
      have ⟨_, hD12⟩ := h12.1 ⟨h1A, h1C⟩
      by_cases h2A : by_ - bz < az - ay <;> by_cases h2C : dz - dy < cy - cz
      · have ⟨hB23, _⟩ := h23.1 ⟨h2A, h2C⟩; omega
      · have ⟨hB23, _⟩ := h23.2.1 ⟨h2A, by omega⟩; omega
      · have ⟨_, hB23_l⟩ := h23.2.2.1 ⟨by omega, h2C⟩
        have := hB23_l x cx dx hx rx2 hcxy; omega
      · exact (h23.2.2.2 ⟨by omega, by omega⟩).elim
    · -- (2, *)
      have ⟨_, hD12_k⟩ := h12.2.1 ⟨h1A, by omega⟩
      have hD12_gt := hD12_k z az bz hz rz0 hayz
      by_cases h2A : by_ - bz < az - ay <;> by_cases h2C : dz - dy < cy - cz
      · have ⟨hB23, _⟩ := h23.1 ⟨h2A, h2C⟩; omega
      · have ⟨hB23, _⟩ := h23.2.1 ⟨h2A, by omega⟩; omega
      · exact ⟨⟨h1A, by omega⟩, ⟨by omega, h2C⟩⟩
      · exact (h23.2.2.2 ⟨by omega, by omega⟩).elim
    · -- (3, *)
      have ⟨hD12, _⟩ := h12.2.2.1 ⟨by omega, h1C⟩
      by_cases h2A : by_ - bz < az - ay <;> by_cases h2C : dz - dy < cy - cz
      · have ⟨hB23, _⟩ := h23.1 ⟨h2A, h2C⟩; omega
      · have ⟨hB23, _⟩ := h23.2.1 ⟨h2A, by omega⟩; omega
      · have ⟨_, hB23_l⟩ := h23.2.2.1 ⟨by omega, h2C⟩
        have := hB23_l x cx dx hx rx2 hcxy; omega
      · exact (h23.2.2.2 ⟨by omega, by omega⟩).elim
    · exact (h12.2.2.2 ⟨by omega, by omega⟩).elim
  have h123 := htriple hh1 hh2 hh3 r10 r12 r20 r22 r30 r32 ha12 ha23 hb12 hb23 hc12 hc23 hd12 hd23
  have h234 := htriple hh2 hh3 hh4 r20 r22 r30 r32 r40 r42 ha23 ha34 hb23 hb34 hc23 hc34 hd23 hd34
  omega

/-- Every `h ∈ B0145 g` belongs to `bettiFinset g hS.hasConductor` (hence `B0145 g` is finite). -/
theorem B0145_finite {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) : (B0145 g).Finite := by
  have hc : HasConductor (AddSubmonoid.closure (Set.range g)) := by
    rw [hS.generates]; exact hS.hasConductor
  have hsub : B0145 g ⊆ (bettiFinset g hc : Set ℕ) := by
    intro h hh
    simp only [Finset.mem_coe, mem_bettiFinset_iff hS.gen_pos]
    have hcard : (compPartition g h).card = compCount g h := compPartition_card_eq_compCount g h
    rw [show compPartition g h = {matchedPair 0, matchedPair 2} from hh] at hcard
    have h2 : ({matchedPair 0, matchedPair 2} : Finset (Finset (Fin 6))).card = 2 := by decide
    have hpos : 0 < h := by
      obtain ⟨n, _, hn⟩ := (B0145_spec hS hh).2.1
      have := hS.gen_pos 0; omega
    exact ⟨hpos, by omega⟩
  exact (bettiFinset g hc).finite_toSet.subset hsub

theorem lemma_4_2_opp3_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
    (∀ T : Finset ℕ, (∀ h ∈ T, h ∈ B0145 g) →
      (∀ h₁ ∈ T, ∀ h₂ ∈ T, h₁ ≠ h₂ →
        ∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ,
          IsUnwrappedRep6 g 0 h₁ a₁ b₁ → IsUnwrappedRep6 g 2 h₁ c₁ d₁ →
          IsUnwrappedRep6 g 0 h₂ a₂ b₂ → IsUnwrappedRep6 g 2 h₂ c₂ d₂ →
          (a₁ < a₂ ∧ c₂ < c₁) ∨ (a₂ < a₁ ∧ c₁ < c₂)) →
      T.card ≤ 3) ∧
    (∃ (m : ℕ) (Cs : Fin m → Set ℕ), m ≤ 3 ∧
      (∀ t, IsSameOrientChain g δ 0 2 (Cs t)) ∧
      (∀ t, ∃ r₀, Cs t ⊆ stepLine δ r₀) ∧
      (∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (Cs t₁) (Cs t₂)) ∧
      (∀ h, h ∈ B0145 g ↔ ∃ t, h ∈ Cs t)) := by
  classical
  -- Choose canonical unwrapped reps `(a h, b h, c h, d h)` on `B0145 g`
  let aF (h : ℕ) : ℕ := if hh : h ∈ B0145 g then ((B0145_reps hS hh).1).choose else 0
  let bF (h : ℕ) : ℕ := if hh : h ∈ B0145 g then ((B0145_reps hS hh).1).choose_spec.choose else 0
  let cF (h : ℕ) : ℕ := if hh : h ∈ B0145 g then ((B0145_reps hS hh).2).choose else 0
  let dF (h : ℕ) : ℕ := if hh : h ∈ B0145 g then ((B0145_reps hS hh).2).choose_spec.choose else 0
  have ha_rep {h : ℕ} (hh : h ∈ B0145 g) : IsUnwrappedRep6 g 0 h (aF h) (bF h) := by
    simp only [aF, bF, dif_pos hh]; exact ((B0145_reps hS hh).1).choose_spec.choose_spec.1
  have hc_rep {h : ℕ} (hh : h ∈ B0145 g) : IsUnwrappedRep6 g 2 h (cF h) (dF h) := by
    simp only [cF, dF, dif_pos hh]; exact ((B0145_reps hS hh).2).choose_spec.choose_spec.1
  -- Part 1: every pairwise opposite-orientation `T ⊆ B0145 g` has `T.card ≤ 3`
  have hpart1 : ∀ T : Finset ℕ, (∀ h ∈ T, h ∈ B0145 g) →
      (∀ h₁ ∈ T, ∀ h₂ ∈ T, h₁ ≠ h₂ →
        ∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ,
          IsUnwrappedRep6 g 0 h₁ a₁ b₁ → IsUnwrappedRep6 g 2 h₁ c₁ d₁ →
          IsUnwrappedRep6 g 0 h₂ a₂ b₂ → IsUnwrappedRep6 g 2 h₂ c₂ d₂ →
          (a₁ < a₂ ∧ c₂ < c₁) ∨ (a₂ < a₁ ∧ c₁ < c₂)) →
      T.card ≤ 3 := by
    intro T hT hT_opp
    by_contra hgt
    have hT4 : 4 ≤ T.card := by omega
    -- Pick 4 elements of `T` sorted by `aF`
    have hmin_a : ∀ (U : Finset ℕ), U.Nonempty → ∃ u ∈ U, ∀ v ∈ U, aF u ≤ aF v :=
      fun U hU => U.exists_min_image aF hU
    obtain ⟨x1, hx1, hmin1⟩ := hmin_a T (Finset.card_pos.mp (by omega))
    let T1 := T.erase x1
    have hT1c : 3 ≤ T1.card := by rw [Finset.card_erase_of_mem hx1]; omega
    obtain ⟨x2, hx2, hmin2⟩ := hmin_a T1 (Finset.card_pos.mp (by omega))
    let T2 := T1.erase x2
    have hT2c : 2 ≤ T2.card := by rw [Finset.card_erase_of_mem hx2]; omega
    obtain ⟨x3, hx3, hmin3⟩ := hmin_a T2 (Finset.card_pos.mp (by omega))
    let T3 := T2.erase x3
    have hT3c : 1 ≤ T3.card := by rw [Finset.card_erase_of_mem hx3]; omega
    obtain ⟨x4, hx4⟩ := Finset.card_pos.mp (by omega : 0 < T3.card)
    have hx2T : x2 ∈ T := Finset.mem_of_mem_erase hx2
    have hx3T1 : x3 ∈ T1 := Finset.mem_of_mem_erase hx3
    have hx3T : x3 ∈ T := Finset.mem_of_mem_erase hx3T1
    have hx4T2 : x4 ∈ T2 := Finset.mem_of_mem_erase hx4
    have hx4T1 : x4 ∈ T1 := Finset.mem_of_mem_erase hx4T2
    have hx4T : x4 ∈ T := Finset.mem_of_mem_erase hx4T1
    have hne12 : x1 ≠ x2 := (Finset.mem_erase.mp hx2).1.symm
    have hne23 : x2 ≠ x3 := (Finset.mem_erase.mp hx3).1.symm
    have hne34 : x3 ≠ x4 := (Finset.mem_erase.mp hx4).1.symm
    have hopp12 := hT_opp x1 hx1 x2 hx2T hne12 _ _ _ _ _ _ _ _ (ha_rep (hT x1 hx1)) (hc_rep (hT x1 hx1)) (ha_rep (hT x2 hx2T)) (hc_rep (hT x2 hx2T))
    have hopp23 := hT_opp x2 hx2T x3 hx3T hne23 _ _ _ _ _ _ _ _ (ha_rep (hT x2 hx2T)) (hc_rep (hT x2 hx2T)) (ha_rep (hT x3 hx3T)) (hc_rep (hT x3 hx3T))
    have hopp34 := hT_opp x3 hx3T x4 hx4T hne34 _ _ _ _ _ _ _ _ (ha_rep (hT x3 hx3T)) (hc_rep (hT x3 hx3T)) (ha_rep (hT x4 hx4T)) (hc_rep (hT x4 hx4T))
    have hanti12 := B0145_pair_antichain hS (hT x1 hx1) (hT x2 hx2T) hne12 (ha_rep (hT x1 hx1)) (hc_rep (hT x1 hx1)) (ha_rep (hT x2 hx2T)) (hc_rep (hT x2 hx2T))
    have hanti23 := B0145_pair_antichain hS (hT x2 hx2T) (hT x3 hx3T) hne23 (ha_rep (hT x2 hx2T)) (hc_rep (hT x2 hx2T)) (ha_rep (hT x3 hx3T)) (hc_rep (hT x3 hx3T))
    have hanti34 := B0145_pair_antichain hS (hT x3 hx3T) (hT x4 hx4T) hne34 (ha_rep (hT x3 hx3T)) (hc_rep (hT x3 hx3T)) (ha_rep (hT x4 hx4T)) (hc_rep (hT x4 hx4T))
    have ha12_le := hmin1 x2 hx2T
    have ha23_le := hmin2 x3 hx3T1
    have ha34_le := hmin3 x4 hx4T2
    exact no_opp4 hS (hT x1 hx1) (hT x2 hx2T) (hT x3 hx3T) (hT x4 hx4T)
      (ha_rep (hT x1 hx1)) (hc_rep (hT x1 hx1))
      (ha_rep (hT x2 hx2T)) (hc_rep (hT x2 hx2T))
      (ha_rep (hT x3 hx3T)) (hc_rep (hT x3 hx3T))
      (ha_rep (hT x4 hx4T)) (hc_rep (hT x4 hx4T))
      (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  refine ⟨hpart1, ?_⟩
  -- Part 2: Dilworth on the finite poset of maximal contiguous walks in `B0145 g`
  -- Step 2a: Every `h ∈ B0145 g` lies in a unique maximal contiguous walk `(h₁, K)`
  have hBfin := B0145_finite hS
  let Bfin : Finset ℕ := hBfin.toFinset
  have hmemB (h : ℕ) : h ∈ Bfin ↔ h ∈ B0145 g := hBfin.mem_toFinset
  -- Helper: maximal walk starts `Starts := Bfin.filter (fun h₁ => ∀ h₀, h₀ + δ = h₁ → h₀ ∉ B0145 g)`
  let Starts : Finset ℕ := Bfin.filter (fun h₁ => ∀ h₀ : ℕ, h₀ + δ = h₁ → h₀ ∉ B0145 g)
  -- For any `h ∈ B0145 g`, descend by `δ` to its unique walk start `wStart h ∈ Starts`
  have hstart_ex : ∀ h ∈ B0145 g, ∃ h₁ K : ℕ, IsMaximalWalk (B0145 g) δ h₁ K ∧ ∃ r < K, h = h₁ + r * δ := by
    intro h hh
    -- Descend to smallest `h₁` such that `h = h₁ + r * δ` and all intermediate points are in `B0145 g`
    have hdesc : ∀ n : ℕ, n ∈ B0145 g → ∃ h₁ r : ℕ, h₁ + r * δ = n ∧
        (∀ t ≤ r, h₁ + t * δ ∈ B0145 g) ∧ (∀ h₀, h₀ + δ = h₁ → h₀ ∉ B0145 g) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        by_cases hprev : ∃ h₀ : ℕ, h₀ + δ = n ∧ h₀ ∈ B0145 g
        · obtain ⟨h₀, hh0_eq, hh0_mem⟩ := hprev
          have hlt : h₀ < n := by have := hS.hδ; omega
          obtain ⟨h₁, r, hr_eq, hr_all, hr_min⟩ := ih h₀ hlt hh0_mem
          refine ⟨h₁, r + 1, ?_, ?_, hr_min⟩
          · have : (r + 1) * δ = r * δ + δ := by ring
            omega
          · intro t ht
            by_cases ht' : t ≤ r
            · exact hr_all t ht'
            · have hteq : t = r + 1 := by omega
              subst hteq
              have : (r + 1) * δ = r * δ + δ := by ring
              have : h₁ + (r + 1) * δ = n := by omega
              rwa [this]
        · push Not at hprev
          refine ⟨n, 0, by simp, fun t ht => ?_, hprev⟩
          have ht0 : t = 0 := by omega
          subst ht0; simpa using hn
    obtain ⟨h₁, r₀, hr0_eq, hr0_all, hmin⟩ := hdesc h hh
    -- Ascend from `h₁` to find first `K ≥ 1` with `h₁ + K * δ ∉ B0145 g` (exists since `B0145 g` is finite!)
    have hnot_all : ∃ k : ℕ, 1 ≤ k ∧ h₁ + k * δ ∉ B0145 g := by
      by_contra hall; push Not at hall
      have hinj : Function.Injective (fun k : ℕ => h₁ + (k + 1) * δ) := fun k1 k2 heq => by
        have hδ := hS.hδ
        simp only at heq
        have : (k1 + 1) * δ = (k2 + 1) * δ := by omega
        have := Nat.eq_of_mul_eq_mul_right hδ this; omega
      have hinf : (Set.range (fun k : ℕ => h₁ + (k + 1) * δ)).Infinite := Set.infinite_range_of_injective hinj
      exact hinf (hBfin.subset (by rintro _ ⟨k, rfl⟩; exact hall (k + 1) (by omega)))
    set K := Nat.find hnot_all
    have hK_spec := Nat.find_spec hnot_all
    have hK_walk : IsMaximalWalk (B0145 g) δ h₁ K := by
      refine ⟨⟨hK_spec.1, fun t ht => ?_⟩, hmin, hK_spec.2⟩
      by_cases ht0 : t = 0
      · subst ht0; simpa using hr0_all 0 (Nat.zero_le _)
      · by_contra hnot
        exact Nat.find_min hnot_all ht ⟨by omega, hnot⟩
    have hr0_lt : r₀ < K := by
      by_contra hge
      exact hK_spec.2 (hr0_all K (by omega))
    exact ⟨h₁, K, hK_walk, r₀, hr0_lt, hr0_eq.symm⟩
  -- Uniqueness of maximal walk containing `h`
  have hwalk_uniq : ∀ {h h₁ K₁ h₂ K₂ r₁ r₂ : ℕ},
      IsMaximalWalk (B0145 g) δ h₁ K₁ → IsMaximalWalk (B0145 g) δ h₂ K₂ →
      r₁ < K₁ → r₂ < K₂ → h = h₁ + r₁ * δ → h = h₂ + r₂ * δ → h₁ = h₂ ∧ K₁ = K₂ := by
    intro h h₁ K₁ h₂ K₂ r₁ r₂ hw1 hw2 hr1 hr2 he1 he2
    have hh12 : h₁ = h₂ := by
      by_contra hne
      wlog hlt : h₁ < h₂ generalizing h₁ K₁ h₂ K₂ r₁ r₂
      · exact this hw2 hw1 hr2 hr1 he2 he1 (Ne.symm hne) (by omega)
      have hdiff : (r₁ - r₂) * δ = h₂ - h₁ := by
        have h1 : h₁ + r₁ * δ = h₂ + r₂ * δ := he1.symm.trans he2
        have hr_ge : r₂ < r₁ := by
          by_contra hle; have : r₁ * δ ≤ r₂ * δ := Nat.mul_le_mul_right _ (by omega); omega
        have hsub : r₁ * δ = r₂ * δ + (r₁ - r₂) * δ := by
          have : r₁ = r₂ + (r₁ - r₂) := by omega
          conv_lhs => rw [this, add_mul]
        omega
      have hr_ge : 1 ≤ r₁ - r₂ := by
        by_contra hz; have : r₁ - r₂ = 0 := by omega
        rw [this, zero_mul] at hdiff; omega
      have hprev_in : h₁ + (r₁ - r₂ - 1) * δ ∈ B0145 g := hw1.1.2 (r₁ - r₂ - 1) (by omega)
      have hprev_step : h₁ + (r₁ - r₂ - 1) * δ + δ = h₂ := by
        have : (r₁ - r₂ - 1) * δ + δ = (r₁ - r₂) * δ := by
          have : r₁ - r₂ = (r₁ - r₂ - 1) + 1 := by omega
          conv_rhs => rw [this, add_mul, one_mul]
        omega
      exact hw2.2.1 _ hprev_step hprev_in
    subst hh12
    refine ⟨rfl, ?_⟩
    by_contra hKne
    rcases Nat.lt_or_gt_of_ne hKne with hlt | hgt
    · exact hw1.2.2 (hw2.1.2 K₁ hlt)
    · exact hw2.2.2 (hw1.1.2 K₂ hgt)
  -- Linear shift along any contiguous walk in `B0145 g`: `a` decreases by `r`, `c` decreases by `r`
  have hwalk_shift_ac : ∀ {h₁ K r : ℕ}, IsContiguousWalk (B0145 g) δ h₁ K → r < K →
      aF (h₁ + r * δ) + r = aF h₁ ∧ cF (h₁ + r * δ) + r = cF h₁ := by
    intro h₁ K r hw hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hih := ih (by omega)
      have hprev := hw.2 r (by omega)
      have hcurr := hw.2 (r + 1) hr
      have hr0 := ha_rep hprev; have hr2 := hc_rep hprev
      have hr0' := ha_rep hcurr; have hr2' := hc_rep hcurr
      obtain ⟨ha1, _⟩ := (B0145_rep_pos hS hprev).1 _ _ hr0
      obtain ⟨hc1, _⟩ := (B0145_rep_pos hS hprev).2 _ _ hr2
      obtain ⟨_, hv0, _, hv4, _, hno2, hno3, hnc⟩ := B0145_spec hS hcurr
      have hs0 : g 1 = g 0 + δ := hS.step 0
      have hs2 : g 5 = g 4 + δ := hS.step 2
      have hst0 : (aF (h₁ + r * δ) - 1) * g 0 + (bF (h₁ + r * δ) + 1) * g 1 = h₁ + (r + 1) * δ := by
        have e0 : aF (h₁ + r * δ) * g 0 + bF (h₁ + r * δ) * g 1 = h₁ + r * δ := hr0.2.2
        have : aF (h₁ + r * δ) * g 0 = (aF (h₁ + r * δ) - 1) * g 0 + g 0 := by
          have : aF (h₁ + r * δ) = (aF (h₁ + r * δ) - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        linarith only [e0, this, hs0]
      have hnc0 : ∀ u ∈ matchedPairK (k := 3) 0, ∀ v : Fin 6, v ∉ matchedPairK (k := 3) 0 →
          ¬ IntMem H (((h₁ + (r + 1) * δ : ℕ) : ℤ) - g u - g v) := by
        intro u hu v hv hm
        have hvc : v = 2 ∨ v = 3 ∨ v ∈ matchedPair 2 := by fin_cases v <;> simp [matchedPair, matchedPairK] at hv ⊢
        rcases hvc with rfl | rfl | hv2
        · apply hno2; obtain ⟨m, hmH, hmeq⟩ := hm; exact ⟨m + g u, H.add_mem hmH (hS.gen_mem u), by omega⟩
        · apply hno3; obtain ⟨m, hmH, hmeq⟩ := hm; exact ⟨m + g u, H.add_mem hmH (hS.gen_mem u), by omega⟩
        · exact hnc u hu v hv2 hm
      have hnw0 := nowrap_pair_int hS 0 hnc0 ⟨4, by decide, hv4⟩ _ _ hst0
      have u0 := unwrapped_unique (k := 3) hS 0 hr0' ⟨hnw0.1, hnw0.2, hst0⟩
      have hst2 : (cF (h₁ + r * δ) - 1) * g 4 + (dF (h₁ + r * δ) + 1) * g 5 = h₁ + (r + 1) * δ := by
        have e2 : cF (h₁ + r * δ) * g 4 + dF (h₁ + r * δ) * g 5 = h₁ + r * δ := hr2.2.2
        have : cF (h₁ + r * δ) * g 4 = (cF (h₁ + r * δ) - 1) * g 4 + g 4 := by
          have : cF (h₁ + r * δ) = (cF (h₁ + r * δ) - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        linarith only [e2, this, hs2]
      have hnc2 : ∀ u ∈ matchedPairK (k := 3) 2, ∀ v : Fin 6, v ∉ matchedPairK (k := 3) 2 →
          ¬ IntMem H (((h₁ + (r + 1) * δ : ℕ) : ℤ) - g u - g v) := by
        intro u hu v hv hm
        have hvc : v = 2 ∨ v = 3 ∨ v ∈ matchedPair 0 := by fin_cases v <;> simp [matchedPair, matchedPairK] at hv ⊢
        rcases hvc with rfl | rfl | hv0'
        · apply hno2; obtain ⟨m, hmH, hmeq⟩ := hm; exact ⟨m + g u, H.add_mem hmH (hS.gen_mem u), by omega⟩
        · apply hno3; obtain ⟨m, hmH, hmeq⟩ := hm; exact ⟨m + g u, H.add_mem hmH (hS.gen_mem u), by omega⟩
        · apply hnc v hv0' u hu; convert hm using 1; ring
      have hnw2 := nowrap_pair_int hS 2 hnc2 ⟨0, by decide, hv0⟩ _ _ hst2
      have u2 := unwrapped_unique (k := 3) hS 2 hr2' ⟨hnw2.1, hnw2.2, hst2⟩
      omega
  -- Define strict partial order on `Starts`: `lt h₁ h₂ ↔ aF h₂ < aF h₁ ∧ cF h₂ < cF h₁`
  let ltS (h₁ h₂ : ℕ) : Prop := aF h₂ < aF h₁ ∧ cF h₂ < cF h₁
  have hltS_irr : ∀ x, ¬ ltS x x := fun x h => by omega
  have hltS_trans : ∀ x y z, ltS x y → ltS y z → ltS x z := fun x y z h1 h2 => ⟨by omega, by omega⟩
  -- Width of `(Starts, ltS)` is `≤ 3`!
  have hStarts_width : ∀ A ⊆ Starts, (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ ltS x y) → A.card ≤ 3 := by
    intro A hA hA_anti
    apply hpart1 A (fun x hx => (hmemB x).mp (Finset.mem_filter.mp (hA hx)).1)
    intro h₁ hh1 h₂ hh2 hne a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ hr10 hr12 hr20 hr22
    have h1B := (hmemB h₁).mp (Finset.mem_filter.mp (hA hh1)).1
    have h2B := (hmemB h₂).mp (Finset.mem_filter.mp (hA hh2)).1
    have u10 := unwrapped_unique (k := 3) hS 0 hr10 (ha_rep h1B)
    have u12 := unwrapped_unique (k := 3) hS 2 hr12 (hc_rep h1B)
    have u20 := unwrapped_unique (k := 3) hS 0 hr20 (ha_rep h2B)
    have u22 := unwrapped_unique (k := 3) hS 2 hr22 (hc_rep h2B)
    have hanti := B0145_pair_antichain hS h1B h2B hne hr10 hr12 hr20 hr22
    have hnot1 := hA_anti h₁ hh1 h₂ hh2 hne
    have hnot2 := hA_anti h₂ hh2 h₁ hh1 hne.symm
    dsimp [ltS] at hnot1 hnot2
    omega
  -- Apply Dilworth to `(Starts, ltS)`!
  obtain ⟨m, Ws, hm3, hWs_chain, hWs_disj, hWs_cov⟩ :=
    dilworth_finset ltS hltS_irr hltS_trans 3 Starts hStarts_width
  -- Expand each start-chain `Ws t` into a full walk-chain `Cs t` of whole maximal walks
  let Cs (t : Fin m) : Set ℕ :=
    {h : ℕ | ∃ h₁ ∈ Ws t, ∃ K : ℕ, IsMaximalWalk (B0145 g) δ h₁ K ∧ ∃ r < K, h = h₁ + r * δ}
  -- Helper: convexity of maximal walks under `ltS`!
  -- If `h₁, h₂ ∈ Starts` have `ltS h₁ h₂`, then `h₂ = h₁ + m δ` with `K₁ < m`,
  -- so EVERY `x = h₁ + r₁ δ` (`r₁ < K₁`) and `y = h₂ + r₂ δ` (`r₂ < K₂`) have `ltS x y` (hence `SameOrient`)!
  have hconvex : ∀ {h₁ K₁ h₂ K₂ r₁ r₂ : ℕ},
      IsMaximalWalk (B0145 g) δ h₁ K₁ → IsMaximalWalk (B0145 g) δ h₂ K₂ →
      ltS h₁ h₂ → r₁ < K₁ → r₂ < K₂ →
      let x := h₁ + r₁ * δ; let y := h₂ + r₂ * δ
      aF y < aF x ∧ cF y < cF x ∧ y % δ = x % δ := by
    intro h₁ K₁ h₂ K₂ r₁ r₂ hw1 hw2 hlt hr1 hr2
    have hh1B : h₁ ∈ B0145 g := by simpa using hw1.1.2 0 hw1.1.1
    have hh2B : h₂ ∈ B0145 g := by simpa using hw2.1.2 0 hw2.1.1
    have hne12 : h₁ ≠ h₂ := fun heq => hltS_irr h₁ (heq ▸ hlt)
    have hanti := B0145_pair_antichain hS hh1B hh2B hne12 (ha_rep hh1B) (hc_rep hh1B) (ha_rep hh2B) (hc_rep hh2B)
    have hwl := lemma_4_1_walklock_proved hS hh1B hh2B (ha_rep hh1B) (hc_rep hh1B) (ha_rep hh2B) (hc_rep hh2B)
      hlt.1 (by omega) hlt.2 (by omega)
    set gap := aF h₁ - aF h₂
    have hgap_ge : K₁ < gap := by
      by_contra hle
      have hK1_le : gap ≤ K₁ := by omega
      by_cases heq : gap = K₁
      · exact hw1.2.2 (by rw [← heq, ← hwl.1]; exact hh2B)
      · have hlt' : gap < K₁ := by omega
        have := hwalk_uniq (h := h₂) hw1 hw2 hlt' hw2.1.1 hwl.1 (show h₂ = h₂ + 0 * δ by simp)
        exact hne12 this.1
    have hsh1 := hwalk_shift_ac hw1.1 hr1
    have hsh2 := hwalk_shift_ac hw2.1 hr2
    refine ⟨by omega, by omega, ?_⟩
    have hy_eq : h₂ + r₂ * δ = h₁ + (gap + r₂) * δ := by
      rw [hwl.1]; ring
    rw [hy_eq, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
  refine ⟨m, Cs, hm3, ?_, ?_, ?_, ?_⟩
  · -- Each `Cs t` is `IsSameOrientChain g δ 0 2 (Cs t)`
    intro t
    refine ⟨?_, ?_, ?_⟩
    · rintro h ⟨h₁, _, K, hw, r, hr, rfl⟩; exact hw.1.2 r hr
    · rintro x ⟨h₁, hh1W, K₁, hw1, r₁, hr1, rfl⟩ y ⟨h₂, hh2W, K₂, hw2, r₂, hr2, rfl⟩
      by_cases hxy : h₁ + r₁ * δ = h₂ + r₂ * δ
      · exact Or.inl hxy
      · right
        intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ hr10 hr12 hr20 hr22
        have hxB := hw1.1.2 r₁ hr1; have hyB := hw2.1.2 r₂ hr2
        have u10 := unwrapped_unique (k := 3) hS 0 hr10 (ha_rep hxB)
        have u12 := unwrapped_unique (k := 3) hS 2 hr12 (hc_rep hxB)
        have u20 := unwrapped_unique (k := 3) hS 0 hr20 (ha_rep hyB)
        have u22 := unwrapped_unique (k := 3) hS 2 hr22 (hc_rep hyB)
        rcases hWs_chain t h₁ hh1W h₂ hh2W with rfl | hlt | hlt
        · have hsh1 := hwalk_shift_ac hw1.1 hr1
          have hsh2 := hwalk_shift_ac hw2.1 hr2
          have hrne : r₁ ≠ r₂ := fun heq => hxy (by rw [heq])
          rcases Nat.lt_or_gt_of_ne hrne with hlt' | hgt'
          · right; omega
          · left; omega
        · have hcv := hconvex hw1 hw2 hlt hr1 hr2
          right; omega
        · have hcv := hconvex hw2 hw1 hlt hr2 hr1
          left; omega
    · intro h₁ K hw ⟨r₀, hr₀, hmem⟩ r hr
      obtain ⟨h₂, hh2W, K₂, hw2, r₂, hr2, heq⟩ := hmem
      obtain ⟨rfl, rfl⟩ := hwalk_uniq hw hw2 hr₀ hr2 rfl heq
      exact ⟨h₁, hh2W, K, hw, r, hr, rfl⟩
  · -- Each `Cs t` lies on a single `stepLine δ r₀`
    intro t
    by_cases hne : (Ws t).Nonempty
    · obtain ⟨h₀, hh0W⟩ := hne
      refine ⟨h₀, ?_⟩
      rintro h ⟨h₁, hh1W, K, hw, r, hr, rfl⟩
      change (h₁ + r * δ) % δ = h₀ % δ
      rw [Nat.add_mul_mod_self_right]
      rcases hWs_chain t h₀ hh0W h₁ hh1W with rfl | hlt | hlt
      · rfl
      · have hh0S := (hWs_cov h₀).mpr ⟨t, hh0W⟩
        have hh1S := (hWs_cov h₁).mpr ⟨t, hh1W⟩
        have hh0B := (hmemB h₀).mp (Finset.mem_filter.mp hh0S).1
        have hh1B := (hmemB h₁).mp (Finset.mem_filter.mp hh1S).1
        have hne01 : h₀ ≠ h₁ := fun heq => hltS_irr h₀ (heq ▸ hlt)
        have hanti := B0145_pair_antichain hS hh0B hh1B hne01 (ha_rep hh0B) (hc_rep hh0B) (ha_rep hh1B) (hc_rep hh1B)
        have hwl := lemma_4_1_walklock_proved hS hh0B hh1B (ha_rep hh0B) (hc_rep hh0B) (ha_rep hh1B) (hc_rep hh1B)
          hlt.1 (by omega) hlt.2 (by omega)
        rw [hwl.1, Nat.add_mul_mod_self_right]
      · have hh0S := (hWs_cov h₀).mpr ⟨t, hh0W⟩
        have hh1S := (hWs_cov h₁).mpr ⟨t, hh1W⟩
        have hh0B := (hmemB h₀).mp (Finset.mem_filter.mp hh0S).1
        have hh1B := (hmemB h₁).mp (Finset.mem_filter.mp hh1S).1
        have hne10 : h₁ ≠ h₀ := fun heq => hltS_irr h₁ (heq ▸ hlt)
        have hanti := B0145_pair_antichain hS hh1B hh0B hne10 (ha_rep hh1B) (hc_rep hh1B) (ha_rep hh0B) (hc_rep hh0B)
        have hwl := lemma_4_1_walklock_proved hS hh1B hh0B (ha_rep hh1B) (hc_rep hh1B) (ha_rep hh0B) (hc_rep hh0B)
          hlt.1 (by omega) hlt.2 (by omega)
        rw [hwl.1, Nat.add_mul_mod_self_right]
    · refine ⟨0, ?_⟩
      rintro h ⟨h₁, hh1W, _⟩
      exact (hne ⟨h₁, hh1W⟩).elim
  · -- Pairwise disjointness of `Cs t₁`, `Cs t₂`
    intro t₁ t₂ hne
    rw [Set.disjoint_left]
    rintro h ⟨h₁, hh1W, K₁, hw1, r₁, hr1, he1⟩ ⟨h₂, hh2W, K₂, hw2, r₂, hr2, he2⟩
    obtain ⟨rfl, rfl⟩ := hwalk_uniq hw1 hw2 hr1 hr2 he1 he2
    exact Finset.disjoint_left.mp (hWs_disj t₁ t₂ hne) hh1W hh2W
  · -- Exact coverage of `B0145 g`
    intro h
    constructor
    · intro hh
      obtain ⟨h₁, K, hw, r, hr, rfl⟩ := hstart_ex h hh
      have hh1S : h₁ ∈ Starts := Finset.mem_filter.mpr ⟨(hmemB h₁).mpr (by simpa using hw.1.2 0 hw.1.1), hw.2.1⟩
      obtain ⟨t, ht⟩ := (hWs_cov h₁).mp hh1S
      exact ⟨t, h₁, ht, K, hw, r, hr, rfl⟩
    · rintro ⟨t, h₁, _, K, hw, r, hr, rfl⟩
      exact hw.1.2 r hr

/-! ### Lemma 4.3 (No Cross-Edge Gaps and Top-A Walk Lock) and Lemma 4.4 (Bottom-A Walk Lock) -/

/-- Helper: building `h ∈ B0145 g` from vertex/edge conditions (for `lemma_4_3_gaplock` Part 2). -/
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
  have hadj01 : (GeneratorGraph.graph g h).Adj ⟨0, hf0⟩ ⟨1, hf1⟩ :=
    ⟨by simp, by rw [signedDivisorFace_pair_iff _ g h (show (0 : Fin 6) ≠ 1 by decide), hS.generates]; exact he01⟩
  have hadj45 : (GeneratorGraph.graph g h).Adj ⟨4, hf4⟩ ⟨5, hf5⟩ :=
    ⟨by simp, by rw [signedDivisorFace_pair_iff _ g h (show (4 : Fin 6) ≠ 5 by decide), hS.generates]; exact he45⟩
  have hno_adj_02 : ∀ (x y : GeneratorGraph.Vertex g h),
      x.val ∈ matchedPair 0 → y.val ∈ matchedPair 2 → ¬ (GeneratorGraph.graph g h).Adj x y := by
    intro x y hx hy hadj
    have hne : x.val ≠ y.val := fun heq => hadj.1 (Subtype.ext heq)
    have hpair := (signedDivisorFace_pair_iff _ g h hne).mp hadj.2
    have key : ∀ m : ℤ, IntMem (AddSubmonoid.closure (Set.range g)) m → IntMem H m :=
      fun m hm => by rwa [hS.generates] at hm
    exact hnc x.val hx y.val hy (key _ hpair)
  have hstay0 : ∀ (x y : GeneratorGraph.Vertex g h),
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
  have hstay2 : ∀ (x y : GeneratorGraph.Vertex g h),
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
      exact hstay0 _ _ (SimpleGraph.ConnectedComponent.exact hmk.symm) (show (0 : Fin 6) ∈ matchedPair 0 by decide)
    · intro hj; simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact ⟨hf0, rfl⟩
      · exact ⟨hf1, SimpleGraph.ConnectedComponent.sound hadj01.symm.reachable⟩
  have hC2 : compVertices g h C2 = matchedPair 2 := by
    ext j; classical simp only [compVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hj, hmk⟩
      exact hstay2 _ _ (SimpleGraph.ConnectedComponent.exact hmk.symm) (show (4 : Fin 6) ∈ matchedPair 2 by decide)
    · intro hj; simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact ⟨hf4, rfl⟩
      · exact ⟨hf5, SimpleGraph.ConnectedComponent.sound hadj45.symm.reachable⟩
  change compPartition g h = {matchedPair 0, matchedPair 2}
  ext A; rw [mem_compPartition_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨C, rfl⟩; obtain ⟨v, hv⟩ := C.exists_rep
    rcases hv_all_fn v with hvv | hvv | hvv | hvv
    · left; have : v = ⟨0, hf0⟩ := Subtype.ext hvv; rw [← hv, this]; exact hC0
    · left; have hveq : v = ⟨1, hf1⟩ := Subtype.ext hvv
      have hce : C = C0 := hv.symm.trans (by rw [hveq]; exact SimpleGraph.ConnectedComponent.sound hadj01.symm.reachable)
      rw [hce]; exact hC0
    · right; have : v = ⟨4, hf4⟩ := Subtype.ext hvv; rw [← hv, this]; exact hC2
    · right; have hveq : v = ⟨5, hf5⟩ := Subtype.ext hvv
      have hce : C = C2 := hv.symm.trans (by rw [hveq]; exact SimpleGraph.ConnectedComponent.sound hadj45.symm.reachable)
      rw [hce]; exact hC2
  · rintro (rfl | rfl)
    · exact ⟨C0, hC0⟩
    · exact ⟨C2, hC2⟩

/-- Same-orientation `h₁ < h₂` in `B0145 g` always satisfy `h₂ = h₁ + m δ` with `a₁ = a₂ + m`, `c₁ = c₂ + m`,
`b₂ = b₁ + m`, `d₂ = d₁ + m`. -/
private theorem sameOrient_lt_shift {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h₁ h₂ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ}
    (hh1 : h₁ ∈ B0145 g) (hh2 : h₂ ∈ B0145 g) (hlt : h₁ < h₂) (hso : SameOrient g 0 2 h₁ h₂)
    (hr10 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hr12 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hr20 : IsUnwrappedRep6 g 0 h₂ a₂ b₂) (hr22 : IsUnwrappedRep6 g 2 h₂ c₂ d₂) :
    a₂ < a₁ ∧ b₁ < b₂ ∧ c₂ < c₁ ∧ d₁ < d₂ ∧
    h₂ = h₁ + (a₁ - a₂) * δ ∧ a₁ - a₂ = b₂ - b₁ ∧ a₁ - a₂ = c₁ - c₂ ∧ a₁ - a₂ = d₂ - d₁ := by
  have hne : h₁ ≠ h₂ := by omega
  have hanti := B0145_pair_antichain hS hh1 hh2 hne hr10 hr12 hr20 hr22
  have hso' := (hso.resolve_left hne) a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ hr10 hr12 hr20 hr22
  rcases hso' with ⟨ha, hc⟩ | ⟨ha, hc⟩
  · have hwl := lemma_4_1_walklock_proved hS hh2 hh1 hr20 hr22 hr10 hr12 ha (by omega) hc (by omega)
    omega
  · have hwl := lemma_4_1_walklock_proved hS hh1 hh2 hr10 hr12 hr20 hr22 ha (by omega) hc (by omega)
    have hs0 : g 1 = g 0 + δ := hS.step 0
    have hs2 : g 5 = g 4 + δ := hS.step 2
    have e10 := hr10.2.2; have e20 := hr20.2.2; have e12 := hr12.2.2; have e22 := hr22.2.2
    have hδp : (0 : ℤ) < δ := by exact_mod_cast hS.hδ
    have hg1p : (0 : ℤ) < g 1 := by exact_mod_cast hS.gen_pos 1
    have hg5p : (0 : ℤ) < g 5 := by exact_mod_cast hS.gen_pos 5
    have hb_eq : a₁ - a₂ = b₂ - b₁ := by
      have h1 : (((b₂ - b₁ : ℕ) : ℤ) - ((a₁ - a₂ : ℕ) : ℤ)) * g 1 = 0 := by
        have _ca : ((a₁ - a₂ : ℕ) : ℤ) = (a₁ : ℤ) - a₂ := by omega
        have _cb : ((b₂ - b₁ : ℕ) : ℤ) = (b₂ : ℤ) - b₁ := by omega
        have h10z : (a₁ : ℤ) * g 0 + b₁ * g 1 = h₁ := by exact_mod_cast e10
        have h20z : (a₂ : ℤ) * g 0 + b₂ * g 1 = h₂ := by exact_mod_cast e20
        have hwlz : (h₂ : ℤ) = h₁ + ((a₁ - a₂ : ℕ) : ℤ) * δ := by exact_mod_cast hwl.1
        have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
        rw [_ca] at hwlz; rw [_ca, _cb]; simp only [hs0z] at h10z h20z ⊢
        ring_nf at h10z h20z hwlz ⊢; linarith only [h10z, h20z, hwlz]
      rcases mul_eq_zero.mp h1 with h0 | h0 <;> omega
    have hd_eq : a₁ - a₂ = d₂ - d₁ := by
      have h1 : (((d₂ - d₁ : ℕ) : ℤ) - ((c₁ - c₂ : ℕ) : ℤ)) * g 5 = 0 := by
        have _cc : ((c₁ - c₂ : ℕ) : ℤ) = (c₁ : ℤ) - c₂ := by omega
        have _cd : ((d₂ - d₁ : ℕ) : ℤ) = (d₂ : ℤ) - d₁ := by omega
        have h12z : (c₁ : ℤ) * g 4 + d₁ * g 5 = h₁ := by exact_mod_cast e12
        have h22z : (c₂ : ℤ) * g 4 + d₂ * g 5 = h₂ := by exact_mod_cast e22
        have hwlz : (h₂ : ℤ) = h₁ + ((c₁ - c₂ : ℕ) : ℤ) * δ := by rw [← hwl.2]; exact_mod_cast hwl.1
        have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
        rw [_cc] at hwlz; rw [_cc, _cd]; simp only [hs2z] at h12z h22z ⊢
        ring_nf at h12z h22z hwlz ⊢; linarith only [h12z, h22z, hwlz]
      rcases mul_eq_zero.mp h1 with h0 | h0 <;> omega
    exact ⟨ha, by omega, hc, by omega, hwl.1, hb_eq, hwl.2, hd_eq⟩

set_option maxHeartbeats 2000000 in
theorem lemma_4_3_gaplock_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
    (∀ h₁ m r : ℕ, 2 ≤ m → 1 ≤ r → r < m →
      h₁ ∈ B0145 g → h₁ + m * δ ∈ B0145 g → SameOrient g 0 2 h₁ (h₁ + m * δ) →
      ∀ y₀ y₁ y₄ y₅ : ℕ,
        y₀ * g 0 + y₁ * g 1 + y₄ * g 4 + y₅ * g 5 = h₁ + r * δ →
        y₀ + y₁ = 0 ∨ y₄ + y₅ = 0) ∧
    (∀ C : Set ℕ, IsSameOrientChain g δ 0 2 C →
      ∀ h₁ K₁ h₂ K₂ : ℕ,
        h₁ ∈ C → h₂ ∈ C →
        IsMaximalWalk (B0145 g) δ h₁ K₁ → IsMaximalWalk (B0145 g) δ h₂ K₂ →
        h₁ < h₂ → IsUpperStopA H g δ h₁ K₁ 1) ∧
    (∀ C : Set ℕ, IsSameOrientChain g δ 0 2 C →
      {p : ℕ × ℕ | p.1 ∈ C ∧ IsMaximalWalk (B0145 g) δ p.1 p.2 ∧
        IsUpperStopA H g δ p.1 p.2 1}.ncard ≤ 2 ∧
      {p : ℕ × ℕ | p.1 ∈ C ∧ IsMaximalWalk (B0145 g) δ p.1 p.2}.ncard ≤ 3) := by
  have hs0 : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hS.step 0
  have hs2 : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hS.step 2
  -- Part 1: No cross-edge gaps
  have hpart1 : ∀ h₁ m r : ℕ, 2 ≤ m → 1 ≤ r → r < m →
      h₁ ∈ B0145 g → h₁ + m * δ ∈ B0145 g → SameOrient g 0 2 h₁ (h₁ + m * δ) →
      ∀ y₀ y₁ y₄ y₅ : ℕ,
        y₀ * g 0 + y₁ * g 1 + y₄ * g 4 + y₅ * g 5 = h₁ + r * δ →
        y₀ + y₁ = 0 ∨ y₄ + y₅ = 0 := by
    intro h₁ m r hm2 hr1 hrm hh1 hh2 hso y₀ y₁ y₄ y₅ hy
    by_contra hboth
    have h01_pos : 1 ≤ y₀ + y₁ := by omega
    have h45_pos : 1 ≤ y₄ + y₅ := by omega
    obtain ⟨a₁, b₁, hr10, ha1, hb1⟩ := (B0145_reps hS hh1).1
    obtain ⟨c₁, d₁, hr12, hc1, hd1⟩ := (B0145_reps hS hh1).2
    obtain ⟨a₂, b₂, hr20, ha2, hb2⟩ := (B0145_reps hS hh2).1
    obtain ⟨c₂, d₂, hr22, hc2, hd2⟩ := (B0145_reps hS hh2).2
    have hlt12 : h₁ < h₁ + m * δ := by have := Nat.mul_pos (show 0 < m by omega) hS.hδ; omega
    obtain ⟨_, _, _, _, hwl, hbeq, hceq, hdeq⟩ :=
      sameOrient_lt_shift hS hh1 hh2 hlt12 hso hr10 hr12 hr20 hr22
    have hm_eq : a₁ - a₂ = m := by
      have : (a₁ - a₂) * δ = m * δ := by omega
      exact Nat.eq_of_mul_eq_mul_right hS.hδ this
    have hnc1 := (B0145_spec hS hh1).2.2.2.2.2.2.2
    have hnc2 := (B0145_spec hS hh2).2.2.2.2.2.2.2
    -- Helper: any `{0,1} × {4,5}` mixed sum equals `h ∈ B0145 g` gives contradiction
    have hmix_contra : ∀ {h z0 z1 z4 z5 : ℕ}, h ∈ B0145 g → 1 ≤ z0 + z1 → 1 ≤ z4 + z5 →
        z0 * g 0 + z1 * g 1 + z4 * g 4 + z5 * g 5 = h → False := by
      intro h z0 z1 z4 z5 hh h01 h45 hz
      have hnc := (B0145_spec hS hh).2.2.2.2.2.2.2
      rcases (show 1 ≤ z0 ∨ 1 ≤ z1 by omega) with hA | hA <;>
      rcases (show 1 ≤ z4 ∨ 1 ≤ z5 by omega) with hB | hB
      · apply hnc 0 (by decide) 4 (by decide)
        refine ⟨(z0 - 1) * g 0 + z1 * g 1 + (z4 - 1) * g 4 + z5 * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (z0 - 1) z1 0 0 (z4 - 1) z5, ?_⟩
        have h1 : z0 * g 0 = (z0 - 1) * g 0 + g 0 := by
          have : z0 = (z0 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have h2 : z4 * g 4 = (z4 - 1) * g 4 + g 4 := by
          have : z4 = (z4 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
      · apply hnc 0 (by decide) 5 (by decide)
        refine ⟨(z0 - 1) * g 0 + z1 * g 1 + z4 * g 4 + (z5 - 1) * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (z0 - 1) z1 0 0 z4 (z5 - 1), ?_⟩
        have h1 : z0 * g 0 = (z0 - 1) * g 0 + g 0 := by
          have : z0 = (z0 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have h2 : z5 * g 5 = (z5 - 1) * g 5 + g 5 := by
          have : z5 = (z5 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
      · apply hnc 1 (by decide) 4 (by decide)
        refine ⟨z0 * g 0 + (z1 - 1) * g 1 + (z4 - 1) * g 4 + z5 * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS z0 (z1 - 1) 0 0 (z4 - 1) z5, ?_⟩
        have h1 : z1 * g 1 = (z1 - 1) * g 1 + g 1 := by
          have : z1 = (z1 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have h2 : z4 * g 4 = (z4 - 1) * g 4 + g 4 := by
          have : z4 = (z4 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
      · apply hnc 1 (by decide) 5 (by decide)
        refine ⟨z0 * g 0 + (z1 - 1) * g 1 + z4 * g 4 + (z5 - 1) * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS z0 (z1 - 1) 0 0 z4 (z5 - 1), ?_⟩
        have h1 : z1 * g 1 = (z1 - 1) * g 1 + g 1 := by
          have : z1 = (z1 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have h2 : z5 * g 5 = (z5 - 1) * g 5 + g 5 := by
          have : z5 = (z5 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
    -- Bound `y₀ + y₄ ≤ m - r - 1`
    have hy04 : y₀ + y₄ ≤ m - r - 1 := by
      by_contra hgt
      set t0 := min (m - r) y₀
      set t4 := (m - r) - t0
      apply hmix_contra hh2 (z0 := y₀ - t0) (z1 := y₁ + t0) (z4 := y₄ - t4) (z5 := y₅ + t4)
        (by omega) (by omega)
      have hZ : (((y₀ - t0) * g 0 + (y₁ + t0) * g 1 + (y₄ - t4) * g 4 + (y₅ + t4) * g 5 : ℕ) : ℤ) =
          ((h₁ + m * δ : ℕ) : ℤ) := by
        have _c0 : ((y₀ - t0 : ℕ) : ℤ) = (y₀ : ℤ) - t0 := by omega
        have _c1 : ((y₄ - t4 : ℕ) : ℤ) = (y₄ : ℤ) - t4 := by omega
        have _ct : (t4 : ℤ) = (m : ℤ) - r - t0 := by omega
        have hyz : (y₀ : ℤ) * g 0 + y₁ * g 1 + y₄ * g 4 + y₅ * g 5 = h₁ + r * δ := by exact_mod_cast hy
        push_cast; simp only [_c0, _c1, _ct, hs0, hs2] at hyz ⊢
        ring_nf at hyz ⊢; linarith only [hyz]
      exact_mod_cast hZ
    -- Bound `y₁ + y₅ ≤ r - 1`
    have hy15 : y₁ + y₅ ≤ r - 1 := by
      by_contra hgt
      set t1 := min r y₁
      set t5 := r - t1
      apply hmix_contra hh1 (z0 := y₀ + t1) (z1 := y₁ - t1) (z4 := y₄ + t5) (z5 := y₅ - t5)
        (by omega) (by omega)
      have hZ : (((y₀ + t1) * g 0 + (y₁ - t1) * g 1 + (y₄ + t5) * g 4 + (y₅ - t5) * g 5 : ℕ) : ℤ) =
          (h₁ : ℤ) := by
        have _c0 : ((y₁ - t1 : ℕ) : ℤ) = (y₁ : ℤ) - t1 := by omega
        have _c1 : ((y₅ - t5 : ℕ) : ℤ) = (y₅ : ℤ) - t5 := by omega
        have _ct : (t5 : ℤ) = (r : ℤ) - t1 := by omega
        have hyz : (y₀ : ℤ) * g 0 + y₁ * g 1 + y₄ * g 4 + y₅ * g 5 = h₁ + r * δ := by exact_mod_cast hy
        push_cast; simp only [_c0, _c1, _ct, hs0, hs2] at hyz ⊢
        ring_nf at hyz ⊢; linarith only [hyz]
      exact_mod_cast hZ
    -- Substitute `y₄ g 4 + y₅ g 5 = (a₁ - r - y₀) g 0 + (b₁ + r - y₁) g 1` into `h₁ = c₁ g 4 + d₁ g 5`
    have hy45_eq : ((y₄ : ℤ) * g 4 + y₅ * g 5) = ((a₁ - r - y₀ : ℕ) : ℤ) * g 0 + ((b₁ + r - y₁ : ℕ) : ℤ) * g 1 := by
      have e10 : (a₁ : ℤ) * g 0 + b₁ * g 1 = h₁ := by exact_mod_cast hr10.2.2
      have hyz : (y₀ : ℤ) * g 0 + y₁ * g 1 + y₄ * g 4 + y₅ * g 5 = h₁ + r * δ := by exact_mod_cast hy
      have _c0 : ((a₁ - r - y₀ : ℕ) : ℤ) = (a₁ : ℤ) - r - y₀ := by omega
      have _c1 : ((b₁ + r - y₁ : ℕ) : ℤ) = (b₁ : ℤ) + r - y₁ := by omega
      rw [_c0, _c1]; simp only [hs0] at e10 hyz ⊢; ring_nf at e10 hyz ⊢; linarith only [e10, hyz]
    by_cases hy5 : y₅ ≤ d₁
    · apply hmix_contra hh1 (z0 := a₁ - r - y₀) (z1 := b₁ + r - y₁) (z4 := c₁ - y₄) (z5 := d₁ - y₅)
        (by omega) (by omega)
      have hZ : (((a₁ - r - y₀) * g 0 + (b₁ + r - y₁) * g 1 + (c₁ - y₄) * g 4 + (d₁ - y₅) * g 5 : ℕ) : ℤ) =
          (h₁ : ℤ) := by
        have e12 : (c₁ : ℤ) * g 4 + d₁ * g 5 = h₁ := by exact_mod_cast hr12.2.2
        have _c0 : ((c₁ - y₄ : ℕ) : ℤ) = (c₁ : ℤ) - y₄ := by omega
        have _c1 : ((d₁ - y₅ : ℕ) : ℤ) = (d₁ : ℤ) - y₅ := by omega
        push_cast; rw [_c0, _c1]; linarith only [e12, hy45_eq]
      exact_mod_cast hZ
    · set t := y₅ - d₁
      apply hmix_contra hh1 (z0 := a₁ - r - y₀ + t) (z1 := b₁ + r - y₁ - t) (z4 := c₁ - (y₄ + t)) (z5 := 0)
        (by omega) (by omega)
      have hZ : (((a₁ - r - y₀ + t) * g 0 + (b₁ + r - y₁ - t) * g 1 + (c₁ - (y₄ + t)) * g 4 + 0 * g 5 : ℕ) : ℤ) =
          (h₁ : ℤ) := by
        have e12 : (c₁ : ℤ) * g 4 + d₁ * g 5 = h₁ := by exact_mod_cast hr12.2.2
        have _ct : (t : ℤ) = (y₅ : ℤ) - d₁ := by omega
        have _c0 : ((b₁ + r - y₁ - t : ℕ) : ℤ) = ((b₁ + r - y₁ : ℕ) : ℤ) - t := by omega
        have _c1 : ((c₁ - (y₄ + t) : ℕ) : ℤ) = (c₁ : ℤ) - y₄ - t := by omega
        push_cast; simp only [_c0, _c1, _ct, hs0, hs2] at e12 hy45_eq ⊢
        ring_nf at e12 hy45_eq ⊢; linarith only [e12, hy45_eq]
      exact_mod_cast hZ
  -- Part 2: Every non-topmost walk in `C` is top-A-stopped
  have hpart2 : ∀ C : Set ℕ, IsSameOrientChain g δ 0 2 C →
      ∀ h₁ K₁ h₂ K₂ : ℕ,
        h₁ ∈ C → h₂ ∈ C →
        IsMaximalWalk (B0145 g) δ h₁ K₁ → IsMaximalWalk (B0145 g) δ h₂ K₂ →
        h₁ < h₂ → IsUpperStopA H g δ h₁ K₁ 1 := by
    intro C hC h₁ K₁ h₂ K₂ hh1C hh2C hw1 hw2 hlt12
    have hK1pos : 1 ≤ K₁ := hw1.1.1
    have htopC : h₁ + (K₁ - 1) * δ ∈ C := hC.2.2 h₁ K₁ hw1 ⟨0, hw1.1.1, by simpa using hh1C⟩ (K₁ - 1) (by omega)
    have htopB : h₁ + (K₁ - 1) * δ ∈ B0145 g := hC.1 htopC
    have hh2B : h₂ ∈ B0145 g := hC.1 hh2C
    have hKstep : (K₁ - 1) * δ + δ = K₁ * δ := by
      have : K₁ = (K₁ - 1) + 1 := by omega
      conv_rhs => rw [this, add_mul, one_mul]
    -- Show `h_top < h₂` (if `h₂ ≤ h_top`, walks would overlap -> `h₁ = h₂`)
    have htop_lt : h₁ + (K₁ - 1) * δ < h₂ := by
      by_contra hle
      -- Both `h₁` and `h₂` are in `C`, so same orientation; `h₁ < h₂` -> `h₂ = h₁ + m δ`
      obtain ⟨a1, b1, hr10, _, _⟩ := (B0145_reps hS (hC.1 hh1C)).1
      obtain ⟨c1, d1, hr12, _, _⟩ := (B0145_reps hS (hC.1 hh1C)).2
      obtain ⟨a2, b2, hr20, _, _⟩ := (B0145_reps hS hh2B).1
      obtain ⟨c2, d2, hr22, _, _⟩ := (B0145_reps hS hh2B).2
      have hsh := sameOrient_lt_shift hS (hC.1 hh1C) hh2B hlt12 (hC.2.1 h₁ hh1C h₂ hh2C) hr10 hr12 hr20 hr22
      have hmul_le : (a1 - a2) * δ ≤ (K₁ - 1) * δ := by omega
      have hstep_le : a1 - a2 ≤ K₁ - 1 := Nat.le_of_mul_le_mul_right hmul_le hS.hδ
      have hprev_in : h₁ + (a1 - a2 - 1) * δ ∈ B0145 g := hw1.1.2 (a1 - a2 - 1) (by omega)
      have hprev_eq : h₁ + (a1 - a2 - 1) * δ + δ = h₂ := by
        have : (a1 - a2 - 1) * δ + δ = (a1 - a2) * δ := by
          have : a1 - a2 = (a1 - a2 - 1) + 1 := by omega
          conv_rhs => rw [this, add_mul, one_mul]
        omega
      exact hw2.2.1 _ hprev_eq hprev_in
    obtain ⟨at_, bt_, hrt0, hat1, hbt1⟩ := (B0145_reps hS htopB).1
    obtain ⟨ct_, dt_, hrt2, hct1, hdt1⟩ := (B0145_reps hS htopB).2
    obtain ⟨a2, b2, hr20, ha2, hb2⟩ := (B0145_reps hS hh2B).1
    obtain ⟨c2, d2, hr22, hc2, hd2⟩ := (B0145_reps hS hh2B).2
    have hsh := sameOrient_lt_shift hS htopB hh2B htop_lt (hC.2.1 _ htopC h₂ hh2C) hrt0 hrt2 hr20 hr22
    set m := at_ - a2
    have hm2 : 2 ≤ m := by
      by_contra hlt; have hm1 : m = 1 := by omega
      rw [hm1, one_mul] at hsh
      exact hw1.2.2 (by rw [show h₁ + K₁ * δ = h₂ by omega]; exact hh2B)
    have hso_tm : SameOrient g 0 2 (h₁ + (K₁ - 1) * δ) (h₁ + (K₁ - 1) * δ + m * δ) := by
      rw [← hsh.2.2.2.2.1]; exact hC.2.1 _ htopC h₂ hh2C
    -- Suppose `¬ IsUpperStopA`: then `h₁ + K₁ * δ ∈ B0145 g`, contradicting `hw1.2.2`!
    by_contra hnoA
    have hno2 : ¬ IntMem H (((h₁ + K₁ * δ : ℕ) : ℤ) - g 2) := hnoA
    have htop_no2 := (B0145_spec hS htopB).2.2.2.2.2.1
    have hno3 : ¬ IntMem H (((h₁ + K₁ * δ : ℕ) : ℤ) - g 3) := by
      intro hm; apply htop_no2; convert hm using 1
      have hs1 : (g 3 : ℤ) = g 2 + δ := by exact_mod_cast hS.step 1
      have : ((h₁ + K₁ * δ : ℕ) : ℤ) = ((h₁ + (K₁ - 1) * δ : ℕ) : ℤ) + δ := by
        exact_mod_cast (show h₁ + (K₁ - 1) * δ + δ = h₁ + K₁ * δ by omega).symm
      linarith only [hs1, this]
    have hnc : ∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair 2, ¬ IntMem H (((h₁ + K₁ * δ : ℕ) : ℤ) - g u - g v) := by
      intro u hu v hv ⟨w, hwH, hweq⟩
      rw [← hS.generates] at hwH
      obtain ⟨x, hx⟩ := (mem_closure_iff_weightedDegree g).mp hwH
      have hx2 : x 2 = 0 := by
        by_contra hne; apply hno2
        let y : Fin 6 → ℕ := fun t => if t = 2 then x t - 1 else x t
        have hy : weightedDegree g y + g 2 = w := by
          rw [← hx]
          have e1 : weightedDegree g x = ∑ t ∈ Finset.univ.erase 2, x t * g t + x 2 * g 2 := by
            rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ 2), add_comm]
          have e2 : weightedDegree g y = ∑ t ∈ Finset.univ.erase 2, x t * g t + (x 2 - 1) * g 2 := by
            rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ 2), add_comm]
            congr 1
            all_goals first
              | (apply Finset.sum_congr rfl; intro t ht; simp [y, Finset.ne_of_mem_erase ht])
              | simp [y]
          rw [e1, e2]
          have : (x 2 - 1) * g 2 + g 2 = x 2 * g 2 := by
            have : x 2 = (x 2 - 1) + 1 := by omega
            conv_rhs => rw [this, add_mul, one_mul]
          omega
        exact ⟨weightedDegree g y + g u + g v,
          H.add_mem (H.add_mem (by rw [← hS.generates]; exact (mem_closure_iff_weightedDegree g).mpr ⟨y, rfl⟩)
            (hS.gen_mem u)) (hS.gen_mem v), by omega⟩
      have hx3 : x 3 = 0 := by
        by_contra hne; apply hno3
        let y : Fin 6 → ℕ := fun t => if t = 3 then x t - 1 else x t
        have hy : weightedDegree g y + g 3 = w := by
          rw [← hx]
          have e1 : weightedDegree g x = ∑ t ∈ Finset.univ.erase 3, x t * g t + x 3 * g 3 := by
            rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ 3), add_comm]
          have e2 : weightedDegree g y = ∑ t ∈ Finset.univ.erase 3, x t * g t + (x 3 - 1) * g 3 := by
            rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ 3), add_comm]
            congr 1
            all_goals first
              | (apply Finset.sum_congr rfl; intro t ht; simp [y, Finset.ne_of_mem_erase ht])
              | simp [y]
          rw [e1, e2]
          have : (x 3 - 1) * g 3 + g 3 = x 3 * g 3 := by
            have : x 3 = (x 3 - 1) + 1 := by omega
            conv_rhs => rw [this, add_mul, one_mul]
          omega
        exact ⟨weightedDegree g y + g u + g v,
          H.add_mem (H.add_mem (by rw [← hS.generates]; exact (mem_closure_iff_weightedDegree g).mpr ⟨y, rfl⟩)
            (hS.gen_mem u)) (hS.gen_mem v), by omega⟩
      have hwx : x 0 * g 0 + x 1 * g 1 + x 4 * g 4 + x 5 * g 5 = w := by
        unfold weightedDegree at hx; rw [Fin.sum_univ_six, hx2, hx3] at hx
        simp only [zero_mul, add_zero] at hx; exact hx
      rw [show matchedPair 0 = ({0, 1} : Finset (Fin 6)) by decide] at hu
      rw [show matchedPair 2 = ({4, 5} : Finset (Fin 6)) by decide] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      have hgap := hpart1 (h₁ + (K₁ - 1) * δ) m 1 hm2 le_rfl (by omega) htopB
        (by rw [← hsh.2.2.2.2.1]; exact hh2B) hso_tm
      have hwn : w + g u + g v = h₁ + K₁ * δ := by omega
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · have := hgap (x 0 + 1) (x 1) (x 4 + 1) (x 5) (by linarith only [hwx, hwn, hKstep]); omega
      · have := hgap (x 0 + 1) (x 1) (x 4) (x 5 + 1) (by linarith only [hwx, hwn, hKstep]); omega
      · have := hgap (x 0) (x 1 + 1) (x 4 + 1) (x 5) (by linarith only [hwx, hwn, hKstep]); omega
      · have := hgap (x 0) (x 1 + 1) (x 4) (x 5 + 1) (by linarith only [hwx, hwn, hKstep]); omega
    have he01 : IntMem H (((h₁ + K₁ * δ : ℕ) : ℤ) - g 0 - g 1) := by
      refine ⟨(at_ - 2) * g 0 + bt_ * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
      have e0 : (at_ : ℤ) * g 0 + bt_ * g 1 = ((h₁ + (K₁ - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrt0.2.2
      have _c0 : ((at_ - 2 : ℕ) : ℤ) = (at_ : ℤ) - 2 := by omega
      have hK_z : ((h₁ + K₁ * δ : ℕ) : ℤ) = ((h₁ + (K₁ - 1) * δ : ℕ) : ℤ) + δ := by
        exact_mod_cast (show h₁ + (K₁ - 1) * δ + δ = h₁ + K₁ * δ by omega).symm
      have hs0z : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hs0
      have e0' : (at_ : ℤ) * g 0 + bt_ * g 1 + δ = ((h₁ + K₁ * δ : ℕ) : ℤ) := by rw [hK_z, e0]
      rw [← e0']; push_cast [_c0]; rw [hs0z]; ring
    have he45 : IntMem H (((h₁ + K₁ * δ : ℕ) : ℤ) - g 4 - g 5) := by
      refine ⟨(ct_ - 2) * g 4 + dt_ * g 5, pair_lin_mem hS 4 5 _ _, ?_⟩
      have e2 : (ct_ : ℤ) * g 4 + dt_ * g 5 = ((h₁ + (K₁ - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrt2.2.2
      have _c0 : ((ct_ - 2 : ℕ) : ℤ) = (ct_ : ℤ) - 2 := by omega
      have hK_z : ((h₁ + K₁ * δ : ℕ) : ℤ) = ((h₁ + (K₁ - 1) * δ : ℕ) : ℤ) + δ := by
        exact_mod_cast (show h₁ + (K₁ - 1) * δ + δ = h₁ + K₁ * δ by omega).symm
      have hs2z : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hs2
      have e2' : (ct_ : ℤ) * g 4 + dt_ * g 5 + δ = ((h₁ + K₁ * δ : ℕ) : ℤ) := by rw [hK_z, e2]
      rw [← e2']; push_cast [_c0]; rw [hs2z]; ring
    apply hw1.2.2
    apply mem_B0145_of_edges' hS
    · obtain ⟨w, hwH, hweq⟩ := he01; exact ⟨w + g 1, H.add_mem hwH (hS.gen_mem 1), by omega⟩
    · obtain ⟨w, hwH, hweq⟩ := he01; exact ⟨w + g 0, H.add_mem hwH (hS.gen_mem 0), by omega⟩
    · obtain ⟨w, hwH, hweq⟩ := he45; exact ⟨w + g 5, H.add_mem hwH (hS.gen_mem 5), by omega⟩
    · obtain ⟨w, hwH, hweq⟩ := he45; exact ⟨w + g 4, H.add_mem hwH (hS.gen_mem 4), by omega⟩
    · exact hno2
    · exact hno3
    · exact he01
    · exact he45
    · exact hnc
  -- Part 3: At most 2 top-A-stopped maximal walks in `C`, hence at most 3 maximal walks in `C`
  refine ⟨hpart1, hpart2, ?_⟩
  intro C hC
  -- Core triple contradiction for 3 top-A-stopped maximal walks
  have hno3_topA : ∀ {h₁ K₁ h₂ K₂ h₃ K₃ : ℕ},
      h₁ ∈ C → h₂ ∈ C → h₃ ∈ C →
      IsMaximalWalk (B0145 g) δ h₁ K₁ → IsMaximalWalk (B0145 g) δ h₂ K₂ → IsMaximalWalk (B0145 g) δ h₃ K₃ →
      IsUpperStopA H g δ h₁ K₁ 1 → IsUpperStopA H g δ h₂ K₂ 1 → IsUpperStopA H g δ h₃ K₃ 1 →
      h₁ < h₂ → h₂ < h₃ → False := by
    intro h₁ K₁ h₂ K₂ h₃ K₃ hh1C hh2C hh3C hw1 hw2 hw3 hA1 hA2 hA3 h12 h23
    have hK1pos : 1 ≤ K₁ := hw1.1.1
    have hK2pos : 1 ≤ K₂ := hw2.1.1
    have hK3pos : 1 ≤ K₃ := hw3.1.1
    set u₁ := h₁ + (K₁ - 1) * δ with hu1def
    set u₂ := h₂ + (K₂ - 1) * δ with hu2def
    set u₃ := h₃ + (K₃ - 1) * δ with hu3def
    have hu1C : u₁ ∈ C := hC.2.2 h₁ K₁ hw1 ⟨0, hw1.1.1, by simpa using hh1C⟩ (K₁ - 1) (by omega)
    have hu2C : u₂ ∈ C := hC.2.2 h₂ K₂ hw2 ⟨0, hw2.1.1, by simpa using hh2C⟩ (K₂ - 1) (by omega)
    have hu3C : u₃ ∈ C := hC.2.2 h₃ K₃ hw3 ⟨0, hw3.1.1, by simpa using hh3C⟩ (K₃ - 1) (by omega)
    have hu1B : u₁ ∈ B0145 g := hC.1 hu1C
    have hu2B : u₂ ∈ B0145 g := hC.1 hu2C
    have hu3B : u₃ ∈ B0145 g := hC.1 hu3C
    -- Order `u₁ < u₂ < u₃` (distinct maximal walks on the same line)
    have hu_lt : ∀ {x Kx y Ky : ℕ}, x ∈ C → y ∈ C →
        IsMaximalWalk (B0145 g) δ x Kx → IsMaximalWalk (B0145 g) δ y Ky → x < y →
        x + (Kx - 1) * δ < y := by
      intro x Kx y Ky hxC hyC hwx hwy hxy
      by_contra hle
      obtain ⟨ax, bx, hrx0, _, _⟩ := (B0145_reps hS (hC.1 hxC)).1
      obtain ⟨cx, dx, hrx2, _, _⟩ := (B0145_reps hS (hC.1 hxC)).2
      obtain ⟨ay, by_, hry0, _, _⟩ := (B0145_reps hS (hC.1 hyC)).1
      obtain ⟨cy, dy, hry2, _, _⟩ := (B0145_reps hS (hC.1 hyC)).2
      have hsh := sameOrient_lt_shift hS (hC.1 hxC) (hC.1 hyC) hxy (hC.2.1 x hxC y hyC) hrx0 hrx2 hry0 hry2
      have hm_le : ax - ay ≤ Kx - 1 := Nat.le_of_mul_le_mul_right (by omega) hS.hδ
      have hprev : x + (ax - ay - 1) * δ ∈ B0145 g := hwx.1.2 (ax - ay - 1) (by omega)
      have hstep : x + (ax - ay - 1) * δ + δ = y := by
        have : (ax - ay - 1) * δ + δ = (ax - ay) * δ := by
          have : ax - ay = (ax - ay - 1) + 1 := by omega
          conv_rhs => rw [this, add_mul, one_mul]
        omega
      exact hwy.2.1 _ hstep hprev
    have hu1_lt_h2 := hu_lt hh1C hh2C hw1 hw2 h12
    have hu2_lt_h3 := hu_lt hh2C hh3C hw2 hw3 h23
    have hu12 : u₁ < u₂ := by omega
    have hu23 : u₂ < u₃ := by omega
    obtain ⟨a₁, b₁, hr10, ha1, hb1⟩ := (B0145_reps hS hu1B).1
    obtain ⟨c₁, d₁, hr12, hc1, hd1⟩ := (B0145_reps hS hu1B).2
    obtain ⟨a₂, b₂, hr20, ha2, hb2⟩ := (B0145_reps hS hu2B).1
    obtain ⟨c₂, d₂, hr22, hc2, hd2⟩ := (B0145_reps hS hu2B).2
    obtain ⟨a₃, b₃, hr30, ha3, hb3⟩ := (B0145_reps hS hu3B).1
    obtain ⟨c₃, d₃, hr32, hc3, hd3⟩ := (B0145_reps hS hu3B).2
    have hsh12 := sameOrient_lt_shift hS hu1B hu2B hu12 (hC.2.1 u₁ hu1C u₂ hu2C) hr10 hr12 hr20 hr22
    have hsh23 := sameOrient_lt_shift hS hu2B hu3B hu23 (hC.2.1 u₂ hu2C u₃ hu3C) hr20 hr22 hr30 hr32
    set D₁₂ := a₁ - a₂; set D₂₃ := a₂ - a₃
    have hD12_ge2 : 2 ≤ D₁₂ := by
      by_contra hlt; have h1 : D₁₂ = 1 := by omega
      have hK1s : (K₁ - 1) * δ + δ = K₁ * δ := by
        have : K₁ = (K₁ - 1) + 1 := by omega
        conv_rhs => rw [this, add_mul, one_mul]
      exact hw1.2.2 (by rw [show h₁ + K₁ * δ = u₂ by rw [hsh12.2.2.2.2.1, h1, one_mul]; omega]; exact hu2B)
    have hD23_ge2 : 2 ≤ D₂₃ := by
      by_contra hlt; have h1 : D₂₃ = 1 := by omega
      have hK2s : (K₂ - 1) * δ + δ = K₂ * δ := by
        have : K₂ = (K₂ - 1) + 1 := by omega
        conv_rhs => rw [this, add_mul, one_mul]
      exact hw2.2.2 (by rw [show h₂ + K₂ * δ = u₃ by rw [hsh23.2.2.2.2.1, h1, one_mul]; omega]; exact hu3B)
    -- Witness helper: `W_i = F - u_i + g 2 = α_i g 0 + γ_i g 4`, `W_i - δ ∉ H`
    have hW_ex : ∀ {h K : ℕ}, h + (K - 1) * δ ∈ B0145 g → 1 ≤ K → IsUpperStopA H g δ h K 1 →
        ∃ α γ : ℕ, (α * g 0 + γ * g 4 : ℤ) = F - ((h + (K - 1) * δ : ℕ) : ℤ) + g 2 ∧
          ¬ IntMem H ((α * g 0 + γ * g 4 : ℕ) - (δ : ℤ)) := by
      intro h K huB hK1 hA
      have hu_mem := (B0145_spec hS huB).1
      have hu_no2 := (B0145_spec hS huB).2.2.2.2.2.1
      obtain ⟨W, hWH, hWeq⟩ := hS.symmetric.complement_of_gap hu_no2
      have hWeq' : (W : ℤ) = F - ((h + (K - 1) * δ : ℕ) : ℤ) + g 2 := by linarith only [hWeq]
      obtain ⟨mA, hmAH, hmAeq⟩ := hA
      have hKs : (K - 1) * δ + δ = K * δ := by
        have : K = (K - 1) + 1 := by omega
        conv_rhs => rw [this, add_mul, one_mul]
      have hmA_W : (mA : ℤ) + W = F + δ := by
        have hmAeq' : (mA : ℤ) = ((h + K * δ : ℕ) : ℤ) - g 2 := hmAeq
        have hKsz : ((h + (K - 1) * δ : ℕ) : ℤ) + δ = ((h + K * δ : ℕ) : ℤ) := by
          exact_mod_cast (show h + (K - 1) * δ + δ = h + K * δ by omega)
        linarith only [hmAeq', hWeq', hKsz]
      have hW_no_odd (j : Fin 3) : ¬ IntMem H ((W : ℤ) - g ⟨2 * j.val + 1, by omega⟩) := by
        intro ⟨w, hwH, hweq⟩
        have hgen : IntMem H (g ⟨2 * j.val, by omega⟩) := ⟨_, hS.gen_mem _, rfl⟩
        apply (hS.symmetric _).mp hgen
        have hst := hS.step j
        exact ⟨mA + w, H.add_mem hmAH hwH, by omega⟩
      have hW_no2 : ¬ IntMem H ((W : ℤ) - g 2) := by
        intro hm; apply (hS.symmetric _).mp hm; exact ⟨h + (K - 1) * δ, hu_mem, by omega⟩
      obtain ⟨yW, hyW⟩ := mem_S_DN_of_excludes_odd hS hWH (hW_no_odd 0) (hW_no_odd 1) (hW_no_odd 2)
      have hyW1 : yW 1 = 0 := by
        by_contra hne; apply hW_no2
        refine ⟨yW 0 * g 0 + (yW 1 - 1) * g 2 + yW 2 * g 4,
          by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (yW 0) 0 (yW 1 - 1) 0 (yW 2) 0, ?_⟩
        have h1 : yW 0 * g 0 + yW 1 * g 2 + yW 2 * g 4 = W := by simpa [dot3, gDn] using hyW
        have h2 : yW 1 * g 2 = (yW 1 - 1) * g 2 + g 2 := by
          have : yW 1 = (yW 1 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
      have hW_dot : yW 0 * g 0 + yW 2 * g 4 = W := by
        have h1 : yW 0 * g 0 + yW 1 * g 2 + yW 2 * g 4 = W := by simpa [dot3, gDn] using hyW
        rw [hyW1, zero_mul, add_zero] at h1; exact h1
      refine ⟨yW 0, yW 2, by rw [← hWeq']; exact_mod_cast hW_dot, ?_⟩
      intro hm; apply (hS.symmetric _).mp ⟨mA, hmAH, rfl⟩
      convert hm using 1; have : ((yW 0 * g 0 + yW 2 * g 4 : ℕ) : ℤ) = W := by exact_mod_cast hW_dot
      linarith only [this, hmA_W]
    obtain ⟨α₁, γ₁, hW1, hW1_no⟩ := hW_ex hu1B hw1.1.1 hA1
    obtain ⟨α₂, γ₂, hW2, hW2_no⟩ := hW_ex hu2B hw2.1.1 hA2
    obtain ⟨α₃, γ₃, hW3, hW3_no⟩ := hW_ex hu3B hw3.1.1 hA3
    have hW12 : ((α₁ : ℤ) - α₂) * g 0 + ((γ₁ : ℤ) - γ₂) * g 4 = (D₁₂ : ℤ) * δ := by
      have hu12z : (u₂ : ℤ) = u₁ + (D₁₂ : ℤ) * δ := by exact_mod_cast hsh12.2.2.2.2.1
      have hu1z : (u₁ : ℤ) = (h₁ : ℤ) + ((K₁ - 1 : ℕ) : ℤ) * δ := by exact_mod_cast hu1def
      have hu2z : (u₂ : ℤ) = (h₂ : ℤ) + ((K₂ - 1 : ℕ) : ℤ) * δ := by exact_mod_cast hu2def
      push_cast at hW1 hW2 hu1z hu2z; linarith only [hW1, hW2, hu12z, hu1z, hu2z]
    have hW23 : ((α₂ : ℤ) - α₃) * g 0 + ((γ₂ : ℤ) - γ₃) * g 4 = (D₂₃ : ℤ) * δ := by
      have hu23z : (u₃ : ℤ) = u₂ + (D₂₃ : ℤ) * δ := by exact_mod_cast hsh23.2.2.2.2.1
      have hu2z : (u₂ : ℤ) = (h₂ : ℤ) + ((K₂ - 1 : ℕ) : ℤ) * δ := by exact_mod_cast hu2def
      have hu3z : (u₃ : ℤ) = (h₃ : ℤ) + ((K₃ - 1 : ℕ) : ℤ) * δ := by exact_mod_cast hu3def
      push_cast at hW2 hW3 hu2z hu3z; linarith only [hW2, hW3, hu23z, hu2z, hu3z]
    -- `α₂ + γ₂ ≤ D₁₂ - 2` (else `W₁ - δ ∈ H`)
    have hsum2 : α₂ + γ₂ ≤ D₁₂ - 2 := by
      by_contra hgt
      set r0 := min (D₁₂ - 1) α₂
      set r4 := (D₁₂ - 1) - r0
      apply hW1_no
      refine ⟨(α₂ - r0) * g 0 + r0 * g 1 + (γ₂ - r4) * g 4 + r4 * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (α₂ - r0) r0 0 0 (γ₂ - r4) r4, ?_⟩
      have _c0 : ((α₂ - r0 : ℕ) : ℤ) = (α₂ : ℤ) - r0 := by omega
      have _c1 : ((γ₂ - r4 : ℕ) : ℤ) = (γ₂ : ℤ) - r4 := by omega
      have _cr : (r4 : ℤ) = (D₁₂ : ℤ) - 1 - r0 := by omega
      push_cast; simp only [_c0, _c1, _cr, hs0, hs2] at hW12 ⊢
      ring_nf at hW12 ⊢; linarith only [hW12]
    -- `α₂ - α₃` and `γ₂ - γ₃` cannot be both `≤ 0` or both `≥ 0`
    have h23_opp : (α₃ < α₂ ∧ γ₂ < γ₃) ∨ (α₂ < α₃ ∧ γ₃ < γ₂) := by
      have hg0 : (0 : ℤ) < g 0 := by exact_mod_cast hS.gen_pos 0
      have hg4 : (0 : ℤ) < g 4 := by exact_mod_cast hS.gen_pos 4
      have hδp : (0 : ℤ) < δ := by exact_mod_cast hS.hδ
      have hnot_le : ¬ (α₂ ≤ α₃ ∧ γ₂ ≤ γ₃) := by
        rintro ⟨h1, h2⟩
        have : ((α₂ : ℤ) - α₃) * g 0 ≤ 0 := by nlinarith only [h1, hg0]
        have : ((γ₂ : ℤ) - γ₃) * g 4 ≤ 0 := by nlinarith only [h2, hg4]
        have : (0 : ℤ) < (D₂₃ : ℤ) * δ := by nlinarith only [hD23_ge2, hδp]
        linarith only [hW23, ‹((α₂ : ℤ) - α₃) * g 0 ≤ 0›, ‹((γ₂ : ℤ) - γ₃) * g 4 ≤ 0›, ‹(0 : ℤ) < (D₂₃ : ℤ) * δ›]
      have hnot_ge : ¬ (α₃ ≤ α₂ ∧ γ₃ ≤ γ₂) := by
        rintro ⟨h1, h2⟩
        have hpos : 1 ≤ (α₂ - α₃) + (γ₂ - γ₃) := by
          by_contra hz; have : α₂ = α₃ := by omega
          have : γ₂ = γ₃ := by omega
          have : (0 : ℤ) < (D₂₃ : ℤ) * δ := by nlinarith only [hD23_ge2, hδp]
          rw [‹α₂ = α₃›, ‹γ₂ = γ₃›] at hW23; linarith only [hW23, this]
        have hnc3 := (B0145_spec hS hu3B).2.2.2.2.2.2.2
        by_cases ha_pos : 1 ≤ α₂ - α₃
        · apply hnc3 0 (by decide) 4 (by decide)
          refine ⟨(α₂ - α₃ - 1) * g 0 + (c₂ + (γ₂ - γ₃) - 1) * g 4 + d₂ * g 5,
            by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (α₂ - α₃ - 1) 0 0 0 (c₂ + (γ₂ - γ₃) - 1) d₂, ?_⟩
          have e22 : (c₂ : ℤ) * g 4 + d₂ * g 5 = u₂ := by exact_mod_cast hr22.2.2
          have hu23z : (u₃ : ℤ) = u₂ + (D₂₃ : ℤ) * δ := by exact_mod_cast hsh23.2.2.2.2.1
          have _c0 : ((α₂ - α₃ - 1 : ℕ) : ℤ) = (α₂ : ℤ) - α₃ - 1 := by omega
          have _c1 : ((c₂ + (γ₂ - γ₃) - 1 : ℕ) : ℤ) = (c₂ : ℤ) + ((γ₂ : ℤ) - γ₃) - 1 := by omega
          push_cast; simp only [_c0, _c1]; linarith only [e22, hu23z, hW23]
        · have hg_pos : 1 ≤ γ₂ - γ₃ := by omega
          apply hnc3 0 (by decide) 4 (by decide)
          refine ⟨(a₂ + (α₂ - α₃) - 1) * g 0 + b₂ * g 1 + (γ₂ - γ₃ - 1) * g 4,
            by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (a₂ + (α₂ - α₃) - 1) b₂ 0 0 (γ₂ - γ₃ - 1) 0, ?_⟩
          have e20 : (a₂ : ℤ) * g 0 + b₂ * g 1 = u₂ := by exact_mod_cast hr20.2.2
          have hu23z : (u₃ : ℤ) = u₂ + (D₂₃ : ℤ) * δ := by exact_mod_cast hsh23.2.2.2.2.1
          have _c0 : ((a₂ + (α₂ - α₃) - 1 : ℕ) : ℤ) = (a₂ : ℤ) + ((α₂ : ℤ) - α₃) - 1 := by omega
          have _c1 : ((γ₂ - γ₃ - 1 : ℕ) : ℤ) = (γ₂ : ℤ) - γ₃ - 1 := by omega
          push_cast; simp only [_c0, _c1]; linarith only [e20, hu23z, hW23]
      omega
    have hnc1 := (B0145_spec hS hu1B).2.2.2.2.2.2.2
    rcases h23_opp with ⟨hα, hγ⟩ | ⟨hα, hγ⟩
    · -- `p := α₂ - α₃ ∈ [1, D₁₂ - 2]`, `q := γ₃ - γ₂ ≥ 1`, `p g 0 = q g 4 + D₂₃ δ`
      set p := α₂ - α₃; set q := γ₃ - γ₂
      by_cases hq : D₂₃ ≤ q
      · apply hnc1 1 (by decide) 5 (by decide)
        refine ⟨(a₁ - p) * g 0 + (b₁ - 1) * g 1 + (q - D₂₃) * g 4 + (D₂₃ - 1) * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (a₁ - p) (b₁ - 1) 0 0 (q - D₂₃) (D₂₃ - 1), ?_⟩
        have e10 : (a₁ : ℤ) * g 0 + b₁ * g 1 = u₁ := by exact_mod_cast hr10.2.2
        have _c0 : ((a₁ - p : ℕ) : ℤ) = (a₁ : ℤ) - (α₂ - α₃) := by omega
        have _c1 : ((b₁ - 1 : ℕ) : ℤ) = (b₁ : ℤ) - 1 := by omega
        have _c2 : ((q - D₂₃ : ℕ) : ℤ) = (γ₃ : ℤ) - γ₂ - D₂₃ := by omega
        have _c3 : ((D₂₃ - 1 : ℕ) : ℤ) = (D₂₃ : ℤ) - 1 := by omega
        push_cast; simp only [_c0, _c1, _c2, _c3, hs2] at hW23 ⊢; ring_nf at hW23 ⊢; linarith only [e10, hW23]
      · set s := D₂₃ - q
        apply hnc1 1 (by decide) 5 (by decide)
        refine ⟨(a₁ - (p + s)) * g 0 + (b₁ + s - 1) * g 1 + (q - 1) * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (a₁ - (p + s)) (b₁ + s - 1) 0 0 0 (q - 1), ?_⟩
        have e10 : (a₁ : ℤ) * g 0 + b₁ * g 1 = u₁ := by exact_mod_cast hr10.2.2
        have _c0 : ((a₁ - (p + s) : ℕ) : ℤ) = (a₁ : ℤ) - ((α₂ : ℤ) - α₃) - ((D₂₃ : ℤ) - ((γ₃ : ℤ) - γ₂)) := by omega
        have _c1 : ((b₁ + s - 1 : ℕ) : ℤ) = (b₁ : ℤ) + ((D₂₃ : ℤ) - ((γ₃ : ℤ) - γ₂)) - 1 := by omega
        have _c2 : ((q - 1 : ℕ) : ℤ) = (γ₃ : ℤ) - γ₂ - 1 := by omega
        push_cast; simp only [_c0, _c1, _c2, hs0, hs2] at e10 hW23 ⊢; ring_nf at e10 hW23 ⊢; linarith only [e10, hW23]
    · -- Mirror: `q := γ₂ - γ₃ ∈ [1, D₁₂ - 2]`, `p := α₃ - α₂ ≥ 1`, `q g 4 = p g 0 + D₂₃ δ`
      set q := γ₂ - γ₃; set p := α₃ - α₂
      by_cases hp : D₂₃ ≤ p
      · apply hnc1 1 (by decide) 5 (by decide)
        refine ⟨(p - D₂₃) * g 0 + (D₂₃ - 1) * g 1 + (c₁ - q) * g 4 + (d₁ - 1) * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (p - D₂₃) (D₂₃ - 1) 0 0 (c₁ - q) (d₁ - 1), ?_⟩
        have e12 : (c₁ : ℤ) * g 4 + d₁ * g 5 = u₁ := by exact_mod_cast hr12.2.2
        have _c0 : ((p - D₂₃ : ℕ) : ℤ) = (α₃ : ℤ) - α₂ - D₂₃ := by omega
        have _c1 : ((D₂₃ - 1 : ℕ) : ℤ) = (D₂₃ : ℤ) - 1 := by omega
        have _c2 : ((c₁ - q : ℕ) : ℤ) = (c₁ : ℤ) - ((γ₂ : ℤ) - γ₃) := by omega
        have _c3 : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
        push_cast; simp only [_c0, _c1, _c2, _c3, hs0] at hW23 ⊢; ring_nf at hW23 ⊢; linarith only [e12, hW23]
      · set s := D₂₃ - p
        apply hnc1 1 (by decide) 5 (by decide)
        refine ⟨(p - 1) * g 1 + (c₁ - (q + s)) * g 4 + (d₁ + s - 1) * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 (p - 1) 0 0 (c₁ - (q + s)) (d₁ + s - 1), ?_⟩
        have e12 : (c₁ : ℤ) * g 4 + d₁ * g 5 = u₁ := by exact_mod_cast hr12.2.2
        have _c0 : ((p - 1 : ℕ) : ℤ) = (α₃ : ℤ) - α₂ - 1 := by omega
        have _c1 : ((c₁ - (q + s) : ℕ) : ℤ) = (c₁ : ℤ) - ((γ₂ : ℤ) - γ₃) - ((D₂₃ : ℤ) - ((α₃ : ℤ) - α₂)) := by omega
        have _c2 : ((d₁ + s - 1 : ℕ) : ℤ) = (d₁ : ℤ) + ((D₂₃ : ℤ) - ((α₃ : ℤ) - α₂)) - 1 := by omega
        push_cast; simp only [_c0, _c1, _c2, hs0, hs2] at e12 hW23 ⊢; ring_nf at e12 hW23 ⊢; linarith only [e12, hW23]
  -- Finiteness + uniqueness of `K` from `h₁` for maximal walks
  have hK_uniq : ∀ {h K₁ K₂ : ℕ}, IsMaximalWalk (B0145 g) δ h K₁ → IsMaximalWalk (B0145 g) δ h K₂ → K₁ = K₂ := by
    intro h K₁ K₂ hw1 hw2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hw1.2.2 (hw2.1.2 K₁ hlt)
    · exact hw2.2.2 (hw1.1.2 K₂ hgt)
  set S_all := {p : ℕ × ℕ | p.1 ∈ C ∧ IsMaximalWalk (B0145 g) δ p.1 p.2}
  set S_topA := {p : ℕ × ℕ | p.1 ∈ C ∧ IsMaximalWalk (B0145 g) δ p.1 p.2 ∧ IsUpperStopA H g δ p.1 p.2 1}
  have hSall_fin : S_all.Finite := by
    have hfinB := B0145_finite hS
    have hinj : Set.InjOn Prod.fst S_all := by
      rintro ⟨h₁, K₁⟩ h1 ⟨h₂, K₂⟩ h2 (rfl : h₁ = h₂)
      exact Prod.ext rfl (hK_uniq h1.2 h2.2)
    have himg : Prod.fst '' S_all ⊆ B0145 g := by rintro _ ⟨p, hp, rfl⟩; exact hC.1 hp.1
    exact (hfinB.subset himg).of_finite_image hinj
  have hStopA_fin : S_topA.Finite := hSall_fin.subset (fun p hp => ⟨hp.1, hp.2.1⟩)
  have hStopA_le2 : S_topA.ncard ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ hStopA_fin.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card _ hStopA_fin]; omega
    obtain ⟨p1, hp1, p2, hp2, p3, hp3, hne12, hne13, hne23⟩ := Finset.two_lt_card.mp (by omega : 2 < hStopA_fin.toFinset.card)
    have hp1' := hStopA_fin.mem_toFinset.mp hp1
    have hp2' := hStopA_fin.mem_toFinset.mp hp2
    have hp3' := hStopA_fin.mem_toFinset.mp hp3
    have hf12 : p1.1 ≠ p2.1 := fun h => hne12 (Prod.ext h (hK_uniq hp1'.2.1 (h ▸ hp2'.2.1)))
    have hf13 : p1.1 ≠ p3.1 := fun h => hne13 (Prod.ext h (hK_uniq hp1'.2.1 (h ▸ hp3'.2.1)))
    have hf23 : p2.1 ≠ p3.1 := fun h => hne23 (Prod.ext h (hK_uniq hp2'.2.1 (h ▸ hp3'.2.1)))
    rcases Nat.lt_or_gt_of_ne hf12 with h12 | h21 <;>
    rcases Nat.lt_or_gt_of_ne hf13 with h13 | h31 <;>
    rcases Nat.lt_or_gt_of_ne hf23 with h23 | h32
    · exact hno3_topA hp1'.1 hp2'.1 hp3'.1 hp1'.2.1 hp2'.2.1 hp3'.2.1 hp1'.2.2 hp2'.2.2 hp3'.2.2 h12 h23
    · exact hno3_topA hp1'.1 hp3'.1 hp2'.1 hp1'.2.1 hp3'.2.1 hp2'.2.1 hp1'.2.2 hp3'.2.2 hp2'.2.2 h13 h32
    · omega
    · exact hno3_topA hp3'.1 hp1'.1 hp2'.1 hp3'.2.1 hp1'.2.1 hp2'.2.1 hp3'.2.2 hp1'.2.2 hp2'.2.2 h31 h12
    · exact hno3_topA hp2'.1 hp1'.1 hp3'.1 hp2'.2.1 hp1'.2.1 hp3'.2.1 hp2'.2.2 hp1'.2.2 hp3'.2.2 h21 h13
    · omega
    · exact hno3_topA hp2'.1 hp3'.1 hp1'.1 hp2'.2.1 hp3'.2.1 hp1'.2.1 hp2'.2.2 hp3'.2.2 hp1'.2.2 h23 h31
    · exact hno3_topA hp3'.1 hp2'.1 hp1'.1 hp3'.2.1 hp2'.2.1 hp1'.2.1 hp3'.2.2 hp2'.2.2 hp1'.2.2 h32 h21
  refine ⟨hStopA_le2, ?_⟩
  by_cases hne : hSall_fin.toFinset.Nonempty
  · obtain ⟨pmax, hpmax, hmax⟩ := hSall_fin.toFinset.exists_max_image Prod.fst hne
    have hsub : hSall_fin.toFinset.erase pmax ⊆ hStopA_fin.toFinset := by
      intro p hp
      obtain ⟨hpne, hpall⟩ := Finset.mem_erase.mp hp
      have hp' := hSall_fin.mem_toFinset.mp hpall
      have hpmax' := hSall_fin.mem_toFinset.mp hpmax
      have hlt : p.1 < pmax.1 := by
        have hle := hmax p hpall
        have hfne : p.1 ≠ pmax.1 := fun h => hpne (Prod.ext h (hK_uniq hp'.2 (h ▸ hpmax'.2)))
        omega
      exact hStopA_fin.mem_toFinset.mpr ⟨hp'.1, hp'.2, hpart2 C hC p.1 p.2 pmax.1 pmax.2 hp'.1 hpmax'.1 hp'.2 hpmax'.2 hlt⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hpmax] at hcard_le
    rw [Set.ncard_eq_toFinset_card _ hSall_fin]
    rw [Set.ncard_eq_toFinset_card _ hStopA_fin] at hStopA_le2
    omega
  · have he : S_all = ∅ := by
      rw [← hSall_fin.coe_toFinset]; simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp [he]

theorem lemma_4_4_gaplock_dn_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (C : Set ℕ) (hC : IsSameOrientChain g δ 0 2 C) :
    {p : ℕ × ℕ | p.1 ∈ C ∧ IsMaximalWalk (B0145 g) δ p.1 p.2 ∧
      IsLowerStopA H g δ p.1 1}.ncard ≤ 2 := by
  have hs0 : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hS.step 0
  have hs2 : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hS.step 2
  have hno3_botA : ∀ {h₁ K₁ h₂ K₂ h₃ K₃ : ℕ},
      h₁ ∈ C → h₂ ∈ C → h₃ ∈ C →
      IsMaximalWalk (B0145 g) δ h₁ K₁ → IsMaximalWalk (B0145 g) δ h₂ K₂ → IsMaximalWalk (B0145 g) δ h₃ K₃ →
      IsLowerStopA H g δ h₁ 1 → IsLowerStopA H g δ h₂ 1 → IsLowerStopA H g δ h₃ 1 →
      h₁ < h₂ → h₂ < h₃ → False := by
    intro h₁ K₁ h₂ K₂ h₃ K₃ hh1C hh2C hh3C hw1 hw2 hw3 hA1 hA2 hA3 h12 h23
    have hh1B := hC.1 hh1C; have hh2B := hC.1 hh2C; have hh3B := hC.1 hh3C
    obtain ⟨a₁, b₁, hr10, ha1, hb1⟩ := (B0145_reps hS hh1B).1
    obtain ⟨c₁, d₁, hr12, hc1, hd1⟩ := (B0145_reps hS hh1B).2
    obtain ⟨a₂, b₂, hr20, ha2, hb2⟩ := (B0145_reps hS hh2B).1
    obtain ⟨c₂, d₂, hr22, hc2, hd2⟩ := (B0145_reps hS hh2B).2
    obtain ⟨a₃, b₃, hr30, ha3, hb3⟩ := (B0145_reps hS hh3B).1
    obtain ⟨c₃, d₃, hr32, hc3, hd3⟩ := (B0145_reps hS hh3B).2
    have hsh12 := sameOrient_lt_shift hS hh1B hh2B h12 (hC.2.1 h₁ hh1C h₂ hh2C) hr10 hr12 hr20 hr22
    have hsh23 := sameOrient_lt_shift hS hh2B hh3B h23 (hC.2.1 h₂ hh2C h₃ hh3C) hr20 hr22 hr30 hr32
    set D₁₂ := a₁ - a₂; set D₂₃ := a₂ - a₃
    have hD12_ge2 : 2 ≤ D₁₂ := by
      by_contra hlt; have h1 : D₁₂ = 1 := by omega
      exact hw2.2.1 h₁ (by rw [hsh12.2.2.2.2.1, h1, one_mul]) hh1B
    have hD23_ge2 : 2 ≤ D₂₃ := by
      by_contra hlt; have h1 : D₂₃ = 1 := by omega
      exact hw3.2.1 h₂ (by rw [hsh23.2.2.2.2.1, h1, one_mul]) hh2B
    -- Bottom witness helper: `W̃_i = F - h_i + g 3 = β_i g 1 + ε_i g 5`, `W̃_i + δ ∉ H`
    have hW_ex : ∀ {h : ℕ}, h ∈ B0145 g → IsLowerStopA H g δ h 1 →
        ∃ β ε : ℕ, (β * g 1 + ε * g 5 : ℤ) = F - (h : ℤ) + g 3 ∧
          ¬ IntMem H ((β * g 1 + ε * g 5 : ℕ) + (δ : ℤ)) := by
      intro h hhB hA
      have hh_mem := (B0145_spec hS hhB).1
      have hh_no3 := (B0145_spec hS hhB).2.2.2.2.2.2.1
      obtain ⟨W, hWH, hWeq⟩ := hS.symmetric.complement_of_gap hh_no3
      have hWeq' : (W : ℤ) = F - (h : ℤ) + g 3 := by linarith only [hWeq]
      obtain ⟨mA, hmAH, hmAeq⟩ := hA
      have hmA_W : (mA : ℤ) + W = F - δ := by
        have hmAeq' : (mA : ℤ) = (h : ℤ) - δ - g 3 := hmAeq
        linarith only [hmAeq', hWeq']
      have hW_no_ev (j : Fin 3) : ¬ IntMem H ((W : ℤ) - g ⟨2 * j.val, by omega⟩) := by
        intro ⟨w, hwH, hweq⟩
        have hgen : IntMem H (g ⟨2 * j.val + 1, by omega⟩) := ⟨_, hS.gen_mem _, rfl⟩
        apply (hS.symmetric _).mp hgen
        have hst := hS.step j
        exact ⟨mA + w, H.add_mem hmAH hwH, by omega⟩
      have hW_no3 : ¬ IntMem H ((W : ℤ) - g 3) := by
        intro hm; apply (hS.symmetric _).mp hm; exact ⟨h, hh_mem, by omega⟩
      obtain ⟨yW, hyW⟩ := mem_S_UP_of_excludes_even hS hWH (hW_no_ev 0) (hW_no_ev 1) (hW_no_ev 2)
      have hyW1 : yW 1 = 0 := by
        by_contra hne; apply hW_no3
        refine ⟨yW 0 * g 1 + (yW 1 - 1) * g 3 + yW 2 * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 (yW 0) 0 (yW 1 - 1) 0 (yW 2), ?_⟩
        have h1 : yW 0 * g 1 + yW 1 * g 3 + yW 2 * g 5 = W := by simpa [dot3, gUp] using hyW
        have h2 : yW 1 * g 3 = (yW 1 - 1) * g 3 + g 3 := by
          have : yW 1 = (yW 1 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
      have hW_dot : yW 0 * g 1 + yW 2 * g 5 = W := by
        have h1 : yW 0 * g 1 + yW 1 * g 3 + yW 2 * g 5 = W := by simpa [dot3, gUp] using hyW
        rw [hyW1, zero_mul, add_zero] at h1; exact h1
      refine ⟨yW 0, yW 2, by rw [← hWeq']; exact_mod_cast hW_dot, ?_⟩
      intro hm; apply (hS.symmetric _).mp ⟨mA, hmAH, rfl⟩
      convert hm using 1; have : ((yW 0 * g 1 + yW 2 * g 5 : ℕ) : ℤ) = W := by exact_mod_cast hW_dot
      linarith only [this, hmA_W]
    obtain ⟨β₁, ε₁, hW1, hW1_no⟩ := hW_ex hh1B hA1
    obtain ⟨β₂, ε₂, hW2, hW2_no⟩ := hW_ex hh2B hA2
    obtain ⟨β₃, ε₃, hW3, hW3_no⟩ := hW_ex hh3B hA3
    have hW12 : ((β₁ : ℤ) - β₂) * g 1 + ((ε₁ : ℤ) - ε₂) * g 5 = (D₁₂ : ℤ) * δ := by
      have h12z : (h₂ : ℤ) = h₁ + (D₁₂ : ℤ) * δ := by exact_mod_cast hsh12.2.2.2.2.1
      push_cast at hW1 hW2; linarith only [hW1, hW2, h12z]
    have hW23 : ((β₂ : ℤ) - β₃) * g 1 + ((ε₂ : ℤ) - ε₃) * g 5 = (D₂₃ : ℤ) * δ := by
      have h23z : (h₃ : ℤ) = h₂ + (D₂₃ : ℤ) * δ := by exact_mod_cast hsh23.2.2.2.2.1
      push_cast at hW2 hW3; linarith only [hW2, hW3, h23z]
    -- `β₂ + ε₂ ≤ D₂₃ - 2` (else `W̃₃ + δ = W̃₂ - (D₂₃ - 1) δ ∈ H`)
    have hsum2 : β₂ + ε₂ ≤ D₂₃ - 2 := by
      by_contra hgt
      set r1 := min (D₂₃ - 1) β₂
      set r5 := (D₂₃ - 1) - r1
      apply hW3_no
      refine ⟨r1 * g 0 + (β₂ - r1) * g 1 + r5 * g 4 + (ε₂ - r5) * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS r1 (β₂ - r1) 0 0 r5 (ε₂ - r5), ?_⟩
      have _c0 : ((β₂ - r1 : ℕ) : ℤ) = (β₂ : ℤ) - r1 := by omega
      have _c1 : ((ε₂ - r5 : ℕ) : ℤ) = (ε₂ : ℤ) - r5 := by omega
      have _cr : (r5 : ℤ) = (D₂₃ : ℤ) - 1 - r1 := by omega
      push_cast; simp only [_c0, _c1, _cr, hs0, hs2] at hW23 ⊢
      ring_nf at hW23 ⊢; linarith only [hW23]
    -- `β₁ - β₂` and `ε₁ - ε₂` have opposite signs
    have h12_opp : (β₁ < β₂ ∧ ε₂ < ε₁) ∨ (β₂ < β₁ ∧ ε₁ < ε₂) := by
      have hg1 : (0 : ℤ) < g 1 := by exact_mod_cast hS.gen_pos 1
      have hg5 : (0 : ℤ) < g 5 := by exact_mod_cast hS.gen_pos 5
      have hδp : (0 : ℤ) < δ := by exact_mod_cast hS.hδ
      have hnot_le : ¬ (β₁ ≤ β₂ ∧ ε₁ ≤ ε₂) := by
        rintro ⟨h1, h2⟩
        have : ((β₁ : ℤ) - β₂) * g 1 ≤ 0 := by nlinarith only [h1, hg1]
        have : ((ε₁ : ℤ) - ε₂) * g 5 ≤ 0 := by nlinarith only [h2, hg5]
        have : (0 : ℤ) < (D₁₂ : ℤ) * δ := by nlinarith only [hD12_ge2, hδp]
        linarith only [hW12, ‹((β₁ : ℤ) - β₂) * g 1 ≤ 0›, ‹((ε₁ : ℤ) - ε₂) * g 5 ≤ 0›, ‹(0 : ℤ) < (D₁₂ : ℤ) * δ›]
      have hnot_ge : ¬ (β₂ ≤ β₁ ∧ ε₂ ≤ ε₁) := by
        rintro ⟨h1, h2⟩
        have hpos : 1 ≤ (β₁ - β₂) + (ε₁ - ε₂) := by
          by_contra hz; have : β₁ = β₂ := by omega
          have : ε₁ = ε₂ := by omega
          have : (0 : ℤ) < (D₁₂ : ℤ) * δ := by nlinarith only [hD12_ge2, hδp]
          rw [‹β₁ = β₂›, ‹ε₁ = ε₂›] at hW12; linarith only [hW12, this]
        have hnc2 := (B0145_spec hS hh2B).2.2.2.2.2.2.2
        by_cases hb_pos : 1 ≤ β₁ - β₂
        · apply hnc2 1 (by decide) 5 (by decide)
          refine ⟨(β₁ - β₂ - 1) * g 1 + c₁ * g 4 + (d₁ + (ε₁ - ε₂) - 1) * g 5,
            by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 (β₁ - β₂ - 1) 0 0 c₁ (d₁ + (ε₁ - ε₂) - 1), ?_⟩
          have e12 : (c₁ : ℤ) * g 4 + d₁ * g 5 = h₁ := by exact_mod_cast hr12.2.2
          have h12z : (h₂ : ℤ) = h₁ + (D₁₂ : ℤ) * δ := by exact_mod_cast hsh12.2.2.2.2.1
          have _c0 : ((β₁ - β₂ - 1 : ℕ) : ℤ) = (β₁ : ℤ) - β₂ - 1 := by omega
          have _c1 : ((d₁ + (ε₁ - ε₂) - 1 : ℕ) : ℤ) = (d₁ : ℤ) + ((ε₁ : ℤ) - ε₂) - 1 := by omega
          push_cast; simp only [_c0, _c1]; linarith only [e12, h12z, hW12]
        · have he_pos : 1 ≤ ε₁ - ε₂ := by omega
          apply hnc2 1 (by decide) 5 (by decide)
          refine ⟨a₁ * g 0 + (b₁ + (β₁ - β₂) - 1) * g 1 + (ε₁ - ε₂ - 1) * g 5,
            by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS a₁ (b₁ + (β₁ - β₂) - 1) 0 0 0 (ε₁ - ε₂ - 1), ?_⟩
          have e10 : (a₁ : ℤ) * g 0 + b₁ * g 1 = h₁ := by exact_mod_cast hr10.2.2
          have h12z : (h₂ : ℤ) = h₁ + (D₁₂ : ℤ) * δ := by exact_mod_cast hsh12.2.2.2.2.1
          have _c0 : ((b₁ + (β₁ - β₂) - 1 : ℕ) : ℤ) = (b₁ : ℤ) + ((β₁ : ℤ) - β₂) - 1 := by omega
          have _c1 : ((ε₁ - ε₂ - 1 : ℕ) : ℤ) = (ε₁ : ℤ) - ε₂ - 1 := by omega
          push_cast; simp only [_c0, _c1]; linarith only [e10, h12z, hW12]
      omega
    have hnc3 := (B0145_spec hS hh3B).2.2.2.2.2.2.2
    rcases h12_opp with ⟨hβ, hε⟩ | ⟨hβ, hε⟩
    · -- `p := β₂ - β₁ ∈ [1, D₂₃ - 2]`, `q := ε₁ - ε₂ ≥ 1`, `p g 1 + D₁₂ δ = q g 5`
      set p := β₂ - β₁; set q := ε₁ - ε₂
      by_cases hq : D₁₂ ≤ q
      · -- `p g 1 = D₁₂ g 4 + (q - D₁₂) g 5` -> substitute into `h₃ = a₃ g 0 + b₃ g 1` -> `(0, 4)` edge in `h₃`!
        apply hnc3 0 (by decide) 4 (by decide)
        refine ⟨(a₃ - 1) * g 0 + (b₃ - p) * g 1 + (D₁₂ - 1) * g 4 + (q - D₁₂) * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (a₃ - 1) (b₃ - p) 0 0 (D₁₂ - 1) (q - D₁₂), ?_⟩
        have e30 : (a₃ : ℤ) * g 0 + b₃ * g 1 = h₃ := by exact_mod_cast hr30.2.2
        have _c0 : ((a₃ - 1 : ℕ) : ℤ) = (a₃ : ℤ) - 1 := by omega
        have _c1 : ((b₃ - p : ℕ) : ℤ) = (b₃ : ℤ) - ((β₂ : ℤ) - β₁) := by omega
        have _c2 : ((D₁₂ - 1 : ℕ) : ℤ) = (D₁₂ : ℤ) - 1 := by omega
        have _c3 : ((q - D₁₂ : ℕ) : ℤ) = (ε₁ : ℤ) - ε₂ - D₁₂ := by omega
        push_cast; simp only [_c0, _c1, _c2, _c3, hs2] at hW12 ⊢; ring_nf at hW12 ⊢; linarith only [e30, hW12]
      · -- `q < D₁₂`: `s := D₁₂ - q ≥ 1`, `(p + s) g 1 = s g 0 + q g 4` -> `(0, 4)` edge in `h₃`!
        set s := D₁₂ - q
        apply hnc3 0 (by decide) 4 (by decide)
        refine ⟨(a₃ + s - 1) * g 0 + (b₃ - (p + s)) * g 1 + (q - 1) * g 4,
          by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (a₃ + s - 1) (b₃ - (p + s)) 0 0 (q - 1) 0, ?_⟩
        have e30 : (a₃ : ℤ) * g 0 + b₃ * g 1 = h₃ := by exact_mod_cast hr30.2.2
        have _c0 : ((a₃ + s - 1 : ℕ) : ℤ) = (a₃ : ℤ) + ((D₁₂ : ℤ) - ((ε₁ : ℤ) - ε₂)) - 1 := by omega
        have _c1 : ((b₃ - (p + s) : ℕ) : ℤ) = (b₃ : ℤ) - ((β₂ : ℤ) - β₁) - ((D₁₂ : ℤ) - ((ε₁ : ℤ) - ε₂)) := by omega
        have _c2 : ((q - 1 : ℕ) : ℤ) = (ε₁ : ℤ) - ε₂ - 1 := by omega
        push_cast; simp only [_c0, _c1, _c2, hs0, hs2] at e30 hW12 ⊢; ring_nf at e30 hW12 ⊢; linarith only [e30, hW12]
    · -- Mirror: `q := ε₂ - ε₁ ∈ [1, D₂₃ - 2]`, `p := β₁ - β₂ ≥ 1`, `q g 5 + D₁₂ δ = p g 1`
      set q := ε₂ - ε₁; set p := β₁ - β₂
      by_cases hp : D₁₂ ≤ p
      · apply hnc3 0 (by decide) 4 (by decide)
        refine ⟨(D₁₂ - 1) * g 0 + (p - D₁₂) * g 1 + (c₃ - 1) * g 4 + (d₃ - q) * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (D₁₂ - 1) (p - D₁₂) 0 0 (c₃ - 1) (d₃ - q), ?_⟩
        have e32 : (c₃ : ℤ) * g 4 + d₃ * g 5 = h₃ := by exact_mod_cast hr32.2.2
        have _c0 : ((D₁₂ - 1 : ℕ) : ℤ) = (D₁₂ : ℤ) - 1 := by omega
        have _c1 : ((p - D₁₂ : ℕ) : ℤ) = (β₁ : ℤ) - β₂ - D₁₂ := by omega
        have _c2 : ((c₃ - 1 : ℕ) : ℤ) = (c₃ : ℤ) - 1 := by omega
        have _c3 : ((d₃ - q : ℕ) : ℤ) = (d₃ : ℤ) - ((ε₂ : ℤ) - ε₁) := by omega
        push_cast; simp only [_c0, _c1, _c2, _c3, hs0] at hW12 ⊢; ring_nf at hW12 ⊢; linarith only [e32, hW12]
      · set s := D₁₂ - p
        apply hnc3 0 (by decide) 4 (by decide)
        refine ⟨(p - 1) * g 0 + (c₃ + s - 1) * g 4 + (d₃ - (q + s)) * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (p - 1) 0 0 0 (c₃ + s - 1) (d₃ - (q + s)), ?_⟩
        have e32 : (c₃ : ℤ) * g 4 + d₃ * g 5 = h₃ := by exact_mod_cast hr32.2.2
        have _c0 : ((p - 1 : ℕ) : ℤ) = (β₁ : ℤ) - β₂ - 1 := by omega
        have _c1 : ((c₃ + s - 1 : ℕ) : ℤ) = (c₃ : ℤ) + ((D₁₂ : ℤ) - ((β₁ : ℤ) - β₂)) - 1 := by omega
        have _c2 : ((d₃ - (q + s) : ℕ) : ℤ) = (d₃ : ℤ) - ((ε₂ : ℤ) - ε₁) - ((D₁₂ : ℤ) - ((β₁ : ℤ) - β₂)) := by omega
        push_cast; simp only [_c0, _c1, _c2, hs0, hs2] at e32 hW12 ⊢; ring_nf at e32 hW12 ⊢; linarith only [e32, hW12]
  have hK_uniq : ∀ {h K₁ K₂ : ℕ}, IsMaximalWalk (B0145 g) δ h K₁ → IsMaximalWalk (B0145 g) δ h K₂ → K₁ = K₂ := by
    intro h K₁ K₂ hw1 hw2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hw1.2.2 (hw2.1.2 K₁ hlt)
    · exact hw2.2.2 (hw1.1.2 K₂ hgt)
  set S_botA := {p : ℕ × ℕ | p.1 ∈ C ∧ IsMaximalWalk (B0145 g) δ p.1 p.2 ∧ IsLowerStopA H g δ p.1 1}
  have hSbotA_fin : S_botA.Finite := by
    have hfinB := B0145_finite hS
    have hinj : Set.InjOn Prod.fst S_botA := by
      rintro ⟨h₁, K₁⟩ h1 ⟨h₂, K₂⟩ h2 (rfl : h₁ = h₂)
      exact Prod.ext rfl (hK_uniq h1.2.1 h2.2.1)
    have himg : Prod.fst '' S_botA ⊆ B0145 g := by rintro _ ⟨p, hp, rfl⟩; exact hC.1 hp.1
    exact (hfinB.subset himg).of_finite_image hinj
  by_contra hgt
  have h3 : 3 ≤ hSbotA_fin.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hSbotA_fin]; omega
  obtain ⟨p1, hp1, p2, hp2, p3, hp3, hne12, hne13, hne23⟩ := Finset.two_lt_card.mp (by omega : 2 < hSbotA_fin.toFinset.card)
  have hp1' := hSbotA_fin.mem_toFinset.mp hp1
  have hp2' := hSbotA_fin.mem_toFinset.mp hp2
  have hp3' := hSbotA_fin.mem_toFinset.mp hp3
  have hf12 : p1.1 ≠ p2.1 := fun h => hne12 (Prod.ext h (hK_uniq hp1'.2.1 (h ▸ hp2'.2.1)))
  have hf13 : p1.1 ≠ p3.1 := fun h => hne13 (Prod.ext h (hK_uniq hp1'.2.1 (h ▸ hp3'.2.1)))
  have hf23 : p2.1 ≠ p3.1 := fun h => hne23 (Prod.ext h (hK_uniq hp2'.2.1 (h ▸ hp3'.2.1)))
  rcases Nat.lt_or_gt_of_ne hf12 with h12 | h21 <;>
  rcases Nat.lt_or_gt_of_ne hf13 with h13 | h31 <;>
  rcases Nat.lt_or_gt_of_ne hf23 with h23 | h32
  · exact hno3_botA hp1'.1 hp2'.1 hp3'.1 hp1'.2.1 hp2'.2.1 hp3'.2.1 hp1'.2.2 hp2'.2.2 hp3'.2.2 h12 h23
  · exact hno3_botA hp1'.1 hp3'.1 hp2'.1 hp1'.2.1 hp3'.2.1 hp2'.2.1 hp1'.2.2 hp3'.2.2 hp2'.2.2 h13 h32
  · omega
  · exact hno3_botA hp3'.1 hp1'.1 hp2'.1 hp3'.2.1 hp1'.2.1 hp2'.2.1 hp3'.2.2 hp1'.2.2 hp2'.2.2 h31 h12
  · exact hno3_botA hp2'.1 hp1'.1 hp3'.1 hp2'.2.1 hp1'.2.1 hp3'.2.1 hp2'.2.2 hp1'.2.2 hp3'.2.2 h21 h13
  · omega
  · exact hno3_botA hp2'.1 hp3'.1 hp1'.1 hp2'.2.1 hp3'.2.1 hp1'.2.1 hp2'.2.2 hp3'.2.2 hp1'.2.2 h23 h31
  · exact hno3_botA hp3'.1 hp2'.1 hp1'.1 hp3'.2.1 hp2'.2.1 hp1'.2.1 hp3'.2.2 hp2'.2.2 hp1'.2.2 h32 h21

/-- Generalized Lemma 4.1 (Same-Orientation Walk Lock) for any two distinct matched pairs `i ≠ j`
and arbitrary unwrapped `h, h'` satisfying the relaxed inter-pair edge hypotheses. -/
theorem lemma_4_1_walklock_general_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {i j : Fin 3} (_hij : i ≠ j)
    {h h' a b c d a' b' c' d' : ℕ}
    (hab : IsUnwrappedRep6 g i h a b) (hcd : IsUnwrappedRep6 g j h c d)
    (hab' : IsUnwrappedRep6 g i h' a' b') (hcd' : IsUnwrappedRep6 g j h' c' d')
    (ha' : 1 ≤ a') (ha : a' < a) (hb : b < b')
    (hc' : 1 ≤ c') (hc : c' < c) (hd : d < d')
    (hno_h : ∀ u ∈ matchedPair i, ∀ v ∈ matchedPair j, ¬ IntMem H ((h : ℤ) - g u - g v))
    (hno_h'_nonup :
      ¬ IntMem H ((h' : ℤ) - g ⟨2 * i.val, by omega⟩ - g ⟨2 * j.val, by omega⟩) ∧
      ¬ IntMem H ((h' : ℤ) - g ⟨2 * i.val, by omega⟩ - g ⟨2 * j.val + 1, by omega⟩) ∧
      ¬ IntMem H ((h' : ℤ) - g ⟨2 * i.val + 1, by omega⟩ - g ⟨2 * j.val, by omega⟩))
    (_hno_h'_up : (b = 0 ∨ d = 0) →
      ¬ IntMem H ((h' : ℤ) - g ⟨2 * i.val + 1, by omega⟩ - g ⟨2 * j.val + 1, by omega⟩)) :
    h' = h + (a - a') * δ ∧ a - a' = c - c' := by
  let i0 : Fin 6 := ⟨2 * i.val, by omega⟩
  let i1 : Fin 6 := ⟨2 * i.val + 1, by omega⟩
  let j0 : Fin 6 := ⟨2 * j.val, by omega⟩
  let j1 : Fin 6 := ⟨2 * j.val + 1, by omega⟩
  have hsi : (g i1 : ℤ) = g i0 + δ := by exact_mod_cast hS.step i
  have hsj : (g j1 : ℤ) = g j0 + δ := by exact_mod_cast hS.step j
  have hmem3 : ∀ (u1 u2 u3 : ℕ) (k1 k2 k3 : Fin 6),
      u1 * g k1 + u2 * g k2 + u3 * g k3 ∈ H := fun u1 u2 u3 k1 k2 k3 =>
    H.add_mem (H.add_mem (H.nsmul_mem (hS.gen_mem k1) u1) (H.nsmul_mem (hS.gen_mem k2) u2))
      (H.nsmul_mem (hS.gen_mem k3) u3)
  set k₁ := a - a'; set k₂ := b' - b; set m₁ := c - c'; set m₂ := d' - d
  have e0 : (a : ℤ) * g i0 + b * g i1 = h := by exact_mod_cast hab.2.2
  have e2 : (c : ℤ) * g j0 + d * g j1 = h := by exact_mod_cast hcd.2.2
  have e0' : (a' : ℤ) * g i0 + b' * g i1 = h' := by exact_mod_cast hab'.2.2
  have e2' : (c' : ℤ) * g j0 + d' * g j1 = h' := by exact_mod_cast hcd'.2.2
  have hdiff0 : (h' : ℤ) - h = (k₂ : ℤ) * g i1 - k₁ * g i0 := by
    have _c1 : (k₁ : ℤ) = (a : ℤ) - a' := by omega
    have _c2 : (k₂ : ℤ) = (b' : ℤ) - b := by omega
    rw [_c1, _c2]; linarith only [e0, e0']
  have hdiff2 : (h' : ℤ) - h = (m₂ : ℤ) * g j1 - m₁ * g j0 := by
    have _c1 : (m₁ : ℤ) = (c : ℤ) - c' := by omega
    have _c2 : (m₂ : ℤ) = (d' : ℤ) - d := by omega
    rw [_c1, _c2]; linarith only [e2, e2']
  have hno_h_00 : ¬ IntMem H ((h : ℤ) - g i0 - g j0) :=
    hno_h i0 (Finset.mem_insert_self _ _) j0 (Finset.mem_insert_self _ _)
  have hkeq : k₁ = k₂ ∧ m₁ = m₂ := by
    by_contra hne
    by_cases h1 : k₁ < k₂ ∧ m₁ < m₂
    · by_cases hkc : k₁ < c
      · apply hno_h'_nonup.2.2
        refine ⟨(k₂ - k₁ - 1) * g i1 + (c - k₁ - 1) * g j0 + (d + k₁) * g j1,
          hmem3 _ _ _ i1 j0 j1, ?_⟩
        have _c0 : ((k₂ - k₁ - 1 : ℕ) : ℤ) = (k₂ : ℤ) - k₁ - 1 := by omega
        have _c1 : ((c - k₁ - 1 : ℕ) : ℤ) = (c : ℤ) - k₁ - 1 := by omega
        change (((k₂ - k₁ - 1) * g i1 + (c - k₁ - 1) * g j0 + (d + k₁) * g j1 : ℕ) : ℤ) = (h' : ℤ) - g i1 - g j0
        push_cast; simp only [_c0, _c1, hsi, hsj] at hdiff0 e2 ⊢
        ring_nf at hdiff0 e2 ⊢; linarith only [hdiff0, e2]
      · have hma : m₁ < a := by omega
        apply hno_h'_nonup.2.1
        refine ⟨(a - m₁ - 1) * g i0 + (b + m₁) * g i1 + (m₂ - m₁ - 1) * g j1,
          hmem3 _ _ _ i0 i1 j1, ?_⟩
        have _c0 : ((a - m₁ - 1 : ℕ) : ℤ) = (a : ℤ) - m₁ - 1 := by omega
        have _c1 : ((m₂ - m₁ - 1 : ℕ) : ℤ) = (m₂ : ℤ) - m₁ - 1 := by omega
        change (((a - m₁ - 1) * g i0 + (b + m₁) * g i1 + (m₂ - m₁ - 1) * g j1 : ℕ) : ℤ) = (h' : ℤ) - g i0 - g j1
        push_cast; simp only [_c0, _c1, hsi, hsj] at hdiff2 e0 ⊢
        ring_nf at hdiff2 e0 ⊢; linarith only [hdiff2, e0]
    · by_cases h2 : k₂ < k₁ ∧ m₂ < m₁
      · by_cases hkd : k₂ ≤ d'
        · apply hno_h_00
          refine ⟨(k₁ - k₂ - 1) * g i0 + (c' + k₂ - 1) * g j0 + (d' - k₂) * g j1,
            hmem3 _ _ _ i0 j0 j1, ?_⟩
          have _c0 : ((k₁ - k₂ - 1 : ℕ) : ℤ) = (k₁ : ℤ) - k₂ - 1 := by omega
          have _c1 : ((c' + k₂ - 1 : ℕ) : ℤ) = (c' : ℤ) + k₂ - 1 := by omega
          have _c2 : ((d' - k₂ : ℕ) : ℤ) = (d' : ℤ) - k₂ := by omega
          push_cast; simp only [_c0, _c1, _c2, hsi, hsj] at hdiff0 e2' ⊢
          ring_nf at hdiff0 e2' ⊢; linarith only [hdiff0, e2']
        · have hmb : m₂ ≤ b' := by omega
          apply hno_h_00
          refine ⟨(a' + m₂ - 1) * g i0 + (b' - m₂) * g i1 + (m₁ - m₂ - 1) * g j0,
            hmem3 _ _ _ i0 i1 j0, ?_⟩
          have _c0 : ((a' + m₂ - 1 : ℕ) : ℤ) = (a' : ℤ) + m₂ - 1 := by omega
          have _c1 : ((b' - m₂ : ℕ) : ℤ) = (b' : ℤ) - m₂ := by omega
          have _c2 : ((m₁ - m₂ - 1 : ℕ) : ℤ) = (m₁ : ℤ) - m₂ - 1 := by omega
          push_cast; simp only [_c0, _c1, _c2, hsi, hsj] at hdiff2 e0' ⊢
          ring_nf at hdiff2 e0' ⊢; linarith only [hdiff2, e0']
      · by_cases h3 : k₁ ≤ k₂ ∧ m₂ ≤ m₁
        · have hδ_rel : ((m₂ : ℤ) - k₁) * δ = ((k₂ - k₁ : ℕ) : ℤ) * g i1 + ((m₁ - m₂ : ℕ) : ℤ) * g j0 := by
            have _c1 : ((k₂ - k₁ : ℕ) : ℤ) = (k₂ : ℤ) - k₁ := by omega
            have _c2 : ((m₁ - m₂ : ℕ) : ℤ) = (m₁ : ℤ) - m₂ := by omega
            rw [_c1, _c2]; simp only [hsi, hsj] at hdiff0 hdiff2 ⊢
            ring_nf at hdiff0 hdiff2 ⊢; linarith only [hdiff0, hdiff2]
          have hpos : (0 : ℤ) < ((m₂ : ℤ) - k₁) * δ := by
            have hg1 := hS.gen_pos i1; have hg4 := hS.gen_pos j0
            by_cases hk : k₁ < k₂
            · have : (0 : ℤ) < ((k₂ - k₁ : ℕ) : ℤ) * g i1 := mul_pos (by omega) (by exact_mod_cast hg1)
              have : (0 : ℤ) ≤ ((m₁ - m₂ : ℕ) : ℤ) * g j0 := by positivity
              linarith only [hδ_rel, ‹(0 : ℤ) < _›, ‹(0 : ℤ) ≤ _›]
            · have hm : m₂ < m₁ := by omega
              have : (0 : ℤ) ≤ ((k₂ - k₁ : ℕ) : ℤ) * g i1 := by positivity
              have : (0 : ℤ) < ((m₁ - m₂ : ℕ) : ℤ) * g j0 := mul_pos (by omega) (by exact_mod_cast hg4)
              linarith only [hδ_rel, ‹(0 : ℤ) ≤ _›, ‹(0 : ℤ) < _›]
          have hm2_gt : k₁ < m₂ := by
            have hδp : (0 : ℤ) < δ := by exact_mod_cast hS.hδ
            by_contra hle; have : ((m₂ : ℤ) - k₁) * δ ≤ 0 := by nlinarith only [hle, hδp]
            linarith only [hpos, this]
          by_cases hk : k₁ < k₂
          · apply hno_h'_nonup.2.2
            refine ⟨(k₂ - k₁ - 1) * g i1 + (c' + (m₁ - k₁) - 1) * g j0 + (d' - (m₂ - k₁)) * g j1,
              hmem3 _ _ _ i1 j0 j1, ?_⟩
            have _c0 : ((k₂ - k₁ - 1 : ℕ) : ℤ) = (k₂ : ℤ) - k₁ - 1 := by omega
            have _c2 : ((c' + (m₁ - k₁) - 1 : ℕ) : ℤ) = (c' : ℤ) + ((m₁ : ℤ) - k₁) - 1 := by omega
            have _c3 : ((d' - (m₂ - k₁) : ℕ) : ℤ) = (d' : ℤ) - ((m₂ : ℤ) - k₁) := by omega
            have _c4 : ((k₂ - k₁ : ℕ) : ℤ) = (k₂ : ℤ) - k₁ := by omega
            have _c5 : ((m₁ - m₂ : ℕ) : ℤ) = (m₁ : ℤ) - m₂ := by omega
            rw [_c4, _c5] at hδ_rel
            change (((k₂ - k₁ - 1) * g i1 + (c' + (m₁ - k₁) - 1) * g j0 + (d' - (m₂ - k₁)) * g j1 : ℕ) : ℤ) =
              (h' : ℤ) - g i1 - g j0
            push_cast; simp only [_c0, _c2, _c3, hsi, hsj] at hδ_rel e2' ⊢
            ring_nf at hδ_rel e2' ⊢; linarith only [hδ_rel, e2']
          · have hk_eq : k₁ = k₂ := by omega
            have hmul : ((m₁ - k₁ : ℕ) : ℤ) * g j0 = ((m₂ - k₁ : ℕ) : ℤ) * g j1 := by
              have _c1 : ((m₁ - k₁ : ℕ) : ℤ) = (m₁ : ℤ) - k₁ := by omega
              have _c2 : ((m₂ - k₁ : ℕ) : ℤ) = (m₂ : ℤ) - k₁ := by omega
              have _c5 : ((m₁ - m₂ : ℕ) : ℤ) = (m₁ : ℤ) - m₂ := by omega
              have _c6 : (k₁ : ℤ) = (k₂ : ℤ) := by exact_mod_cast hk_eq
              have _c7 : ((k₂ - k₁ : ℕ) : ℤ) = 0 := by omega
              rw [_c7, _c5, zero_mul, zero_add] at hδ_rel
              rw [_c1, _c2]; simp only [hsj]; rw [_c6] at hδ_rel ⊢; linarith only [hδ_rel]
            obtain ⟨t, _, ht2⟩ := cLo_cHi_dvd_of_mul_eq hS j hmul
            have hchi_pos : (0 : ℤ) < cHi6 g j := by exact_mod_cast cHi_pos (k := 3) hS j
            have hsub_pos : (1 : ℤ) ≤ ((m₂ - k₁ : ℕ) : ℤ) := by omega
            have ht_pos : 1 ≤ t := by nlinarith only [ht2, hsub_pos, hchi_pos]
            have hd'_lt : d' < cHi6 g j := hcd'.2.1
            have hsub_lt : ((m₂ - k₁ : ℕ) : ℤ) < (cHi6 g j : ℤ) := by omega
            nlinarith only [ht2, ht_pos, hsub_lt, hchi_pos]
        · have h4 : k₂ ≤ k₁ ∧ m₁ ≤ m₂ := by omega
          have hδ_rel : ((k₂ : ℤ) - m₁) * δ = ((m₂ - m₁ : ℕ) : ℤ) * g j1 + ((k₁ - k₂ : ℕ) : ℤ) * g i0 := by
            have _c1 : ((m₂ - m₁ : ℕ) : ℤ) = (m₂ : ℤ) - m₁ := by omega
            have _c2 : ((k₁ - k₂ : ℕ) : ℤ) = (k₁ : ℤ) - k₂ := by omega
            rw [_c1, _c2]; simp only [hsi, hsj] at hdiff0 hdiff2 ⊢
            ring_nf at hdiff0 hdiff2 ⊢; linarith only [hdiff0, hdiff2]
          have hpos : (0 : ℤ) < ((k₂ : ℤ) - m₁) * δ := by
            have hg0 := hS.gen_pos i0; have hg5 := hS.gen_pos j1
            by_cases hm : m₁ < m₂
            · have : (0 : ℤ) < ((m₂ - m₁ : ℕ) : ℤ) * g j1 := mul_pos (by omega) (by exact_mod_cast hg5)
              have : (0 : ℤ) ≤ ((k₁ - k₂ : ℕ) : ℤ) * g i0 := by positivity
              linarith only [hδ_rel, ‹(0 : ℤ) < _›, ‹(0 : ℤ) ≤ _›]
            · have hk : k₂ < k₁ := by omega
              have : (0 : ℤ) ≤ ((m₂ - m₁ : ℕ) : ℤ) * g j1 := by positivity
              have : (0 : ℤ) < ((k₁ - k₂ : ℕ) : ℤ) * g i0 := mul_pos (by omega) (by exact_mod_cast hg0)
              linarith only [hδ_rel, ‹(0 : ℤ) ≤ _›, ‹(0 : ℤ) < _›]
          have hk2_gt : m₁ < k₂ := by
            have hδp : (0 : ℤ) < δ := by exact_mod_cast hS.hδ
            by_contra hle; have : ((k₂ : ℤ) - m₁) * δ ≤ 0 := by nlinarith only [hle, hδp]
            linarith only [hpos, this]
          by_cases hm : m₁ < m₂
          · apply hno_h'_nonup.2.1
            refine ⟨(a' + (k₁ - m₁) - 1) * g i0 + (b' - (k₂ - m₁)) * g i1 + (m₂ - m₁ - 1) * g j1,
              hmem3 _ _ _ i0 i1 j1, ?_⟩
            have _c0 : ((m₂ - m₁ - 1 : ℕ) : ℤ) = (m₂ : ℤ) - m₁ - 1 := by omega
            have _c2 : ((a' + (k₁ - m₁) - 1 : ℕ) : ℤ) = (a' : ℤ) + ((k₁ : ℤ) - m₁) - 1 := by omega
            have _c3 : ((b' - (k₂ - m₁) : ℕ) : ℤ) = (b' : ℤ) - ((k₂ : ℤ) - m₁) := by omega
            have _c4 : ((m₂ - m₁ : ℕ) : ℤ) = (m₂ : ℤ) - m₁ := by omega
            have _c5 : ((k₁ - k₂ : ℕ) : ℤ) = (k₁ : ℤ) - k₂ := by omega
            rw [_c4, _c5] at hδ_rel
            change (((a' + (k₁ - m₁) - 1) * g i0 + (b' - (k₂ - m₁)) * g i1 + (m₂ - m₁ - 1) * g j1 : ℕ) : ℤ) =
              (h' : ℤ) - g i0 - g j1
            push_cast; simp only [_c0, _c2, _c3, hsi, hsj] at hδ_rel e0' ⊢
            ring_nf at hδ_rel e0' ⊢; linarith only [hδ_rel, e0']
          · have hm_eq : m₁ = m₂ := by omega
            have hmul : ((k₁ - m₁ : ℕ) : ℤ) * g i0 = ((k₂ - m₁ : ℕ) : ℤ) * g i1 := by
              have _c1 : ((k₁ - m₁ : ℕ) : ℤ) = (k₁ : ℤ) - m₁ := by omega
              have _c2 : ((k₂ - m₁ : ℕ) : ℤ) = (k₂ : ℤ) - m₁ := by omega
              have _c5 : ((k₁ - k₂ : ℕ) : ℤ) = (k₁ : ℤ) - k₂ := by omega
              have _c6 : (m₁ : ℤ) = (m₂ : ℤ) := by exact_mod_cast hm_eq
              have _c7 : ((m₂ - m₁ : ℕ) : ℤ) = 0 := by omega
              rw [_c7, _c5, zero_mul, zero_add] at hδ_rel
              rw [_c1, _c2]; simp only [hsi]; rw [_c6] at hδ_rel ⊢; linarith only [hδ_rel]
            obtain ⟨t, _, ht2⟩ := cLo_cHi_dvd_of_mul_eq hS i hmul
            have hchi_pos : (0 : ℤ) < cHi6 g i := by exact_mod_cast cHi_pos (k := 3) hS i
            have hsub_pos : (1 : ℤ) ≤ ((k₂ - m₁ : ℕ) : ℤ) := by omega
            have ht_pos : 1 ≤ t := by nlinarith only [ht2, hsub_pos, hchi_pos]
            have hb'_lt : b' < cHi6 g i := hab'.2.1
            have hsub_lt : ((k₂ - m₁ : ℕ) : ℤ) < (cHi6 g i : ℤ) := by omega
            nlinarith only [ht2, ht_pos, hsub_lt, hchi_pos]
  have h1 : (h' : ℤ) - h = (k₁ : ℤ) * δ := by
    rw [hdiff0, hkeq.1, hsi]; ring
  have h2 : (h' : ℤ) - h = (m₁ : ℤ) * δ := by
    rw [hdiff2, hkeq.2, hsj]; ring
  have hk_m : k₁ = m₁ := by
    have hδp : (0 : ℤ) < δ := by exact_mod_cast hS.hδ
    have : ((k₁ : ℤ) - m₁) * δ = 0 := by linarith only [h1, h2]
    have : (k₁ : ℤ) = m₁ := by nlinarith only [this, hδp]
    exact_mod_cast this
  exact ⟨by exact_mod_cast (by linarith only [h1] : (h' : ℤ) = h + k₁ * δ), hk_m⟩

end BresinskyB.Proofs.Sec4
