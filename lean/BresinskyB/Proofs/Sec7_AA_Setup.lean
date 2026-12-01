/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import BresinskyB.Proofs.Sec6_NonAA
public import BresinskyB.Proofs.Witnesses
import all Bresinsky.GeneratorGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Section 7: Double-Stopped (`AA`) Walks (`K ≤ 3`)

Proves Lemma 7.1 (`lem:aa_setup`), Proposition 7.2 (`prop:aa_interior`),
Lemma 7.3 (`lem:aa_uxkill_eta0`), Lemma 7.4 (`lem:aa_xjump_g2`),
Lemma 7.5 (`lem:aa_g0_g4`), Lemma 7.6 (`lem:boundary_sat`), and the universal
upper bound of Theorem 7.7 (`thm:aa_sharp`, `K ≤ 3`).
-/

@[expose] public section

namespace BresinskyB.Proofs.Sec7

open Bresinsky BresinskyB BresinskyB.Proofs BresinskyB.Proofs.Sec6

/-! ### Local `B0145` and `AAWalkData` basic helpers -/

theorem linComb_mem {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (x0 x1 x2 x3 x4 x5 : ℕ) :
    x0 * g 0 + x1 * g 1 + x2 * g 2 + x3 * g 3 + x4 * g 4 + x5 * g 5 ∈ H :=
  H.add_mem (H.add_mem (H.add_mem (H.add_mem (H.add_mem
    (H.nsmul_mem (hS.gen_mem 0) x0) (H.nsmul_mem (hS.gen_mem 1) x1))
    (H.nsmul_mem (hS.gen_mem 2) x2)) (H.nsmul_mem (hS.gen_mem 3) x3))
    (H.nsmul_mem (hS.gen_mem 4) x4)) (H.nsmul_mem (hS.gen_mem 5) x5)

theorem pair_lin_mem {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (u v : Fin 6) (a b : ℕ) :
    a * g u + b * g v ∈ H :=
  H.add_mem (H.nsmul_mem (hS.gen_mem u) a) (H.nsmul_mem (hS.gen_mem v) b)

theorem gUp_pos {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) : ∀ i : Fin 3, 0 < gUp g i :=
  fun i => by fin_cases i <;> exact hS.gen_pos _

theorem gDn_pos {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) : ∀ i : Fin 3, 0 < gDn g i :=
  fun i => by fin_cases i <;> exact hS.gen_pos _

theorem gUp_min {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
    ∀ i : Fin 3, gUp g i ∉ AddSubmonoid.closure (gUp g '' {j : Fin 3 | j ≠ i}) := by
  intro i hm
  have hsub : gUp g '' {j : Fin 3 | j ≠ i} ⊆ g '' {k : Fin 6 | k ≠ ⟨2 * i.val + 1, by omega⟩} := by
    rintro _ ⟨j, hj, rfl⟩
    refine ⟨⟨2 * j.val + 1, by omega⟩, fun heq => hj (Fin.ext (by have h := congrArg Fin.val heq; simp at h; omega)), ?_⟩
    fin_cases j <;> rfl
  have hm' : g ⟨2 * i.val + 1, by omega⟩ ∈ AddSubmonoid.closure (g '' {k : Fin 6 | k ≠ ⟨2 * i.val + 1, by omega⟩}) := by
    have : gUp g i = g ⟨2 * i.val + 1, by omega⟩ := by fin_cases i <;> rfl
    rw [← this]; exact AddSubmonoid.closure_mono hsub hm
  exact hS.gen_not_mem_others ⟨2 * i.val + 1, by omega⟩ hm'

theorem gDn_min {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
    ∀ i : Fin 3, gDn g i ∉ AddSubmonoid.closure (gDn g '' {j : Fin 3 | j ≠ i}) := by
  intro i hm
  have hsub : gDn g '' {j : Fin 3 | j ≠ i} ⊆ g '' {k : Fin 6 | k ≠ ⟨2 * i.val, by omega⟩} := by
    rintro _ ⟨j, hj, rfl⟩
    refine ⟨⟨2 * j.val, by omega⟩, fun heq => hj (Fin.ext (by have h := congrArg Fin.val heq; simp at h; omega)), ?_⟩
    fin_cases j <;> rfl
  have hm' : g ⟨2 * i.val, by omega⟩ ∈ AddSubmonoid.closure (g '' {k : Fin 6 | k ≠ ⟨2 * i.val, by omega⟩}) := by
    have : gDn g i = g ⟨2 * i.val, by omega⟩ := by fin_cases i <;> rfl
    rw [← this]; exact AddSubmonoid.closure_mono hsub hm
  exact hS.gen_not_mem_others ⟨2 * i.val, by omega⟩ hm'

theorem B0145_spec' {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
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
    obtain ⟨m, hm, hmeq⟩ := hv0; have : h = m + g 0 := by omega
    rw [this]; exact H.add_mem hm (hS.gen_mem 0)
  have hno2 : ¬ IntMem H ((h : ℤ) - g 2) := by
    rw [← hS.generates]; apply not_mem_rosales_of_not_in_compPartition
    intro A hA; rw [show compPartition g h = {matchedPair 0, matchedPair 2} from hh] at hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA; rcases hA with rfl | rfl <;> decide
  have hno3 : ¬ IntMem H ((h : ℤ) - g 3) := by
    rw [← hS.generates]; apply not_mem_rosales_of_not_in_compPartition
    intro A hA; rw [show compPartition g h = {matchedPair 0, matchedPair 2} from hh] at hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA; rcases hA with rfl | rfl <;> decide
  have hnc : ∀ u ∈ matchedPair 0, ∀ v ∈ matchedPair 2, ¬ IntMem H ((h : ℤ) - g u - g v) := by
    intro u hu v hv hm
    have hne : u ≠ v := by
      simp only [matchedPair, matchedPairK, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
    apply no_edge_between_distinct_comps hp0 hp2 (by decide) hu hv
    exact ⟨hne, by rw [signedDivisorFace_pair_iff _ g h hne, hS.generates]; exact hm⟩
  exact ⟨hh_mem, hv0, hv1, hv4, hv5, hno2, hno3, hnc⟩

theorem B0145_reps' {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hh : h ∈ B0145 g) :
    (∃ a b : ℕ, IsUnwrappedRep6 g 0 h a b ∧ 1 ≤ a ∧ 1 ≤ b) ∧
    (∃ c d : ℕ, IsUnwrappedRep6 g 2 h c d ∧ 1 ≤ c ∧ 1 ≤ d) ∧
    (∃ x γ η : ℕ, (x : ℤ) = W05 g F h ∧ IsUnwrappedRep6 g 1 x γ η) := by
  obtain ⟨⟨⟨a, b⟩, hab, _⟩, ⟨⟨c, d⟩, hcd, _⟩, ⟨x, hx, ⟨γ, η⟩, hγη, _⟩⟩ :=
    (corollary_2_3_nowrap_x_proved hS).2.1 h hh
  exact ⟨⟨a, b, hab⟩, ⟨c, d, hcd⟩, ⟨x, γ, η, hx, hγη⟩⟩

theorem B0145_rep_pos' {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hh : h ∈ B0145 g) :
    (∀ a b, IsUnwrappedRep6 g 0 h a b → 1 ≤ a ∧ 1 ≤ b) ∧
    (∀ c d, IsUnwrappedRep6 g 2 h c d → 1 ≤ c ∧ 1 ≤ d) := by
  obtain ⟨⟨a₀, b₀, hr0, ha0, hb0⟩, ⟨c₀, d₀, hr2, hc0, hd0⟩, _⟩ := B0145_reps' hS hh
  refine ⟨fun a b hr => ?_, fun c d hr => ?_⟩
  · have hu := unwrapped_unique (k := 3) hS 0 hr hr0; omega
  · have hu := unwrapped_unique (k := 3) hS 2 hr hr2; omega

theorem cLo_cHi_dvd_of_mul_eq' {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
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
  have hdvd : (cLo6 g i : ℤ) ∣ p * (cHi6 g i : ℤ) := ⟨q, by rw [mul_comm (cLo6 g i : ℤ) q]; exact hred⟩
  obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_right hdvd
  refine ⟨t, by rw [mul_comm]; exact ht, ?_⟩
  have hclo_pos : (0 : ℤ) < (cLo6 g i : ℤ) := by
    have : 0 < cHi6 g i := cHi_pos (k := 3) hS i; have : cHi6 g i < cLo6 g i := cHi_lt_cLo (k := 3) hS i; omega
  exact mul_left_cancel₀ (ne_of_gt hclo_pos) (by rw [ht] at hred; linarith only [hred])

/-- Linear shift along any contiguous `B0145` walk (quick standalone version). -/
theorem walk_shift_ends {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (hwalk : IsContiguousWalk (B0145 g) δ h₁ K)
    {a₁ b₁ c₁ d₁ aK bK cK dK : ℕ}
    (hr10 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hr12 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrK0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrK2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK) :
    aK + (K - 1) = a₁ ∧ bK = b₁ + (K - 1) ∧ cK + (K - 1) = c₁ ∧ dK = d₁ + (K - 1) := by
  have hall : ∀ r < K, ∀ ar br cr dr,
      IsUnwrappedRep6 g 0 (h₁ + r * δ) ar br → IsUnwrappedRep6 g 2 (h₁ + r * δ) cr dr →
      ar + r = a₁ ∧ br = b₁ + r ∧ cr + r = c₁ ∧ dr = d₁ + r := by
    intro r hr; induction r with
    | zero =>
      intro ar br cr dr h0 h2; simp only [zero_mul, add_zero] at h0 h2
      have u0 := unwrapped_unique (k := 3) hS 0 h0 hr10
      have u2 := unwrapped_unique (k := 3) hS 2 h2 hr12; omega
    | succ r ih =>
      intro ar1 br1 cr1 dr1 h0' h2'
      have hprev := hwalk.2 r (by omega); have hcurr := hwalk.2 (r + 1) hr
      obtain ⟨ar, br, h0, har1, _⟩ := (B0145_reps' hS hprev).1
      obtain ⟨cr, dr, h2, hcr1, _⟩ := (B0145_reps' hS hprev).2.1
      obtain ⟨h1, h2i, h3, h4⟩ := ih (by omega) ar br cr dr h0 h2
      obtain ⟨_, hv0, _, hv4, _, hno2, hno3, hnc⟩ := B0145_spec' hS hcurr
      have hs0 : g 1 = g 0 + δ := hS.step 0
      have hs2 : g 5 = g 4 + δ := hS.step 2
      have hst0 : (ar - 1) * g 0 + (br + 1) * g 1 = h₁ + (r + 1) * δ := by
        have e0 : ar * g 0 + br * g 1 = h₁ + r * δ := h0.2.2
        have ha : ar * g 0 = (ar - 1) * g 0 + g 0 := by
          have : ar = (ar - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        linarith only [e0, ha, hs0]
      have hnw0 := nowrap_pair (k := 3) hS 0 (fun u hu v hv ⟨hne, hf⟩ => by
        rw [signedDivisorFace_pair_iff _ g _ hne, hS.generates] at hf
        have hvc : v = 2 ∨ v = 3 ∨ v ∈ matchedPair 2 := by fin_cases v <;> simp [matchedPair, matchedPairK] at hv ⊢
        rcases hvc with rfl | rfl | hv2
        · apply hno2; obtain ⟨m, hmH, hmeq⟩ := hf; exact ⟨m + g u, H.add_mem hmH (hS.gen_mem u), by omega⟩
        · apply hno3; obtain ⟨m, hmH, hmeq⟩ := hf; exact ⟨m + g u, H.add_mem hmH (hS.gen_mem u), by omega⟩
        · exact hnc u hu v hv2 hf) ⟨4, by decide, hv4⟩ (ar - 1) (br + 1) hst0
      have u0 := unwrapped_unique (k := 3) hS 0 h0' ⟨hnw0.1, hnw0.2, hst0⟩
      have hst2 : (cr - 1) * g 4 + (dr + 1) * g 5 = h₁ + (r + 1) * δ := by
        have e2 : cr * g 4 + dr * g 5 = h₁ + r * δ := h2.2.2
        have hc : cr * g 4 = (cr - 1) * g 4 + g 4 := by
          have : cr = (cr - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        linarith only [e2, hc, hs2]
      have hnw2 := nowrap_pair (k := 3) hS 2 (fun u hu v hv ⟨hne, hf⟩ => by
        rw [signedDivisorFace_pair_iff _ g _ hne, hS.generates] at hf
        have hvc : v = 2 ∨ v = 3 ∨ v ∈ matchedPair 0 := by fin_cases v <;> simp [matchedPair, matchedPairK] at hv ⊢
        rcases hvc with rfl | rfl | hv0'
        · apply hno2; obtain ⟨m, hmH, hmeq⟩ := hf; exact ⟨m + g u, H.add_mem hmH (hS.gen_mem u), by omega⟩
        · apply hno3; obtain ⟨m, hmH, hmeq⟩ := hf; exact ⟨m + g u, H.add_mem hmH (hS.gen_mem u), by omega⟩
        · apply hnc v hv0' u hu; convert hf using 1; ring) ⟨0, by decide, hv0⟩ (cr - 1) (dr + 1) hst2
      have u2 := unwrapped_unique (k := 3) hS 2 h2' ⟨hnw2.1, hnw2.2, hst2⟩
      omega
  exact hall (K - 1) (by have := hwalk.1; omega) aK bK cK dK hrK0 hrK2

/-- Minimality of `D.q` and `D.q'` implies `D.q < m₃` and `D.q' < m'₂`, and axis bounds
`D.p ≤ b₁, D.s ≤ d₁, D.p' ≤ aK, D.s' ≤ cK`. -/
theorem aa_basic_bounds {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K)
    {a₁ b₁ c₁ d₁ aK bK cK dK : ℕ}
    (hr10 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hr12 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrK0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrK2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK) :
    D.q < minMult3 (gUp g) 1 ∧ D.q' < minMult3 (gDn g) 1 ∧
    D.p ≤ b₁ ∧ D.s ≤ d₁ ∧ D.p' ≤ aK ∧ D.s' ≤ cK := by
  have hq : D.q < minMult3 (gUp g) 1 := by
    by_contra hge
    obtain ⟨hm_pos, r, hr1, hrel⟩ := minMult3_spec (gUp g) (gUp_pos hS) 1
    change minMult3 (gUp g) 1 * g 3 = r 0 * g 1 + r 1 * g 3 + r 2 * g 5 at hrel
    simp only [hr1, zero_mul, add_zero] at hrel
    have hmem : ![D.p + r 0, D.q - minMult3 (gUp g) 1, D.s + r 2] ∈
        Z_UP g ((h₁ : ℤ) - δ - g 3) := by
      change (((D.p + r 0) * g 1 + (D.q - minMult3 (gUp g) 1) * g 3 + (D.s + r 2) * g 5 : ℕ) : ℤ) = (h₁ : ℤ) - δ - g 3
      have h0 : ((D.p * g 1 + D.q * g 3 + D.s * g 5 : ℕ) : ℤ) = (h₁ : ℤ) - δ - g 3 := by
        simpa [Z_UP, dot3, gUp] using D.hpqs
      have hq' : D.q * g 3 = (D.q - minMult3 (gUp g) 1) * g 3 + minMult3 (gUp g) 1 * g 3 := by
        have : D.q = (D.q - minMult3 (gUp g) 1) + minMult3 (gUp g) 1 := by omega
        conv_lhs => rw [this, add_mul]
      have hN : (D.p + r 0) * g 1 + (D.q - minMult3 (gUp g) 1) * g 3 + (D.s + r 2) * g 5 =
          D.p * g 1 + D.q * g 3 + D.s * g 5 := by linarith only [hq', hrel]
      rw [hN]; exact h0
    have hle := D.hq_min _ hmem; simp at hle; omega
  have hq' : D.q' < minMult3 (gDn g) 1 := by
    by_contra hge
    obtain ⟨hm_pos, r', hr'1, hrel⟩ := minMult3_spec (gDn g) (gDn_pos hS) 1
    change minMult3 (gDn g) 1 * g 2 = r' 0 * g 0 + r' 1 * g 2 + r' 2 * g 4 at hrel
    simp only [hr'1, zero_mul, add_zero] at hrel
    have hmem : ![D.p' + r' 0, D.q' - minMult3 (gDn g) 1, D.s' + r' 2] ∈
        Z_DN g (((h₁ + K * δ : ℕ) : ℤ) - g 2) := by
      change (((D.p' + r' 0) * g 0 + (D.q' - minMult3 (gDn g) 1) * g 2 + (D.s' + r' 2) * g 4 : ℕ) : ℤ) =
        ((h₁ + K * δ : ℕ) : ℤ) - g 2
      have h0 : ((D.p' * g 0 + D.q' * g 2 + D.s' * g 4 : ℕ) : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) - g 2 := by
        simpa [Z_DN, dot3, gDn] using D.hpqs'
      have hq's : D.q' * g 2 = (D.q' - minMult3 (gDn g) 1) * g 2 + minMult3 (gDn g) 1 * g 2 := by
        have : D.q' = (D.q' - minMult3 (gDn g) 1) + minMult3 (gDn g) 1 := by omega
        conv_lhs => rw [this, add_mul]
      have hN : (D.p' + r' 0) * g 0 + (D.q' - minMult3 (gDn g) 1) * g 2 + (D.s' + r' 2) * g 4 =
          D.p' * g 0 + D.q' * g 2 + D.s' * g 4 := by linarith only [hq's, hrel]
      rw [hN]; exact h0
    have hle := D.hq'_min _ hmem; simp at hle; omega
  have hh0_up : ((D.p * g 1 + (D.q + 1) * g 3 + D.s * g 5 : ℕ) : ℤ) = (h₁ : ℤ) - δ := by
    have h0 : (D.p * g 1 + D.q * g 3 + D.s * g 5 : ℤ) = (h₁ : ℤ) - δ - g 3 := by
      simpa [Z_UP, dot3, gUp] using D.hpqs
    push_cast; linarith only [h0]
  have hhK1_dn : D.p' * g 0 + (D.q' + 1) * g 2 + D.s' * g 4 = h₁ + K * δ := by
    have h0 : (D.p' * g 0 + D.q' * g 2 + D.s' * g 4 : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) - g 2 := by
      simpa [Z_DN, dot3, gDn] using D.hpqs'
    have hZ : ((D.p' * g 0 + (D.q' + 1) * g 2 + D.s' * g 4 : ℕ) : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) := by
      push_cast at h0 ⊢; linarith only [h0]
    exact_mod_cast hZ
  have hax := lemma_2_5_axis_uncond_proved hS D.hK (Or.inl D.hwalk.1)
  have hax1 := hax.1 a₁ b₁ c₁ d₁ D.p (D.q + 1) D.s hr10 hr12 hh0_up
  have hax2 := hax.2 aK bK cK dK D.p' (D.q' + 1) D.s' hrK0 hrK2 hhK1_dn
  exact ⟨hq, hq', hax1.1, hax1.2.1, hax2.1, hax2.2.1⟩

/-! ### Lemma 7.1: Weight Rigidity, Herzog Pinning, and Exceeding-Corner Geometry -/

/-- Part (1) of Lemma 7.1: weight rigidity `β₁ + ε₁ = K` and uniqueness of `W₁` and `W_{K+1}`. -/
theorem aa_weight_rigidity {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K)
    {a₁ b₁ c₁ d₁ aK bK cK dK : ℕ}
    (hr10 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hr12 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrK0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrK2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK) :
    ∃ β₁ ε₁ : ℕ,
      β₁ + ε₁ = K ∧
      ((β₁ * g 1 + ε₁ * g 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ) ∧
      ((β₁ * g 0 + ε₁ * g 4 : ℕ) : ℤ) = F - ((h₁ + (K - 1) * δ : ℕ) : ℤ) + (g 2 : ℤ) ∧
      (∀ x : Fin 6 → ℕ, (weightedDegree g x : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ) →
        x 0 = 0 ∧ x 1 = β₁ ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = ε₁) ∧
      (∀ x : Fin 6 → ℕ, (weightedDegree g x : ℤ) = F - ((h₁ + (K - 1) * δ : ℕ) : ℤ) + (g 2 : ℤ) →
        x 0 = β₁ ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = ε₁ ∧ x 5 = 0) := by
  have hK := D.hK
  have hK2 := D.hK
  have hcont := D.hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  obtain ⟨hh1_mem, _, _, _, _, _, h1_no3, h1_nc⟩ := B0145_spec' hS hh1
  obtain ⟨hhK_mem, _, _, _, _, hK_no2, _, hK_nc⟩ := B0145_spec' hS hhK
  obtain ⟨ha1, hb1⟩ := (B0145_rep_pos' hS hh1).1 a₁ b₁ hr10
  obtain ⟨hc1, hd1⟩ := (B0145_rep_pos' hS hh1).2 c₁ d₁ hr12
  obtain ⟨haK, hbK⟩ := (B0145_rep_pos' hS hhK).1 aK bK hrK0
  obtain ⟨hcK, hdK⟩ := (B0145_rep_pos' hS hhK).2 cK dK hrK2
  obtain ⟨hsa, hsb, hsc, hsd⟩ := walk_shift_ends hS hcont hr10 hr12 hrK0 hrK2
  have hs0 : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hS.step 0
  have hs1 : (g 3 : ℤ) = g 2 + δ := by exact_mod_cast hS.step 1
  have hs2 : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hS.step 2
  -- Extract `W₁ = F - h₁ + g 3 ∈ H` and `W_{K+1} = F - h_K + g 2 ∈ H`
  obtain ⟨W1, hW1H, hW1eq⟩ := hS.symmetric.complement_of_gap h1_no3
  have hW1_z : (W1 : ℤ) = F - (h₁ : ℤ) + g 3 := by linarith only [hW1eq]
  obtain ⟨WK, hWKH, hWKeq⟩ := hS.symmetric.complement_of_gap hK_no2
  have hWK_z : (WK : ℤ) = F - ((h₁ + (K - 1) * δ : ℕ) : ℤ) + g 2 := by linarith only [hWKeq]
  obtain ⟨mLo, hmLoH, hmLoeq⟩ := D.hloA
  change (mLo : ℤ) = (h₁ : ℤ) - δ - g 3 at hmLoeq
  obtain ⟨mHi, hmHiH, hmHieq⟩ := D.hhiA
  change (mHi : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) - g 2 at hmHieq
  have hKs : (K - 1) * δ + δ = K * δ := by
    have : K = (K - 1) + 1 := by omega
    conv_rhs => rw [this, add_mul, one_mul]
  have hKs_z : ((h₁ + K * δ : ℕ) : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) + δ := by
    exact_mod_cast (show h₁ + (K - 1) * δ + δ = h₁ + K * δ by omega).symm
  have hmLo_W1 : (mLo : ℤ) + W1 = F - δ := by linarith only [hW1_z, hmLoeq]
  have hmHi_WK : (mHi : ℤ) + WK = F + δ := by linarith only [hWK_z, hmHieq, hKs_z]
  -- Exclusions of `W1` (`g 0, g 2, g 3, g 4`) and `WK` (`g 1, g 2, g 3, g 5`)
  have hW1_no : ¬ IntMem H ((W1 : ℤ) - g 0) ∧ ¬ IntMem H ((W1 : ℤ) - g 2) ∧
      ¬ IntMem H ((W1 : ℤ) - g 3) ∧ ¬ IntMem H ((W1 : ℤ) - g 4) := by
    have h_ev (j : Fin 3) : ¬ IntMem H ((W1 : ℤ) - g ⟨2 * j.val, by omega⟩) := by
      intro ⟨w, hwH, hweq⟩
      have hgen : IntMem H (g ⟨2 * j.val + 1, by omega⟩) := ⟨_, hS.gen_mem _, rfl⟩
      apply (hS.symmetric _).mp hgen
      have hst := hS.step j; exact ⟨mLo + w, H.add_mem hmLoH hwH, by omega⟩
    exact ⟨h_ev 0, h_ev 1, fun hm => (hS.symmetric _).mp hm ⟨h₁, hh1_mem, by omega⟩, h_ev 2⟩
  have hWK_no : ¬ IntMem H ((WK : ℤ) - g 1) ∧ ¬ IntMem H ((WK : ℤ) - g 2) ∧
      ¬ IntMem H ((WK : ℤ) - g 3) ∧ ¬ IntMem H ((WK : ℤ) - g 5) := by
    have h_odd (j : Fin 3) : ¬ IntMem H ((WK : ℤ) - g ⟨2 * j.val + 1, by omega⟩) := by
      intro ⟨w, hwH, hweq⟩
      have hgen : IntMem H (g ⟨2 * j.val, by omega⟩) := ⟨_, hS.gen_mem _, rfl⟩
      apply (hS.symmetric _).mp hgen
      have hst := hS.step j; exact ⟨mHi + w, H.add_mem hmHiH hwH, by omega⟩
    exact ⟨h_odd 0, fun hm => (hS.symmetric _).mp hm ⟨h₁ + (K - 1) * δ, hhK_mem, by omega⟩, h_odd 1, h_odd 2⟩
  -- Helper: any factorization of `W1` has `x 0 = x 2 = x 3 = x 4 = 0`, and any of `WK` has `x 1 = x 2 = x 3 = x 5 = 0`
  have hsub_gen : ∀ {m : ℕ} {x : Fin 6 → ℕ}, weightedDegree g x = m → ∀ j : Fin 6, 1 ≤ x j →
      IntMem H ((m : ℤ) - g j) := by
    intro m x hx j hj
    let y : Fin 6 → ℕ := fun t => if t = j then x t - 1 else x t
    have hy : weightedDegree g y + g j = m := by
      rw [← hx]
      have e1 : weightedDegree g x = ∑ t ∈ Finset.univ.erase j, x t * g t + x j * g j := by
        rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_comm]
      have e2 : weightedDegree g y = ∑ t ∈ Finset.univ.erase j, x t * g t + (x j - 1) * g j := by
        rw [weightedDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_comm]
        congr 1; · apply Finset.sum_congr rfl; intro t ht; simp [y, Finset.ne_of_mem_erase ht]
        · simp [y]
      rw [e1, e2]
      have : (x j - 1) * g j + g j = x j * g j := by
        have : x j = (x j - 1) + 1 := by omega
        conv_rhs => rw [this, add_mul, one_mul]
      omega
    exact ⟨weightedDegree g y, by rw [← hS.generates]; exact (mem_closure_iff_weightedDegree g).mpr ⟨y, rfl⟩, by omega⟩
  -- Core comparison: ANY `(β, ε)` with `β g 1 + ε g 5 = W1` and `(α', γ')` with `α' g 0 + γ' g 4 = WK`
  -- must satisfy `β = α' ∧ ε = γ' ∧ β + ε = K`!
  have hcompare : ∀ β ε α' γ' : ℕ,
      β * g 1 + ε * g 5 = W1 → α' * g 0 + γ' * g 4 = WK →
      β = α' ∧ ε = γ' ∧ β + ε = K := by
    intro β ε α' γ' h1 h2
    have hdiff_W : (W1 : ℤ) - WK = (K : ℤ) * δ := by
      have _ck : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
      push_cast at hWK_z; rw [_ck] at hWK_z; linarith only [hW1_z, hWK_z, hs1]
    -- `β + ε ≤ K` (else `WK - δ = W1 - (K + 1) δ ∈ H`, contradicting `mHi ∈ H`)
    have hbe_le : β + ε ≤ K := by
      by_contra hgt
      set r1 := min (K + 1) β
      set r5 := (K + 1) - r1
      apply (hS.symmetric _).mp ⟨mHi, hmHiH, rfl⟩
      refine ⟨r1 * g 0 + (β - r1) * g 1 + r5 * g 4 + (ε - r5) * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS r1 (β - r1) 0 0 r5 (ε - r5), ?_⟩
      have _c0 : ((β - r1 : ℕ) : ℤ) = (β : ℤ) - r1 := by omega
      have _c1 : ((ε - r5 : ℕ) : ℤ) = (ε : ℤ) - r5 := by omega
      have _cr : (r5 : ℤ) = (K : ℤ) + 1 - r1 := by omega
      have h1z : (β : ℤ) * g 1 + ε * g 5 = W1 := by exact_mod_cast h1
      push_cast; simp only [_c0, _c1, _cr, hs0, hs2] at h1z ⊢
      ring_nf at h1z ⊢; linarith only [h1z, hdiff_W, hmHi_WK]
    -- `α' + γ' ≤ K` (else `W1 + δ = WK + (K + 1) δ ∈ H`, contradicting `mLo ∈ H`)
    have hag_le : α' + γ' ≤ K := by
      by_contra hgt
      set r0 := min (K + 1) α'
      set r4 := (K + 1) - r0
      apply (hS.symmetric _).mp ⟨mLo, hmLoH, rfl⟩
      refine ⟨(α' - r0) * g 0 + r0 * g 1 + (γ' - r4) * g 4 + r4 * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (α' - r0) r0 0 0 (γ' - r4) r4, ?_⟩
      have _c0 : ((α' - r0 : ℕ) : ℤ) = (α' : ℤ) - r0 := by omega
      have _c1 : ((γ' - r4 : ℕ) : ℤ) = (γ' : ℤ) - r4 := by omega
      have _cr : (r4 : ℤ) = (K : ℤ) + 1 - r0 := by omega
      have h2z : (α' : ℤ) * g 0 + γ' * g 4 = WK := by exact_mod_cast h2
      push_cast; simp only [_c0, _c1, _cr, hs0, hs2] at h2z ⊢
      ring_nf at h2z ⊢; linarith only [h2z, hdiff_W, hmLo_W1]
    set Δ₁ := K - (β + ε)
    set Δ₂ := K - (α' + γ')
    have hmaster : ((β : ℤ) - α') * g 0 + ((ε : ℤ) - γ') * g 4 = (Δ₁ : ℤ) * δ := by
      have h1z : (β : ℤ) * g 1 + ε * g 5 = W1 := by exact_mod_cast h1
      have h2z : (α' : ℤ) * g 0 + γ' * g 4 = WK := by exact_mod_cast h2
      have _cd : (Δ₁ : ℤ) = (K : ℤ) - β - ε := by omega
      rw [_cd]; simp only [hs0, hs2] at h1z ⊢; ring_nf at h1z ⊢; linarith only [h1z, h2z, hdiff_W]
    have hg0p : (0 : ℤ) < g 0 := by exact_mod_cast hS.gen_pos 0
    have hg4p : (0 : ℤ) < g 4 := by exact_mod_cast hS.gen_pos 4
    have hδp : (0 : ℤ) < δ := by exact_mod_cast hS.hδ
    by_cases hu : α' ≤ β <;> by_cases hv : γ' ≤ ε
    · -- `u ≥ 0, v ≥ 0`
      by_cases hzero : β = α' ∧ ε = γ'
      · rw [hzero.1, hzero.2] at hmaster
        have hD0 : Δ₁ = 0 := by
          have : (Δ₁ : ℤ) * δ = 0 := by linarith only [hmaster]
          rcases mul_eq_zero.mp this with h0 | h0 <;> omega
        omega
      · exfalso
        have hpos : 1 ≤ (β - α') + (ε - γ') := by omega
        have hD1_pos : 1 ≤ Δ₁ := by
          by_contra hz; have h0 : Δ₁ = 0 := by omega
          rw [h0, Nat.cast_zero, zero_mul] at hmaster
          have h1 : (0 : ℤ) ≤ ((β : ℤ) - α') * g 0 := by nlinarith only [hu, hg0p]
          have h2 : (0 : ℤ) ≤ ((ε : ℤ) - γ') * g 4 := by nlinarith only [hv, hg4p]
          have : ((β : ℤ) - α') * g 0 = 0 := by linarith only [hmaster, h1, h2]
          have : ((ε : ℤ) - γ') * g 4 = 0 := by linarith only [hmaster, h1, h2]
          rcases mul_eq_zero.mp ‹((β : ℤ) - α') * g 0 = 0› with hA | hA <;>
          rcases mul_eq_zero.mp ‹((ε : ℤ) - γ') * g 4 = 0› with hB | hB <;> omega
        by_cases hu1 : 1 ≤ β - α'
        · by_cases hv1 : 1 ≤ ε - γ'
          · -- Both `≥ 1`: `Δ₁ g 1 = (β - α' + Δ₁) g 0 + (ε - γ') g 4` -> `(0, 4)` edge in `hK`!
            apply hK_nc 0 (by decide) 4 (by decide)
            refine ⟨(aK + (β - α') + Δ₁ - 1) * g 0 + (bK - Δ₁) * g 1 + (ε - γ' - 1) * g 4,
              by simpa only [zero_mul, add_zero, zero_add] using
                linComb_mem hS (aK + (β - α') + Δ₁ - 1) (bK - Δ₁) 0 0 (ε - γ' - 1) 0, ?_⟩
            have eK0 : (aK : ℤ) * g 0 + bK * g 1 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrK0.2.2
            have _c0 : ((aK + (β - α') + Δ₁ - 1 : ℕ) : ℤ) = (aK : ℤ) + ((β : ℤ) - α') + Δ₁ - 1 := by omega
            have _c1 : ((bK - Δ₁ : ℕ) : ℤ) = (bK : ℤ) - Δ₁ := by omega
            have _c2 : ((ε - γ' - 1 : ℕ) : ℤ) = (ε : ℤ) - γ' - 1 := by omega
            push_cast at eK0 ⊢; rw [_c0, _c1, _c2]; rw [hs0] at eK0 ⊢; linarith only [eK0, hmaster]
          · -- `ε = γ'`: `(β - α' + Δ₁) g 0 = Δ₁ g 1`, contradicts `Δ₁ ≤ K ≤ bK < cHi6 g 0`!
            have hmul : (((β - α') + Δ₁ : ℕ) : ℤ) * g 0 = (Δ₁ : ℤ) * g 1 := by
              have hεeq : ε = γ' := by omega
              rw [hεeq, sub_self, zero_mul, add_zero] at hmaster
              have _c0 : ((β - α' : ℕ) : ℤ) = (β : ℤ) - α' := by omega
              push_cast; rw [_c0, hs0]; linarith only [hmaster]
            obtain ⟨t, _, ht2⟩ := cLo_cHi_dvd_of_mul_eq' hS 0 hmul
            have hchi_pos : (0 : ℤ) < cHi6 g 0 := by exact_mod_cast cHi_pos (k := 3) hS 0
            have ht_pos : 1 ≤ t := by
              have : (0 : ℤ) < t * cHi6 g 0 := by omega
              nlinarith only [this, hchi_pos]
            have hbK_lt : (bK : ℤ) < cHi6 g 0 := by exact_mod_cast hrK0.2.1
            have hD1_le : (Δ₁ : ℤ) ≤ bK := by omega
            nlinarith only [ht2, ht_pos, hbK_lt, hD1_le]
        · -- `β = α'`, `ε > γ'`: `(ε - γ' + Δ₁) g 4 = Δ₁ g 5`, contradicts `Δ₁ ≤ K ≤ dK < cHi6 g 2`!
          have hmul : (((ε - γ') + Δ₁ : ℕ) : ℤ) * g 4 = (Δ₁ : ℤ) * g 5 := by
            have hβeq : β = α' := by omega
            rw [hβeq, sub_self, zero_mul, zero_add] at hmaster
            have _c0 : ((ε - γ' : ℕ) : ℤ) = (ε : ℤ) - γ' := by omega
            push_cast; rw [_c0, hs2]; linarith only [hmaster]
          obtain ⟨t, _, ht2⟩ := cLo_cHi_dvd_of_mul_eq' hS 2 hmul
          have hchi_pos : (0 : ℤ) < cHi6 g 2 := by exact_mod_cast cHi_pos (k := 3) hS 2
          have ht_pos : 1 ≤ t := by
            have : (0 : ℤ) < t * cHi6 g 2 := by omega
            nlinarith only [this, hchi_pos]
          have hdK_lt : (dK : ℤ) < cHi6 g 2 := by exact_mod_cast hrK2.2.1
          have hD1_le : (Δ₁ : ℤ) ≤ dK := by omega
          nlinarith only [ht2, ht_pos, hdK_lt, hD1_le]
    · -- `u > 0, v < 0`
      exfalso
      set p0 := β - α'; set q4 := γ' - ε
      by_cases hdq : Δ₁ ≤ q4
      · -- `p0 g 0 = (q4 - Δ₁) g 4 + Δ₁ g 5` (`p0 ≤ K ≤ a₁`) -> mix in `h₁`!
        by_cases hD0 : Δ₁ = 0
        · apply h1_nc 1 (by decide) 4 (by decide)
          refine ⟨(a₁ - p0) * g 0 + (b₁ - 1) * g 1 + (q4 - 1) * g 4,
            by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (a₁ - p0) (b₁ - 1) 0 0 (q4 - 1) 0, ?_⟩
          have e10 : (a₁ : ℤ) * g 0 + b₁ * g 1 = h₁ := by exact_mod_cast hr10.2.2
          have _c0 : ((a₁ - p0 : ℕ) : ℤ) = (a₁ : ℤ) - ((β : ℤ) - α') := by omega
          have _c1 : ((b₁ - 1 : ℕ) : ℤ) = (b₁ : ℤ) - 1 := by omega
          have _c2 : ((q4 - 1 : ℕ) : ℤ) = (γ' : ℤ) - ε - 1 := by omega
          rw [hD0, Nat.cast_zero, zero_mul] at hmaster
          push_cast; simp only [_c0, _c1, _c2]; linarith only [e10, hmaster]
        · apply h1_nc 1 (by decide) 5 (by decide)
          refine ⟨(a₁ - p0) * g 0 + (b₁ - 1) * g 1 + (q4 - Δ₁) * g 4 + (Δ₁ - 1) * g 5,
            by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (a₁ - p0) (b₁ - 1) 0 0 (q4 - Δ₁) (Δ₁ - 1), ?_⟩
          have e10 : (a₁ : ℤ) * g 0 + b₁ * g 1 = h₁ := by exact_mod_cast hr10.2.2
          have _c0 : ((a₁ - p0 : ℕ) : ℤ) = (a₁ : ℤ) - ((β : ℤ) - α') := by omega
          have _c1 : ((b₁ - 1 : ℕ) : ℤ) = (b₁ : ℤ) - 1 := by omega
          have _c2 : ((q4 - Δ₁ : ℕ) : ℤ) = (γ' : ℤ) - ε - Δ₁ := by omega
          have _c3 : ((Δ₁ - 1 : ℕ) : ℤ) = (Δ₁ : ℤ) - 1 := by omega
          push_cast; simp only [_c0, _c1, _c2, _c3, hs2] at hmaster ⊢; ring_nf at hmaster ⊢; linarith only [e10, hmaster]
      · -- `q4 < Δ₁`: `(p0 + Δ₁ - q4) g 0 = (Δ₁ - q4) g 1 + q4 g 5` (`p0 + Δ₁ - q4 = Δ₂ ≤ K ≤ a₁`)!
        apply h1_nc 1 (by decide) 5 (by decide)
        refine ⟨(a₁ - Δ₂) * g 0 + (b₁ + (Δ₁ - q4) - 1) * g 1 + (q4 - 1) * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (a₁ - Δ₂) (b₁ + (Δ₁ - q4) - 1) 0 0 0 (q4 - 1), ?_⟩
        have e10 : (a₁ : ℤ) * g 0 + b₁ * g 1 = h₁ := by exact_mod_cast hr10.2.2
        have _c0 : ((a₁ - Δ₂ : ℕ) : ℤ) = (a₁ : ℤ) - ((K : ℤ) - α' - γ') := by omega
        have _c1 : ((b₁ + (Δ₁ - q4) - 1 : ℕ) : ℤ) = (b₁ : ℤ) + (((K : ℤ) - β - ε) - ((γ' : ℤ) - ε)) - 1 := by omega
        have _c2 : ((q4 - 1 : ℕ) : ℤ) = (γ' : ℤ) - ε - 1 := by omega
        have _cd1 : (Δ₁ : ℤ) = (K : ℤ) - β - ε := by omega
        rw [_cd1] at hmaster
        push_cast; simp only [_c0, _c1, _c2, hs0, hs2] at e10 hmaster ⊢; ring_nf at e10 hmaster ⊢; linarith only [e10, hmaster]
    · -- `u < 0, v > 0` (mirror on `{4, 5}`)
      exfalso
      set q0 := α' - β; set p4 := ε - γ'
      by_cases hdq : Δ₁ ≤ q0
      · by_cases hD0 : Δ₁ = 0
        · apply h1_nc 0 (by decide) 5 (by decide)
          refine ⟨(q0 - 1) * g 0 + (c₁ - p4) * g 4 + (d₁ - 1) * g 5,
            by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (q0 - 1) 0 0 0 (c₁ - p4) (d₁ - 1), ?_⟩
          have e12 : (c₁ : ℤ) * g 4 + d₁ * g 5 = h₁ := by exact_mod_cast hr12.2.2
          have _c0 : ((q0 - 1 : ℕ) : ℤ) = (α' : ℤ) - β - 1 := by omega
          have _c1 : ((c₁ - p4 : ℕ) : ℤ) = (c₁ : ℤ) - ((ε : ℤ) - γ') := by omega
          have _c2 : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
          rw [hD0, Nat.cast_zero, zero_mul] at hmaster
          push_cast; simp only [_c0, _c1, _c2]; linarith only [e12, hmaster]
        · apply h1_nc 1 (by decide) 5 (by decide)
          refine ⟨(q0 - Δ₁) * g 0 + (Δ₁ - 1) * g 1 + (c₁ - p4) * g 4 + (d₁ - 1) * g 5,
            by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (q0 - Δ₁) (Δ₁ - 1) 0 0 (c₁ - p4) (d₁ - 1), ?_⟩
          have e12 : (c₁ : ℤ) * g 4 + d₁ * g 5 = h₁ := by exact_mod_cast hr12.2.2
          have _c0 : ((q0 - Δ₁ : ℕ) : ℤ) = (α' : ℤ) - β - Δ₁ := by omega
          have _c1 : ((Δ₁ - 1 : ℕ) : ℤ) = (Δ₁ : ℤ) - 1 := by omega
          have _c2 : ((c₁ - p4 : ℕ) : ℤ) = (c₁ : ℤ) - ((ε : ℤ) - γ') := by omega
          have _c3 : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
          push_cast; simp only [_c0, _c1, _c2, _c3, hs0] at hmaster ⊢; ring_nf at hmaster ⊢; linarith only [e12, hmaster]
      · apply h1_nc 1 (by decide) 5 (by decide)
        refine ⟨(q0 - 1) * g 1 + (c₁ - Δ₂) * g 4 + (d₁ + (Δ₁ - q0) - 1) * g 5,
          by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 (q0 - 1) 0 0 (c₁ - Δ₂) (d₁ + (Δ₁ - q0) - 1), ?_⟩
        have e12 : (c₁ : ℤ) * g 4 + d₁ * g 5 = h₁ := by exact_mod_cast hr12.2.2
        have _c0 : ((q0 - 1 : ℕ) : ℤ) = (α' : ℤ) - β - 1 := by omega
        have _c1 : ((c₁ - Δ₂ : ℕ) : ℤ) = (c₁ : ℤ) - ((K : ℤ) - α' - γ') := by omega
        have _c2 : ((d₁ + (Δ₁ - q0) - 1 : ℕ) : ℤ) = (d₁ : ℤ) + (((K : ℤ) - β - ε) - ((α' : ℤ) - β)) - 1 := by omega
        have _cd1 : (Δ₁ : ℤ) = (K : ℤ) - β - ε := by omega
        rw [_cd1] at hmaster
        push_cast; simp only [_c0, _c1, _c2, hs0, hs2] at e12 hmaster ⊢; ring_nf at e12 hmaster ⊢; linarith only [e12, hmaster]
    · -- `u < 0, v < 0`: impossible since RHS `Δ₁ * δ ≥ 0`
      exfalso
      have h1 : ((β : ℤ) - α') * g 0 < 0 := by nlinarith only [hu, hg0p]
      have h2 : ((ε : ℤ) - γ') * g 4 < 0 := by nlinarith only [hv, hg4p]
      have h3 : (0 : ℤ) ≤ (Δ₁ : ℤ) * δ := by positivity
      linarith only [hmaster, h1, h2, h3]
  -- Pick one representation `(β₁, ε₁)` of `W1` and `(α', γ')` of `WK`
  obtain ⟨y1, hy1⟩ := mem_S_UP_of_excludes_even hS hW1H hW1_no.1 hW1_no.2.1 hW1_no.2.2.2
  have hy1_1 : y1 1 = 0 := by
    by_contra hne; apply hW1_no.2.2.1
    refine ⟨y1 0 * g 1 + (y1 1 - 1) * g 3 + y1 2 * g 5,
      by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 (y1 0) 0 (y1 1 - 1) 0 (y1 2), ?_⟩
    have h1 : y1 0 * g 1 + y1 1 * g 3 + y1 2 * g 5 = W1 := by simpa [dot3, gUp] using hy1
    have h2 : y1 1 * g 3 = (y1 1 - 1) * g 3 + g 3 := by
      have : y1 1 = (y1 1 - 1) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    omega
  have hW1_rep : y1 0 * g 1 + y1 2 * g 5 = W1 := by
    have h1 : y1 0 * g 1 + y1 1 * g 3 + y1 2 * g 5 = W1 := by simpa [dot3, gUp] using hy1
    rw [hy1_1, zero_mul, add_zero] at h1; exact h1
  obtain ⟨yK, hyK⟩ := mem_S_DN_of_excludes_odd hS hWKH hWK_no.1 hWK_no.2.2.1 hWK_no.2.2.2
  have hyK_1 : yK 1 = 0 := by
    by_contra hne; apply hWK_no.2.1
    refine ⟨yK 0 * g 0 + (yK 1 - 1) * g 2 + yK 2 * g 4,
      by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (yK 0) 0 (yK 1 - 1) 0 (yK 2) 0, ?_⟩
    have h1 : yK 0 * g 0 + yK 1 * g 2 + yK 2 * g 4 = WK := by simpa [dot3, gDn] using hyK
    have h2 : yK 1 * g 2 = (yK 1 - 1) * g 2 + g 2 := by
      have : yK 1 = (yK 1 - 1) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    omega
  have hWK_rep : yK 0 * g 0 + yK 2 * g 4 = WK := by
    have h1 : yK 0 * g 0 + yK 1 * g 2 + yK 2 * g 4 = WK := by simpa [dot3, gDn] using hyK
    rw [hyK_1, zero_mul, add_zero] at h1; exact h1
  obtain ⟨heq0, heq2, hsum⟩ := hcompare (y1 0) (y1 2) (yK 0) (yK 2) hW1_rep hWK_rep
  refine ⟨y1 0, y1 2, hsum, by rw [← hW1_z]; exact_mod_cast hW1_rep,
    by rw [← hWK_z, heq0, heq2]; exact_mod_cast hWK_rep, ?_, ?_⟩
  · intro x hx
    have hxe : weightedDegree g x = W1 := by exact_mod_cast (hx.trans hW1_z.symm)
    have hx0 : x 0 = 0 := by by_contra hne; exact hW1_no.1 (hsub_gen hxe 0 (by omega))
    have hx2 : x 2 = 0 := by by_contra hne; exact hW1_no.2.1 (hsub_gen hxe 2 (by omega))
    have hx3 : x 3 = 0 := by by_contra hne; exact hW1_no.2.2.1 (hsub_gen hxe 3 (by omega))
    have hx4 : x 4 = 0 := by by_contra hne; exact hW1_no.2.2.2 (hsub_gen hxe 4 (by omega))
    have hxrep : x 1 * g 1 + x 5 * g 5 = W1 := by
      unfold weightedDegree at hxe; rw [Fin.sum_univ_six, hx0, hx2, hx3, hx4] at hxe
      simp only [zero_mul, zero_add, add_zero] at hxe; exact hxe
    have hc := hcompare (x 1) (x 5) (yK 0) (yK 2) hxrep hWK_rep
    exact ⟨hx0, hc.1.trans heq0.symm, hx2, hx3, hx4, hc.2.1.trans heq2.symm⟩
  · intro x hx
    have hxe : weightedDegree g x = WK := by exact_mod_cast (hx.trans hWK_z.symm)
    have hx1 : x 1 = 0 := by by_contra hne; exact hWK_no.1 (hsub_gen hxe 1 (by omega))
    have hx2 : x 2 = 0 := by by_contra hne; exact hWK_no.2.1 (hsub_gen hxe 2 (by omega))
    have hx3 : x 3 = 0 := by by_contra hne; exact hWK_no.2.2.1 (hsub_gen hxe 3 (by omega))
    have hx5 : x 5 = 0 := by by_contra hne; exact hWK_no.2.2.2 (hsub_gen hxe 5 (by omega))
    have hxrep : x 0 * g 0 + x 4 * g 4 = WK := by
      unfold weightedDegree at hxe; rw [Fin.sum_univ_six, hx1, hx2, hx3, hx5] at hxe
      simp only [zero_mul, zero_add, add_zero] at hxe; exact hxe
    have hc := hcompare (y1 0) (y1 2) (x 0) (x 4) hW1_rep hxrep
    exact ⟨hc.1.symm, hx1, hx2, hx3, hc.2.1.symm, hx5⟩

theorem aa_setup_part1 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K)
    {a₁ b₁ c₁ d₁ aK bK cK dK : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁)
    (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK) :
    ∃ β₁ ε₁ : ℕ,
      β₁ + ε₁ = K ∧
      ((β₁ * g 1 + ε₁ * g 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ) ∧
      ((β₁ * g 0 + ε₁ * g 4 : ℕ) : ℤ) = F - ((h₁ + (K - 1) * δ : ℕ) : ℤ) + (g 2 : ℤ) ∧
      (∀ x : Fin 6 → ℕ, (weightedDegree g x : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ) →
        x 0 = 0 ∧ x 1 = β₁ ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = ε₁) ∧
      (∀ x : Fin 6 → ℕ, (weightedDegree g x : ℤ) = F - ((h₁ + (K - 1) * δ : ℕ) : ℤ) + (g 2 : ℤ) →
        x 0 = β₁ ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = ε₁ ∧ x 5 = 0) ∧
      ![β₁ + D.p, D.q, ε₁ + D.s] ∈ Z_UP g (F - δ) ∧
      ![β₁ + D.p', D.q', ε₁ + D.s'] ∈ Z_DN g (F + δ) ∧
      ![D.p, D.q + 1, 0] ∈ I_UP H g δ ∧
      ![0, D.q + 1, D.s] ∈ I_UP H g δ ∧
      ![D.p', D.q' + 1, 0] ∈ I_DN H g δ ∧
      ![0, D.q' + 1, D.s'] ∈ I_DN H g δ ∧
      ¬ IntMem H ((D.q * g 3 : ℕ) - (g 1 : ℤ)) ∧
      ¬ IntMem H ((D.q * g 3 : ℕ) - (g 5 : ℤ)) ∧
      ¬ IntMem H ((D.q' * g 2 : ℕ) - (g 0 : ℤ)) ∧
      ¬ IntMem H ((D.q' * g 2 : ℕ) - (g 4 : ℤ)) ∧
      ((D.p = 0 ∨ D.s = 0) → ∀ P ∈ Z_UP g (F - δ), P 1 ≤ D.q) ∧
      ((D.p' = 0 ∨ D.s' = 0) → ∀ Q ∈ Z_DN g (F + δ), Q 1 ≤ D.q') ∧
      ¬ (cK = 1 ∧ β₁ = 0 ∧ D.s = d₁) ∧
      (β₁ = 0 → D.s = d₁ → ∀ A : ℕ, bK + 1 ≤ A → A * g 1 ≠ (dK + 1) * g 5) := by
  have hK := D.hK
  have hK2 := D.hK
  have hcont := D.hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  obtain ⟨hh1_mem, _, hv1_1, _, hv1_5, _, h1_no3, h1_nc⟩ := B0145_spec' hS hh1
  obtain ⟨hhK_mem, hvK_0, _, hvK_4, _, hK_no2, _, hK_nc⟩ := B0145_spec' hS hhK
  obtain ⟨ha1, hb1⟩ := (B0145_rep_pos' hS hh1).1 a₁ b₁ hrep1_0
  obtain ⟨hc1, hd1⟩ := (B0145_rep_pos' hS hh1).2 c₁ d₁ hrep1_2
  obtain ⟨haK, hbK⟩ := (B0145_rep_pos' hS hhK).1 aK bK hrepK_0
  obtain ⟨hcK, hdK⟩ := (B0145_rep_pos' hS hhK).2 cK dK hrepK_2
  obtain ⟨hsa, hsb, hsc, hsd⟩ := walk_shift_ends hS hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨hq_lt, hq'_lt, hp_le, hs_le, hp'_le, hs'_le⟩ :=
    aa_basic_bounds hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨β₁, ε₁, hsum, hW1, hWK, huniq1, huniqK⟩ :=
    aa_weight_rigidity hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨x₁, γ₁, η₁, hx1, hrepX1⟩ := (B0145_reps' hS hh1).2.2
  obtain ⟨xK, γK, ηK, hxK, hrepXK⟩ := (B0145_reps' hS hhK).2.2
  have h61 := lemma_6_1_6axis_proved hS hK hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK
  have hm1_bd : bK + 1 ≤ minMult3 (gUp g) 0 := h61.2.1.1
  have hm5_bd : dK + 1 ≤ minMult3 (gUp g) 2 := h61.2.1.2.1
  have hm0'_bd : a₁ + 1 ≤ minMult3 (gDn g) 0 := h61.2.1.2.2.1
  have hm4'_bd : c₁ + 1 ≤ minMult3 (gDn g) 2 := h61.2.1.2.2.2.1
  have hs0 : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hS.step 0
  have hs1 : (g 3 : ℤ) = g 2 + δ := by exact_mod_cast hS.step 1
  have hs2 : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hS.step 2
  have hpqs : (D.p * g 1 + D.q * g 3 + D.s * g 5 : ℤ) = (h₁ : ℤ) - δ - g 3 := by
    simpa [Z_UP, dot3, gUp] using D.hpqs
  have hpqs' : (D.p' * g 0 + D.q' * g 2 + D.s' * g 4 : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) - g 2 := by
    simpa [Z_DN, dot3, gDn] using D.hpqs'
  have hKs : (K - 1) * δ + δ = K * δ := by
    have : K = (K - 1) + 1 := by omega
    conv_rhs => rw [this, add_mul, one_mul]
  have hKs_z : ((h₁ + K * δ : ℕ) : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) + δ := by
    exact_mod_cast (show h₁ + (K - 1) * δ + δ = h₁ + K * δ by omega).symm
  -- Corners `P₂` and `P'₂`
  have hP2 : ![β₁ + D.p, D.q, ε₁ + D.s] ∈ Z_UP g (F - δ) := by
    change (dot3 ![β₁ + D.p, D.q, ε₁ + D.s] (gUp g) : ℤ) = F - δ
    simp only [dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    push_cast at hW1 ⊢; linarith only [hW1, hpqs]
  have hP2' : ![β₁ + D.p', D.q', ε₁ + D.s'] ∈ Z_DN g (F + δ) := by
    change (dot3 ![β₁ + D.p', D.q', ε₁ + D.s'] (gDn g) : ℤ) = F + δ
    simp only [dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    push_cast at hWK hpqs' hKs_z ⊢; linarith only [hWK, hpqs', hKs_z]
  -- `V_A, V_B ∈ I_UP` (and `V'_A, V'_B ∈ I_DN`)
  have hVA : ![D.p, D.q + 1, 0] ∈ I_UP H g δ := by
    refine ⟨c₁ * g 4 + (d₁ - D.s) * g 5, pair_lin_mem hS 4 5 _ _, ?_⟩
    simp only [W_UP, dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
    have e12 : (c₁ : ℤ) * g 4 + d₁ * g 5 = h₁ := by exact_mod_cast hrep1_2.2.2
    have _c : ((d₁ - D.s : ℕ) : ℤ) = (d₁ : ℤ) - D.s := by omega
    push_cast; rw [_c]; linarith only [e12, hpqs]
  have hVB : ![0, D.q + 1, D.s] ∈ I_UP H g δ := by
    refine ⟨a₁ * g 0 + (b₁ - D.p) * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
    simp only [W_UP, dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, zero_mul, zero_add]
    have e10 : (a₁ : ℤ) * g 0 + b₁ * g 1 = h₁ := by exact_mod_cast hrep1_0.2.2
    have _c : ((b₁ - D.p : ℕ) : ℤ) = (b₁ : ℤ) - D.p := by omega
    push_cast; rw [_c]; linarith only [e10, hpqs]
  have hVA' : ![D.p', D.q' + 1, 0] ∈ I_DN H g δ := by
    refine ⟨(cK - D.s') * g 4 + dK * g 5, pair_lin_mem hS 4 5 _ _, ?_⟩
    simp only [W_DN, dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
    have eK2 : (cK : ℤ) * g 4 + dK * g 5 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_2.2.2
    have _c : ((cK - D.s' : ℕ) : ℤ) = (cK : ℤ) - D.s' := by omega
    push_cast; rw [_c]; linarith only [eK2, hpqs', hKs_z]
  have hVB' : ![0, D.q' + 1, D.s'] ∈ I_DN H g δ := by
    refine ⟨(aK - D.p') * g 0 + bK * g 1, pair_lin_mem hS 0 1 _ _, ?_⟩
    simp only [W_DN, dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, zero_mul, zero_add]
    have eK0 : (aK : ℤ) * g 0 + bK * g 1 = ((h₁ + (K - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hrepK_0.2.2
    have _c : ((aK - D.p' : ℕ) : ℤ) = (aK : ℤ) - D.p' := by omega
    push_cast; rw [_c]; linarith only [eK0, hpqs', hKs_z]
  -- `q`-separation: `q g 3 - g 1, q g 3 - g 5 ∉ H` and `q' g 2 - g 0, q' g 2 - g 4 ∉ H`
  have hq_no_up (j : Fin 3) (hj : j = 0 ∨ j = 2) : ¬ IntMem H ((D.q * g 3 : ℕ) - (gUp g j : ℤ)) := by
    rintro ⟨w, hwH, hweq⟩
    have hw_no_ev (t : Fin 3) : ¬ IntMem H ((w : ℤ) - g ⟨2 * t.val, by omega⟩) := by
      intro ⟨z, hzH, hzeq⟩
      apply h1_no3
      have hst := hS.step t
      refine ⟨D.p * g 1 + D.s * g 5 + gUp g j + z + g ⟨2 * t.val + 1, by omega⟩,
        H.add_mem (H.add_mem (H.add_mem (pair_lin_mem hS 1 5 _ _) (by rcases hj with rfl | rfl <;> exact hS.gen_mem _)) hzH) (hS.gen_mem _), ?_⟩
      push_cast at hweq ⊢; omega
    obtain ⟨yw, hyw⟩ := mem_S_UP_of_excludes_even hS hwH (hw_no_ev 0) (hw_no_ev 1) (hw_no_ev 2)
    have hyw_lt : yw 1 < D.q := by
      have h1 : yw 0 * g 1 + yw 1 * g 3 + yw 2 * g 5 = w := by simpa [dot3, gUp] using hyw
      have h2 : w + gUp g j = D.q * g 3 := by omega
      have h3 : 0 < gUp g j := gUp_pos hS j
      by_contra hge
      have : D.q * g 3 ≤ yw 1 * g 3 := Nat.mul_le_mul_right _ (by omega)
      omega
    have hmem : ![D.p + yw 0 + (if j = 0 then 1 else 0), yw 1, D.s + yw 2 + (if j = 2 then 1 else 0)] ∈
        Z_UP g ((h₁ : ℤ) - δ - g 3) := by
      change (dot3 _ (gUp g) : ℤ) = (h₁ : ℤ) - δ - g 3
      have h1 : (yw 0 * g 1 + yw 1 * g 3 + yw 2 * g 5 : ℤ) = w := by
        exact_mod_cast (show yw 0 * g 1 + yw 1 * g 3 + yw 2 * g 5 = w by simpa [dot3, gUp] using hyw)
      simp only [dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      rcases hj with rfl | rfl <;> (simp [gUp] at hweq ⊢; push_cast at h1 hweq ⊢; linarith only [h1, hweq, hpqs])
    have hle := D.hq_min _ hmem; simp at hle; omega
  have hq'_no_dn (j : Fin 3) (hj : j = 0 ∨ j = 2) : ¬ IntMem H ((D.q' * g 2 : ℕ) - (gDn g j : ℤ)) := by
    rintro ⟨w, hwH, hweq⟩
    have hw_no_odd (t : Fin 3) : ¬ IntMem H ((w : ℤ) - g ⟨2 * t.val + 1, by omega⟩) := by
      intro ⟨z, hzH, hzeq⟩
      apply hK_no2
      have hst := hS.step t
      refine ⟨D.p' * g 0 + D.s' * g 4 + gDn g j + z + g ⟨2 * t.val, by omega⟩,
        H.add_mem (H.add_mem (H.add_mem (pair_lin_mem hS 0 4 _ _) (by rcases hj with rfl | rfl <;> exact hS.gen_mem _)) hzH) (hS.gen_mem _), ?_⟩
      push_cast at hweq ⊢; omega
    obtain ⟨yw, hyw⟩ := mem_S_DN_of_excludes_odd hS hwH (hw_no_odd 0) (hw_no_odd 1) (hw_no_odd 2)
    have hyw_lt : yw 1 < D.q' := by
      have h1 : yw 0 * g 0 + yw 1 * g 2 + yw 2 * g 4 = w := by simpa [dot3, gDn] using hyw
      have h2 : w + gDn g j = D.q' * g 2 := by omega
      have h3 : 0 < gDn g j := gDn_pos hS j
      by_contra hge
      have : D.q' * g 2 ≤ yw 1 * g 2 := Nat.mul_le_mul_right _ (by omega)
      omega
    have hmem : ![D.p' + yw 0 + (if j = 0 then 1 else 0), yw 1, D.s' + yw 2 + (if j = 2 then 1 else 0)] ∈
        Z_DN g (((h₁ + K * δ : ℕ) : ℤ) - g 2) := by
      change (dot3 _ (gDn g) : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) - g 2
      have h1 : (yw 0 * g 0 + yw 1 * g 2 + yw 2 * g 4 : ℤ) = w := by
        exact_mod_cast (show yw 0 * g 0 + yw 1 * g 2 + yw 2 * g 4 = w by simpa [dot3, gDn] using hyw)
      simp only [dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      rcases hj with rfl | rfl <;> (simp [gDn] at hweq ⊢; push_cast at h1 hweq hpqs' ⊢; linarith only [h1, hweq, hpqs'])
    have hle := D.hq'_min _ hmem; simp at hle; omega
  have hq_no1 : ¬ IntMem H ((D.q * g 3 : ℕ) - (g 1 : ℤ)) := hq_no_up 0 (Or.inl rfl)
  have hq_no5 : ¬ IntMem H ((D.q * g 3 : ℕ) - (g 5 : ℤ)) := hq_no_up 2 (Or.inr rfl)
  have hq'_no0 : ¬ IntMem H ((D.q' * g 2 : ℕ) - (g 0 : ℤ)) := hq'_no_dn 0 (Or.inl rfl)
  have hq'_no4 : ¬ IntMem H ((D.q' * g 2 : ℕ) - (g 4 : ℤ)) := hq'_no_dn 2 (Or.inr rfl)
  -- Zero-coordinate cap: `(p = 0 ∨ s = 0) → v ≤ q` and `(p' = 0 ∨ s' = 0) → v' ≤ q'`
  have hcap_up : (D.p = 0 ∨ D.s = 0) → ∀ P ∈ Z_UP g (F - δ), P 1 ≤ D.q := by
    intro h0 P hPZ; by_contra hgt
    have hI0 : ![0, D.q + 1, 0] ∈ I_UP H g δ := by
      rcases h0 with hp0 | hs0'
      · simpa [hp0] using hVA
      · simpa [hs0'] using hVB
    exact ((proposition_2_4_z3dual_proved hS).1.1 _).mp hI0
      ⟨P, hPZ, fun i => by fin_cases i <;> simp <;> omega⟩
  have hcap_dn : (D.p' = 0 ∨ D.s' = 0) → ∀ Q ∈ Z_DN g (F + δ), Q 1 ≤ D.q' := by
    intro h0 Q hQZ; by_contra hgt
    have hI0 : ![0, D.q' + 1, 0] ∈ I_DN H g δ := by
      rcases h0 with hp0 | hs0'
      · simpa [hp0] using hVA'
      · simpa [hs0'] using hVB'
    exact ((proposition_2_4_z3dual_proved hS).1.2 _).mp hI0
      ⟨Q, hQZ, fun i => by fin_cases i <;> simp <;> omega⟩
  -- Boundary exclusions: `¬ (cK = 1 ∧ β₁ = 0 ∧ D.s = d₁)` and `β₁ = 0 → D.s = d₁ → A g 1 ≠ (dK + 1) g 5`
  have hnot_bd : ¬ (cK = 1 ∧ β₁ = 0 ∧ D.s = d₁) := by
    rintro ⟨hcK1, hβ0, hsd1⟩
    have hεK : ε₁ = K := by omega
    have hc1K : c₁ = K := by omega
    obtain ⟨mHi, hmHiH, hmHieq⟩ := D.hhiA
    change (mHi : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) - g 2 at hmHieq
    apply (hS.symmetric _).mp ⟨mHi, hmHiH, rfl⟩
    refine ⟨D.p * g 1 + (D.q + 1) * g 3, pair_lin_mem hS 1 3 _ _, ?_⟩
    have e12 : (c₁ : ℤ) * g 4 + d₁ * g 5 = h₁ := by exact_mod_cast hrep1_2.2.2
    rw [hβ0, hεK] at hWK; rw [hc1K] at e12; rw [hsd1] at hpqs
    push_cast at hWK e12 hpqs hmHieq hKs_z ⊢; linarith only [hWK, e12, hpqs, hmHieq, hKs_z]
  have hnot_Ag1 : β₁ = 0 → D.s = d₁ → ∀ A : ℕ, bK + 1 ≤ A → A * g 1 ≠ (dK + 1) * g 5 := by
    intro hβ0 hsd1 A hAge hAg
    have hK1_0 : (aK - 1) * g 0 + (bK + 1) * g 1 = h₁ + K * δ := by
      have e0 : aK * g 0 + bK * g 1 = h₁ + (K - 1) * δ := hrepK_0.2.2
      have ha' : aK * g 0 = (aK - 1) * g 0 + g 0 := by
        have : aK = (aK - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hs0' : g 1 = g 0 + δ := hS.step 0
      linarith only [e0, ha', hs0', hKs]
    have hK1_2 : (cK - 1) * g 4 + (dK + 1) * g 5 = h₁ + K * δ := by
      have e2 : cK * g 4 + dK * g 5 = h₁ + (K - 1) * δ := hrepK_2.2.2
      have hc' : cK * g 4 = (cK - 1) * g 4 + g 4 := by
        have : cK = (cK - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hs2' : g 5 = g 4 + δ := hS.step 2
      linarith only [e2, hc', hs2', hKs]
    have hrel : (aK - 1) * g 0 = (cK - 1) * g 4 + (A - (bK + 1)) * g 1 := by
      have hA' : A * g 1 = (bK + 1) * g 1 + (A - (bK + 1)) * g 1 := by
        have : A = (bK + 1) + (A - (bK + 1)) := by omega
        conv_lhs => rw [this, add_mul]
      omega
    by_cases hc2 : 2 ≤ cK
    · -- Mix `(0, 4)` in `hK = aK g 0 + bK g 1`!
      apply hK_nc 0 (by decide) 4 (by decide)
      refine ⟨(bK + (A - (bK + 1))) * g 1 + (cK - 2) * g 4, pair_lin_mem hS 1 4 _ _, ?_⟩
      have e0 := hrepK_0.2.2
      have ha' : aK * g 0 = (aK - 1) * g 0 + g 0 := by
        have : aK = (aK - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hc' : (cK - 1) * g 4 = (cK - 2) * g 4 + g 4 := by
        have : cK - 1 = (cK - 2) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hb' : (bK + (A - (bK + 1))) * g 1 = bK * g 1 + (A - (bK + 1)) * g 1 := add_mul _ _ _
      have eK0 : aK * g 0 + bK * g 1 = h₁ + (K - 1) * δ := hrepK_0.2.2
      have hN : (bK + (A - (bK + 1))) * g 1 + (cK - 2) * g 4 + g 0 + g 4 = h₁ + (K - 1) * δ := by
        linarith only [eK0, ha', hc', hb', hrel]
      omega
    · have hc1' : cK = 1 := by omega
      exact hnot_bd ⟨hc1', hβ0, hsd1⟩
  exact ⟨β₁, ε₁, hsum, hW1, hWK, huniq1, huniqK, hP2, hP2', hVA, hVB, hVA', hVB',
    hq_no1, hq_no5, hq'_no0, hq'_no4, hcap_up, hcap_dn, hnot_bd, hnot_Ag1⟩

set_option maxHeartbeats 800000 in
theorem aa_setup_part2 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K)
    {a₁ b₁ c₁ d₁ aK bK cK dK β₁ ε₁ : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁)
    (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK)
    (hsum : β₁ + ε₁ = K)
    (hW1 : ((β₁ * g 1 + ε₁ * g 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ))
    (hWK : ((β₁ * g 0 + ε₁ * g 4 : ℕ) : ℤ) = F - ((h₁ + (K - 1) * δ : ℕ) : ℤ) + (g 2 : ℤ))
    (hP2 : ![β₁ + D.p, D.q, ε₁ + D.s] ∈ Z_UP g (F - δ))
    (hP2' : ![β₁ + D.p', D.q', ε₁ + D.s'] ∈ Z_DN g (F + δ))
    (hVA : ![D.p, D.q + 1, 0] ∈ I_UP H g δ)
    (hVB : ![0, D.q + 1, D.s] ∈ I_UP H g δ)
    (hVA' : ![D.p', D.q' + 1, 0] ∈ I_DN H g δ)
    (hVB' : ![0, D.q' + 1, D.s'] ∈ I_DN H g δ) :
    (1 ≤ D.p → 1 ≤ D.s →
      ∃ κ : ℕ, 1 ≤ κ ∧
        ![D.p - 1, D.q + κ, D.s - 1] ∈ Z_UP g (F - δ) ∧
        (β₁ + 1) * g 1 + (ε₁ + 1) * g 5 = κ * g 3) ∧
    (1 ≤ D.p → 1 ≤ D.s → 1 ≤ D.p' → 1 ≤ D.s' →
      Nat.gcd (β₁ + 1) (ε₁ + 1) = 1 ∧
      minMult3 (gUp g) 1 = K + 2 ∧
      IsHerzogRel3 (gUp g) 1 ![β₁ + 1, 0, ε₁ + 1] ∧
      minMult3 (gDn g) 1 = K + 2 ∧
      IsHerzogRel3 (gDn g) 1 ![β₁ + 1, 0, ε₁ + 1]) := by
  have hK := D.hK
  have hK2 := D.hK
  have hcont := D.hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  obtain ⟨hh1_mem, _, hv1_1, _, hv1_5, _, h1_no3, h1_nc⟩ := B0145_spec' hS hh1
  obtain ⟨hhK_mem, hvK_0, _, hvK_4, _, hK_no2, _, hK_nc⟩ := B0145_spec' hS hhK
  obtain ⟨ha1, hb1⟩ := (B0145_rep_pos' hS hh1).1 a₁ b₁ hrep1_0
  obtain ⟨hc1, hd1⟩ := (B0145_rep_pos' hS hh1).2 c₁ d₁ hrep1_2
  obtain ⟨haK, hbK⟩ := (B0145_rep_pos' hS hhK).1 aK bK hrepK_0
  obtain ⟨hcK, hdK⟩ := (B0145_rep_pos' hS hhK).2 cK dK hrepK_2
  obtain ⟨hsa, hsb, hsc, hsd⟩ := walk_shift_ends hS hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨hq_lt, hq'_lt, hp_le, hs_le, hp'_le, hs'_le⟩ :=
    aa_basic_bounds hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨x₁, γ₁, η₁, hx1, hrepX1⟩ := (B0145_reps' hS hh1).2.2
  obtain ⟨xK, γK, ηK, hxK, hrepXK⟩ := (B0145_reps' hS hhK).2.2
  have h61 := lemma_6_1_6axis_proved hS hK hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK
  have hm1_bd : bK + 1 ≤ minMult3 (gUp g) 0 := h61.2.1.1
  have hm5_bd : dK + 1 ≤ minMult3 (gUp g) 2 := h61.2.1.2.1
  have hm0'_bd : a₁ + 1 ≤ minMult3 (gDn g) 0 := h61.2.1.2.2.1
  have hm4'_bd : c₁ + 1 ≤ minMult3 (gDn g) 2 := h61.2.1.2.2.2.1
  have hs0 : (g 1 : ℤ) = g 0 + δ := by exact_mod_cast hS.step 0
  have hs1 : (g 3 : ℤ) = g 2 + δ := by exact_mod_cast hS.step 1
  have hs2 : (g 5 : ℤ) = g 4 + δ := by exact_mod_cast hS.step 2
  have hpqs : (D.p * g 1 + D.q * g 3 + D.s * g 5 : ℤ) = (h₁ : ℤ) - δ - g 3 := by
    simpa [Z_UP, dot3, gUp] using D.hpqs
  have hpqs' : (D.p' * g 0 + D.q' * g 2 + D.s' * g 4 : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) - g 2 := by
    simpa [Z_DN, dot3, gDn] using D.hpqs'
  have hKs : (K - 1) * δ + δ = K * δ := by
    have : K = (K - 1) + 1 := by omega
    conv_rhs => rw [this, add_mul, one_mul]
  have hKs_z : ((h₁ + K * δ : ℕ) : ℤ) = ((h₁ + (K - 1) * δ : ℕ) : ℤ) + δ := by
    exact_mod_cast (show h₁ + (K - 1) * δ + δ = h₁ + K * δ by omega).symm
  -- Part (2a): UP pinning when `1 ≤ D.p ∧ 1 ≤ D.s`
  have hpin_up : 1 ≤ D.p → 1 ≤ D.s → ∃ κ : ℕ, 1 ≤ κ ∧
      ![D.p - 1, D.q + κ, D.s - 1] ∈ Z_UP g (F - δ) ∧ (β₁ + 1) * g 1 + (ε₁ + 1) * g 5 = κ * g 3 := by
    intro hp1 hs1'
    have hnotI : ![D.p - 1, D.q + 1, D.s - 1] ∉ I_UP H g δ := by
      intro ⟨m, hmH, hmeq⟩
      simp only [W_UP, dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at hmeq
      apply h1_nc 1 (by decide) 5 (by decide)
      refine ⟨m, hmH, ?_⟩
      have _cp : ((D.p - 1 : ℕ) : ℤ) = (D.p : ℤ) - 1 := by omega
      have _cs : ((D.s - 1 : ℕ) : ℤ) = (D.s : ℤ) - 1 := by omega
      push_cast at hmeq; rw [_cp, _cs] at hmeq; linarith only [hmeq, hpqs]
    have hD : ![D.p - 1, D.q + 1, D.s - 1] ∈ D_UP g F δ := by
      by_contra hnotD; exact hnotI (((proposition_2_4_z3dual_proved hS).1.1 _).mpr hnotD)
    obtain ⟨P1, hP1Z, hP1le⟩ := hD
    have hu1_le : P1 0 ≤ D.p - 1 := by
      by_contra hgt
      have hI : ![D.p, D.q + 1, D.s - 1] ∈ I_UP H g δ := by
        obtain ⟨m, hmH, hmeq⟩ := hv1_5
        refine ⟨m, hmH, ?_⟩
        simp only [W_UP, dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        have _cs : ((D.s - 1 : ℕ) : ℤ) = (D.s : ℤ) - 1 := by omega
        push_cast; rw [_cs]; linarith only [hmeq, hpqs]
      exact ((proposition_2_4_z3dual_proved hS).1.1 _).mp hI
        ⟨P1, hP1Z, fun i => by have := hP1le 0; have := hP1le 1; have := hP1le 2; fin_cases i <;> simp at * <;> omega⟩
    have hw1_le : P1 2 ≤ D.s - 1 := by
      by_contra hgt
      have hI : ![D.p - 1, D.q + 1, D.s] ∈ I_UP H g δ := by
        obtain ⟨m, hmH, hmeq⟩ := hv1_1
        refine ⟨m, hmH, ?_⟩
        simp only [W_UP, dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        have _cp : ((D.p - 1 : ℕ) : ℤ) = (D.p : ℤ) - 1 := by omega
        push_cast; rw [_cp]; linarith only [hmeq, hpqs]
      exact ((proposition_2_4_z3dual_proved hS).1.1 _).mp hI
        ⟨P1, hP1Z, fun i => by have := hP1le 0; have := hP1le 1; have := hP1le 2; fin_cases i <;> simp at * <;> omega⟩
    have hu1_eq : P1 0 = D.p - 1 := by have := hP1le 0; simp at this; omega
    have hw1_eq : P1 2 = D.s - 1 := by have := hP1le 2; simp at this; omega
    have hv1_ge : D.q + 1 ≤ P1 1 := by have := hP1le 1; simp at this; omega
    set κ := P1 1 - D.q
    have hP1_eq : ![D.p - 1, D.q + κ, D.s - 1] = P1 := by
      funext i; fin_cases i <;> simp [hu1_eq, hw1_eq]; omega
    have hP1Z' : ![D.p - 1, D.q + κ, D.s - 1] ∈ Z_UP g (F - δ) := hP1_eq.symm ▸ hP1Z
    refine ⟨κ, by omega, hP1Z', ?_⟩
    have h1 : ((D.p - 1 : ℕ) : ℤ) * g 1 + ((D.q + κ : ℕ) : ℤ) * g 3 + ((D.s - 1 : ℕ) : ℤ) * g 5 = F - δ := by
      simpa [Z_UP, dot3, gUp] using hP1Z'
    have h2 : ((β₁ + D.p : ℕ) : ℤ) * g 1 + (D.q : ℤ) * g 3 + ((ε₁ + D.s : ℕ) : ℤ) * g 5 = F - δ := by
      simpa [Z_UP, dot3, gUp] using hP2
    have hZ : (((β₁ + 1) * g 1 + (ε₁ + 1) * g 5 : ℕ) : ℤ) = ((κ * g 3 : ℕ) : ℤ) := by
      have _cp : ((D.p - 1 : ℕ) : ℤ) = (D.p : ℤ) - 1 := by omega
      have _cs : ((D.s - 1 : ℕ) : ℤ) = (D.s : ℤ) - 1 := by omega
      rw [_cp, _cs] at h1; push_cast at h1 h2 ⊢; linarith only [h1, h2]
    exact_mod_cast hZ
  -- Mirror DN pinning when `1 ≤ D.p' ∧ 1 ≤ D.s'`
  have hpin_dn : 1 ≤ D.p' → 1 ≤ D.s' → ∃ κ' : ℕ, 1 ≤ κ' ∧
      ![D.p' - 1, D.q' + κ', D.s' - 1] ∈ Z_DN g (F + δ) ∧ (β₁ + 1) * g 0 + (ε₁ + 1) * g 4 = κ' * g 2 := by
    intro hp'1 hs'1
    have hnotI : ![D.p' - 1, D.q' + 1, D.s' - 1] ∉ I_DN H g δ := by
      intro ⟨m, hmH, hmeq⟩
      simp only [W_DN, dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at hmeq
      apply hK_nc 0 (by decide) 4 (by decide)
      refine ⟨m, hmH, ?_⟩
      have _cp : ((D.p' - 1 : ℕ) : ℤ) = (D.p' : ℤ) - 1 := by omega
      have _cs : ((D.s' - 1 : ℕ) : ℤ) = (D.s' : ℤ) - 1 := by omega
      push_cast at hmeq; rw [_cp, _cs] at hmeq; linarith only [hmeq, hpqs', hKs_z]
    have hD : ![D.p' - 1, D.q' + 1, D.s' - 1] ∈ D_DN g F δ := by
      by_contra hnotD; exact hnotI (((proposition_2_4_z3dual_proved hS).1.2 _).mpr hnotD)
    obtain ⟨Q1, hQ1Z, hQ1le⟩ := hD
    have hu1_le : Q1 0 ≤ D.p' - 1 := by
      by_contra hgt
      have hI : ![D.p', D.q' + 1, D.s' - 1] ∈ I_DN H g δ := by
        obtain ⟨m, hmH, hmeq⟩ := hvK_4
        refine ⟨m, hmH, ?_⟩
        simp only [W_DN, dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        have _cs : ((D.s' - 1 : ℕ) : ℤ) = (D.s' : ℤ) - 1 := by omega
        push_cast; rw [_cs]; linarith only [hmeq, hpqs', hKs_z]
      exact ((proposition_2_4_z3dual_proved hS).1.2 _).mp hI
        ⟨Q1, hQ1Z, fun i => by have := hQ1le 0; have := hQ1le 1; have := hQ1le 2; fin_cases i <;> simp at * <;> omega⟩
    have hw1_le : Q1 2 ≤ D.s' - 1 := by
      by_contra hgt
      have hI : ![D.p' - 1, D.q' + 1, D.s'] ∈ I_DN H g δ := by
        obtain ⟨m, hmH, hmeq⟩ := hvK_0
        refine ⟨m, hmH, ?_⟩
        simp only [W_DN, dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        have _cp : ((D.p' - 1 : ℕ) : ℤ) = (D.p' : ℤ) - 1 := by omega
        push_cast; rw [_cp]; linarith only [hmeq, hpqs', hKs_z]
      exact ((proposition_2_4_z3dual_proved hS).1.2 _).mp hI
        ⟨Q1, hQ1Z, fun i => by have := hQ1le 0; have := hQ1le 1; have := hQ1le 2; fin_cases i <;> simp at * <;> omega⟩
    have hu1_eq : Q1 0 = D.p' - 1 := by have := hQ1le 0; simp at this; omega
    have hw1_eq : Q1 2 = D.s' - 1 := by have := hQ1le 2; simp at this; omega
    have hv1_ge : D.q' + 1 ≤ Q1 1 := by have := hQ1le 1; simp at this; omega
    set κ' := Q1 1 - D.q'
    have hQ1_eq : ![D.p' - 1, D.q' + κ', D.s' - 1] = Q1 := by
      funext i; fin_cases i <;> simp [hu1_eq, hw1_eq]; omega
    have hQ1Z' : ![D.p' - 1, D.q' + κ', D.s' - 1] ∈ Z_DN g (F + δ) := hQ1_eq.symm ▸ hQ1Z
    refine ⟨κ', by omega, hQ1Z', ?_⟩
    have h1 : ((D.p' - 1 : ℕ) : ℤ) * g 0 + ((D.q' + κ' : ℕ) : ℤ) * g 2 + ((D.s' - 1 : ℕ) : ℤ) * g 4 = F + δ := by
      simpa [Z_DN, dot3, gDn] using hQ1Z'
    have h2 : ((β₁ + D.p' : ℕ) : ℤ) * g 0 + (D.q' : ℤ) * g 2 + ((ε₁ + D.s' : ℕ) : ℤ) * g 4 = F + δ := by
      simpa [Z_DN, dot3, gDn] using hP2'
    have hZ : (((β₁ + 1) * g 0 + (ε₁ + 1) * g 4 : ℕ) : ℤ) = ((κ' * g 2 : ℕ) : ℤ) := by
      have _cp : ((D.p' - 1 : ℕ) : ℤ) = (D.p' : ℤ) - 1 := by omega
      have _cs : ((D.s' - 1 : ℕ) : ℤ) = (D.s' : ℤ) - 1 := by omega
      rw [_cp, _cs] at h1; push_cast at h1 h2 ⊢; linarith only [h1, h2]
    exact_mod_cast hZ
  -- Part (2b): Interior pinning `κ = κ' = K + 2`, `gcd = 1`, exact minimal Herzog relations
  have hpin_int : 1 ≤ D.p → 1 ≤ D.s → 1 ≤ D.p' → 1 ≤ D.s' →
      Nat.gcd (β₁ + 1) (ε₁ + 1) = 1 ∧
      minMult3 (gUp g) 1 = K + 2 ∧ IsHerzogRel3 (gUp g) 1 ![β₁ + 1, 0, ε₁ + 1] ∧
      minMult3 (gDn g) 1 = K + 2 ∧ IsHerzogRel3 (gDn g) 1 ![β₁ + 1, 0, ε₁ + 1] := by
    intro hp1 hs1' hp'1 hs'1
    obtain ⟨κ, hκ1, hP1Z, hκ_rel⟩ := hpin_up hp1 hs1'
    obtain ⟨κ', hκ'1, hQ1Z, hκ'_rel⟩ := hpin_dn hp'1 hs'1
    have hκ_lt : D.q + κ < cHi6 g 1 := by
      have := ((proposition_2_4_z3dual_proved hS).2.1.1 _ hP1Z).2.1; simp at this; exact this
    have hκ_sub : ((κ : ℤ) - κ') * g 2 = ((K : ℤ) + 2 - κ) * δ := by
      have h1 : ((β₁ + 1 : ℕ) : ℤ) * g 1 + ((ε₁ + 1 : ℕ) : ℤ) * g 5 = (κ : ℤ) * g 3 := by exact_mod_cast hκ_rel
      have h2 : ((β₁ + 1 : ℕ) : ℤ) * g 0 + ((ε₁ + 1 : ℕ) : ℤ) * g 4 = (κ' : ℤ) * g 2 := by exact_mod_cast hκ'_rel
      push_cast at h1 h2; simp only [hs0, hs1, hs2] at h1 ⊢
      have hsumz : (β₁ : ℤ) + ε₁ = K := by exact_mod_cast hsum
      nlinarith only [h1, h2, hsumz]
    have hκ_eq : κ = K + 2 ∧ κ' = K + 2 := by
      have hg2p : (0 : ℤ) < g 2 := by exact_mod_cast hS.gen_pos 2
      have hδp : (0 : ℤ) < δ := by exact_mod_cast hS.hδ
      by_cases hgt : κ' < κ
      · exfalso
        have hpos : (0 : ℤ) < ((K : ℤ) + 2 - κ) * δ := by nlinarith only [hκ_sub, hgt, hg2p]
        have hj_pos : 1 ≤ K + 2 - κ := by
          by_contra hle
          have hle' : (K : ℤ) + 2 - κ ≤ 0 := by omega
          have : ((K : ℤ) + 2 - κ) * δ ≤ 0 := by nlinarith only [hle', hδp]
          linarith only [hpos, this]
        set j := K + 2 - κ
        have hj_le : j ≤ K := by omega
        -- `hK = h_{K - j} + (κ - κ') g 2` -> `hK - g 2 ∈ H`!
        apply hK_no2
        by_cases hjK : j = K
        · -- `h_{K - j} = h₀ = (a₁ + 1) g 0 + (b₁ - 1) g 1 ∈ H`
          refine ⟨(a₁ + 1) * g 0 + (b₁ - 1) * g 1 + (κ - κ' - 1) * g 2,
            by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS (a₁ + 1) (b₁ - 1) (κ - κ' - 1) 0 0 0, ?_⟩
          have e10 : (a₁ : ℤ) * g 0 + b₁ * g 1 = h₁ := by exact_mod_cast hrep1_0.2.2
          have hK2 := D.hK
          have _cb : ((b₁ - 1 : ℕ) : ℤ) = (b₁ : ℤ) - 1 := by rw [Nat.cast_sub hb1]; simp
          have _ck : ((κ - κ' - 1 : ℕ) : ℤ) = (κ : ℤ) - κ' - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
          have _ck1 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by rw [Nat.cast_sub (by linarith)]; simp
          have hκ2 : (κ : ℤ) = 2 := by exact_mod_cast (show κ = 2 by omega)
          rw [hκ2] at hκ_sub _ck; push_cast; rw [_cb, _ck, _ck1]; rw [hs0] at e10 ⊢; linarith only [e10, hκ_sub]
        · have hmem_prev := (B0145_spec' hS (hcont.2 (K - 1 - j) (by omega))).1
          refine ⟨(h₁ + (K - 1 - j) * δ) + (κ - κ' - 1) * g 2,
            H.add_mem hmem_prev (H.nsmul_mem (hS.gen_mem 2) _), ?_⟩
          have hK2 := D.hK
          have _ck : ((κ - κ' - 1 : ℕ) : ℤ) = (κ : ℤ) - κ' - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
          have _cj : ((K - 1 - j : ℕ) : ℤ) = ((K - 1 : ℕ) : ℤ) - ((K : ℤ) + 2 - κ) := by
            have hle1 : j ≤ K - 1 := by omega
            have hle2 : κ ≤ K + 2 := by omega
            rw [Nat.cast_sub hle1]; dsimp only [j]; rw [Nat.cast_sub hle2]; push_cast; ring
          push_cast; rw [_ck, _cj]; linarith only [hκ_sub]
      · by_cases hlt : κ < κ'
        · exfalso
          have hmul : ((κ' - κ : ℕ) : ℤ) * g 2 = ((κ - (K + 2) : ℕ) : ℤ) * δ := by
            have hneg : ((K : ℤ) + 2 - κ) * δ < 0 := by nlinarith only [hκ_sub, hlt, hg2p]
            have hκ_gt : K + 2 < κ := by
              by_contra hle
              have hle' : 0 ≤ (K : ℤ) + 2 - κ := by omega
              have : 0 ≤ ((K : ℤ) + 2 - κ) * δ := by nlinarith only [hle', hδp]
              linarith only [hneg, this]
            have _c1 : ((κ' - κ : ℕ) : ℤ) = (κ' : ℤ) - κ := by omega
            have _c2 : ((κ - (K + 2) : ℕ) : ℤ) = (κ : ℤ) - (K + 2) := by omega
            rw [_c1, _c2]; linarith only [hκ_sub]
          have hmul2 : (((κ' - κ) + (κ - (K + 2)) : ℕ) : ℤ) * g 2 = ((κ - (K + 2) : ℕ) : ℤ) * g 3 := by
            push_cast; rw [hs1]; linarith only [hmul]
          obtain ⟨t, _, ht2⟩ := cLo_cHi_dvd_of_mul_eq' hS 1 hmul2
          have hchi_pos : (0 : ℤ) < cHi6 g 1 := by exact_mod_cast cHi_pos (k := 3) hS 1
          have hκ_gt : K + 2 < κ := by
            have hneg : ((K : ℤ) + 2 - κ) * δ < 0 := by nlinarith only [hκ_sub, hlt, hg2p]
            by_contra hle
            have hle' : 0 ≤ (K : ℤ) + 2 - κ := by omega
            have : 0 ≤ ((K : ℤ) + 2 - κ) * δ := by nlinarith only [hle', hδp]
            linarith only [hneg, this]
          have ht_pos : 1 ≤ t := by
            have : (0 : ℤ) < t * cHi6 g 1 := by omega
            nlinarith only [this, hchi_pos]
          have _ck : ((κ - (K + 2) : ℕ) : ℤ) = (κ : ℤ) - (K + 2) := by
            rw [Nat.cast_sub (by linarith)]; push_cast; ring
          rw [_ck] at ht2
          have hκ_lt_z : (D.q : ℤ) + κ < cHi6 g 1 := by exact_mod_cast hκ_lt
          have hκ_gt_z : (K : ℤ) + 2 < κ := by exact_mod_cast hκ_gt
          have hq0 : (0 : ℤ) ≤ D.q := by omega
          nlinarith only [ht2, ht_pos, hκ_lt_z, hκ_gt_z, hq0]
        · have hkk : κ = κ' := by omega
          rw [hkk, sub_self, zero_mul] at hκ_sub
          rcases mul_eq_zero.mp hκ_sub.symm with h0 | h0 <;> omega
    rw [hκ_eq.1] at hκ_rel; rw [hκ_eq.2] at hκ'_rel
    -- `gcd(β₁ + 1, ε₁ + 1) = 1`
    have hgcd1 : Nat.gcd (β₁ + 1) (ε₁ + 1) = 1 := by
      set d := Nat.gcd (β₁ + 1) (ε₁ + 1)
      by_contra hne
      have hd2 : 2 ≤ d := by
        have : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega); omega
      have hd_b : d ∣ β₁ + 1 := Nat.gcd_dvd_left _ _
      have hd_e : d ∣ ε₁ + 1 := Nat.gcd_dvd_right _ _
      have hd_K2 : d ∣ K + 2 := by
        have : K + 2 = (β₁ + 1) + (ε₁ + 1) := by omega
        rw [this]; exact dvd_add hd_b hd_e
      obtain ⟨b', hb'⟩ := hd_b; obtain ⟨e', he'⟩ := hd_e; obtain ⟨k', hk'⟩ := hd_K2
      have hred : b' * g 1 + e' * g 5 = k' * g 3 := by
        have : d * (b' * g 1 + e' * g 5) = d * (k' * g 3) := by
          calc d * (b' * g 1 + e' * g 5) = (d * b') * g 1 + (d * e') * g 5 := by ring
            _ = (β₁ + 1) * g 1 + (ε₁ + 1) * g 5 := by rw [← hb', ← he']
            _ = (K + 2) * g 3 := hκ_rel
            _ = (d * k') * g 3 := by rw [hk']
            _ = d * (k' * g 3) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      have hb'_le : b' ≤ β₁ := by
        have : 2 * b' ≤ d * b' := Nat.mul_le_mul_right b' hd2
        have hb'_pos : 1 ≤ b' := by
          by_contra hz
          have h0 : b' = 0 := by omega
          rw [h0, mul_zero] at hb'; omega
        omega
      have he'_le : e' ≤ ε₁ := by
        have : 2 * e' ≤ d * e' := Nat.mul_le_mul_right e' hd2
        have he'_pos : 1 ≤ e' := by
          by_contra hz
          have h0 : e' = 0 := by omega
          rw [h0, mul_zero] at he'; omega
        omega
      have hk'_pos : 1 ≤ k' := by
        by_contra hz
        have h0 : k' = 0 := by omega
        rw [h0, mul_zero] at hk'; omega
      -- Substitute `b' g 1 + e' g 5 = k' g 3` into `W₁ = β₁ g 1 + ε₁ g 5` -> `W₁ - g 3 = F - h₁ ∈ H`!
      apply (hS.symmetric _).mp ⟨h₁, hh1_mem, rfl⟩
      refine ⟨(β₁ - b') * g 1 + (k' - 1) * g 3 + (ε₁ - e') * g 5,
        by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 (β₁ - b') 0 (k' - 1) 0 (ε₁ - e'), ?_⟩
      have hb_s : β₁ * g 1 = (β₁ - b') * g 1 + b' * g 1 := by
        have : β₁ = (β₁ - b') + b' := by omega
        conv_lhs => rw [this, add_mul]
      have he_s : ε₁ * g 5 = (ε₁ - e') * g 5 + e' * g 5 := by
        have : ε₁ = (ε₁ - e') + e' := by omega
        conv_lhs => rw [this, add_mul]
      have hk_s : k' * g 3 = (k' - 1) * g 3 + g 3 := by
        have : k' = (k' - 1) + 1 := by omega
        conv_lhs => rw [this, add_mul, one_mul]
      have hnat : (β₁ - b') * g 1 + (k' - 1) * g 3 + (ε₁ - e') * g 5 + g 3 = β₁ * g 1 + ε₁ * g 5 := by
        linarith only [hb_s, he_s, hk_s, hred]
      have hZ : (((β₁ - b') * g 1 + (k' - 1) * g 3 + (ε₁ - e') * g 5 : ℕ) : ℤ) + g 3 = ((β₁ * g 1 + ε₁ * g 5 : ℕ) : ℤ) := by
        exact_mod_cast hnat
      linarith only [hZ, hW1]
    -- Minimality of `m₃ = K + 2` in `S_UP`
    have hm3_eq : minMult3 (gUp g) 1 = K + 2 := by
      have hle : minMult3 (gUp g) 1 ≤ K + 2 := by
        apply minMult3_le (r := ![β₁ + 1, 0, ε₁ + 1]) (by omega) (by simp)
        simpa [dot3, gUp] using hκ_rel.symm
      obtain ⟨hm3_pos, r, hr1, hrel⟩ := minMult3_spec (gUp g) (gUp_pos hS) 1
      change minMult3 (gUp g) 1 * g 3 = r 0 * g 1 + r 1 * g 3 + r 2 * g 5 at hrel
      simp only [hr1, zero_mul, add_zero] at hrel
      by_contra hne
      have hlt : minMult3 (gUp g) 1 < K + 2 := by omega
      -- Case 1: `r 0 ≤ β₁ + D.p ∧ r 2 ≤ ε₁ + D.s`
      by_cases hfit : r 0 ≤ β₁ + D.p ∧ r 2 ≤ ε₁ + D.s
      · have hP_new : ![β₁ + D.p - r 0, D.q + minMult3 (gUp g) 1, ε₁ + D.s - r 2] ∈ Z_UP g (F - δ) := by
          change (((β₁ + D.p - r 0) * g 1 + (D.q + minMult3 (gUp g) 1) * g 3 + (ε₁ + D.s - r 2) * g 5 : ℕ) : ℤ) = F - δ
          have h2 : (((β₁ + D.p) * g 1 + D.q * g 3 + (ε₁ + D.s) * g 5 : ℕ) : ℤ) = F - δ := by
            simpa [Z_UP, dot3, gUp] using hP2
          have _c0 : ((β₁ + D.p - r 0 : ℕ) : ℤ) = (β₁ : ℤ) + D.p - r 0 := by omega
          have _c2 : ((ε₁ + D.s - r 2 : ℕ) : ℤ) = (ε₁ : ℤ) + D.s - r 2 := by omega
          have hrelz : (minMult3 (gUp g) 1 : ℤ) * g 3 = r 0 * g 1 + r 2 * g 5 := by exact_mod_cast hrel
          push_cast at h2 hrelz ⊢; rw [_c0, _c2]; linarith only [h2, hrelz]
        -- Must avoid `V_A, V_B ∈ I_UP` -> `r 0 ≥ β₁ + 1` and `r 2 ≥ ε₁ + 1`!
        have hr0_ge : β₁ + 1 ≤ r 0 := by
          by_contra hlt0
          exact ((proposition_2_4_z3dual_proved hS).1.1 _).mp hVA
            ⟨_, hP_new, fun i => by fin_cases i <;> simp <;> omega⟩
        have hr2_ge : ε₁ + 1 ≤ r 2 := by
          by_contra hlt2
          exact ((proposition_2_4_z3dual_proved hS).1.1 _).mp hVB
            ⟨_, hP_new, fun i => by fin_cases i <;> simp <;> omega⟩
        -- Then `minMult3 (gUp g) 1 * g 3 = r 0 g 1 + r 2 g 5 ≥ (β₁ + 1) g 1 + (ε₁ + 1) g 5 = (K + 2) g 3`, contradicting `hlt`!
        have h1 : (β₁ + 1) * g 1 ≤ r 0 * g 1 := Nat.mul_le_mul_right _ hr0_ge
        have h2 : (ε₁ + 1) * g 5 ≤ r 2 * g 5 := Nat.mul_le_mul_right _ hr2_ge
        have h3 : minMult3 (gUp g) 1 * g 3 + g 3 ≤ (K + 2) * g 3 := by
          have := Nat.mul_le_mul_right (g 3) (show minMult3 (gUp g) 1 + 1 ≤ K + 2 by omega)
          linarith
        have := hS.gen_pos 3; omega
      · -- Case 2: either `r 0 > β₁ + D.p` (and `r 2 ≤ ε₁`) or `r 2 > ε₁ + D.s` (and `r 0 ≤ β₁`)!
        have hor : (β₁ + D.p < r 0 ∧ r 2 ≤ ε₁) ∨ (ε₁ + D.s < r 2 ∧ r 0 ≤ β₁) := by
          by_contra hboth
          have h1 : (β₁ + 1) * g 1 ≤ r 0 * g 1 := Nat.mul_le_mul_right _ (by omega)
          have h2 : (ε₁ + 1) * g 5 ≤ r 2 * g 5 := Nat.mul_le_mul_right _ (by omega)
          have h3 : minMult3 (gUp g) 1 * g 3 + g 3 ≤ (K + 2) * g 3 := by
            have := Nat.mul_le_mul_right (g 3) (show minMult3 (gUp g) 1 + 1 ≤ K + 2 by omega)
            linarith
          have := hS.gen_pos 3; omega
        rcases hor with ⟨hr0_gt, hr2_le⟩ | ⟨hr2_gt, hr0_le⟩
        · -- Subtracting from `(K + 2) g 3 = (β₁ + 1) g 1 + (ε₁ + 1) g 5` gives `(ε₁ + 1 - r 2) g 5 = (r 0 - (β₁ + 1)) g 1 + (K + 2 - m₃) g 3`!
          have hm5_le : minMult3 (gUp g) 2 ≤ ε₁ + 1 - r 2 := by
            apply minMult3_le (r := ![r 0 - (β₁ + 1), K + 2 - minMult3 (gUp g) 1, 0]) (by omega) (by simp)
            simp only [dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
            have hZ : (((ε₁ + 1 - r 2) * g 5 : ℕ) : ℤ) =
                (((r 0 - (β₁ + 1)) * g 1 + (K + 2 - minMult3 (gUp g) 1) * g 3 : ℕ) : ℤ) := by
              have _c0 : ((ε₁ + 1 - r 2 : ℕ) : ℤ) = (ε₁ : ℤ) + 1 - r 2 := by omega
              have _c1 : ((r 0 - (β₁ + 1) : ℕ) : ℤ) = (r 0 : ℤ) - (β₁ + 1) := by omega
              have _c2 : ((K + 2 - minMult3 (gUp g) 1 : ℕ) : ℤ) = (K : ℤ) + 2 - minMult3 (gUp g) 1 := by omega
              have h1 : ((β₁ + 1 : ℕ) : ℤ) * g 1 + ((ε₁ + 1 : ℕ) : ℤ) * g 5 = ((K + 2 : ℕ) : ℤ) * g 3 := by exact_mod_cast hκ_rel
              have h2 : (minMult3 (gUp g) 1 : ℤ) * g 3 = r 0 * g 1 + r 2 * g 5 := by exact_mod_cast hrel
              push_cast at h1 ⊢; rw [_c0, _c1, _c2]; linarith only [h1, h2]
            exact_mod_cast hZ
          -- Forces `d₁ = 1, β₁ = 0, r 2 = 0, dK + 1 = ε₁ + 1` -> substitute into `h_{K+1}` gives `hK - g 2 ∈ H`!
          have hd1_1 : d₁ = 1 := by omega
          have hβ0 : β₁ = 0 := by omega
          have hr2_0 : r 2 = 0 := by omega
          have hdK_eq : dK + 1 = ε₁ + 1 := by omega
          have hK1_2 : (cK - 1) * g 4 + (dK + 1) * g 5 = h₁ + K * δ := by
            have e2 : cK * g 4 + dK * g 5 = h₁ + (K - 1) * δ := hrepK_2.2.2
            have hc' : cK * g 4 = (cK - 1) * g 4 + g 4 := by
              have : cK = (cK - 1) + 1 := by omega
              conv_lhs => rw [this, add_mul, one_mul]
            have hs2' : g 5 = g 4 + δ := hS.step 2
            linarith only [e2, hc', hs2', hKs]
          apply hK_no2
          refine ⟨(r 0 - 1) * g 1 + (K + 2 - minMult3 (gUp g) 1 - 1) * g 3 + (cK - 1) * g 4,
            by simpa only [zero_mul, add_zero, zero_add] using
              linComb_mem hS 0 (r 0 - 1) 0 (K + 2 - minMult3 (gUp g) 1 - 1) (cK - 1) 0, ?_⟩
          have _c0 : ((r 0 - 1 : ℕ) : ℤ) = (r 0 : ℤ) - 1 := by omega
          have _c1 : ((K + 2 - minMult3 (gUp g) 1 - 1 : ℕ) : ℤ) = (K : ℤ) + 2 - minMult3 (gUp g) 1 - 1 := by omega
          have _c2 : ((cK - 1 : ℕ) : ℤ) = (cK : ℤ) - 1 := by omega
          have h1 : ((β₁ + 1 : ℕ) : ℤ) * g 1 + ((ε₁ + 1 : ℕ) : ℤ) * g 5 = ((K + 2 : ℕ) : ℤ) * g 3 := by exact_mod_cast hκ_rel
          have h2 : (minMult3 (gUp g) 1 : ℤ) * g 3 = r 0 * g 1 + r 2 * g 5 := by exact_mod_cast hrel
          have h3 : (((cK - 1) * g 4 + (dK + 1) * g 5 : ℕ) : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) := by exact_mod_cast hK1_2
          rw [hβ0] at h1; rw [hr2_0] at h2; rw [hdK_eq] at h3
          push_cast at h1 h2 h3 hKs_z ⊢; rw [_c2] at h3; rw [_c0, _c1, _c2]; linarith only [h1, h2, h3, hs1, hKs_z]
        · -- Mirror: `r 2 > ε₁ + D.s ∧ r 0 ≤ β₁` -> `m₁ ≤ β₁ + 1 - r 0` forces `b₁ = 1, ε₁ = 0, r 0 = 0`, `hK - g 2 ∈ H`!
          have hm1_le : minMult3 (gUp g) 0 ≤ β₁ + 1 - r 0 := by
            apply minMult3_le (r := ![0, K + 2 - minMult3 (gUp g) 1, r 2 - (ε₁ + 1)]) (by omega) (by simp)
            simp only [dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons, zero_mul, zero_add]
            have hZ : (((β₁ + 1 - r 0) * g 1 : ℕ) : ℤ) =
                (((K + 2 - minMult3 (gUp g) 1) * g 3 + (r 2 - (ε₁ + 1)) * g 5 : ℕ) : ℤ) := by
              have _c0 : ((β₁ + 1 - r 0 : ℕ) : ℤ) = (β₁ : ℤ) + 1 - r 0 := by omega
              have _c1 : ((r 2 - (ε₁ + 1) : ℕ) : ℤ) = (r 2 : ℤ) - (ε₁ + 1) := by omega
              have _c2 : ((K + 2 - minMult3 (gUp g) 1 : ℕ) : ℤ) = (K : ℤ) + 2 - minMult3 (gUp g) 1 := by omega
              have h1 : ((β₁ + 1 : ℕ) : ℤ) * g 1 + ((ε₁ + 1 : ℕ) : ℤ) * g 5 = ((K + 2 : ℕ) : ℤ) * g 3 := by exact_mod_cast hκ_rel
              have h2 : (minMult3 (gUp g) 1 : ℤ) * g 3 = r 0 * g 1 + r 2 * g 5 := by exact_mod_cast hrel
              push_cast at h1 ⊢; rw [_c0, _c1, _c2]; linarith only [h1, h2]
            exact_mod_cast hZ
          have hb1_1 : b₁ = 1 := by omega
          have hε0 : ε₁ = 0 := by omega
          have hr0_0 : r 0 = 0 := by omega
          have hbK_eq : bK + 1 = β₁ + 1 := by omega
          have hK1_0 : (aK - 1) * g 0 + (bK + 1) * g 1 = h₁ + K * δ := by
            have e0 : aK * g 0 + bK * g 1 = h₁ + (K - 1) * δ := hrepK_0.2.2
            have ha' : aK * g 0 = (aK - 1) * g 0 + g 0 := by
              have : aK = (aK - 1) + 1 := by omega
              conv_lhs => rw [this, add_mul, one_mul]
            have hs0' : g 1 = g 0 + δ := hS.step 0
            linarith only [e0, ha', hs0', hKs]
          apply hK_no2
          refine ⟨(aK - 1) * g 0 + (K + 2 - minMult3 (gUp g) 1 - 1) * g 3 + (r 2 - 1) * g 5,
            by simpa only [zero_mul, add_zero, zero_add] using
              linComb_mem hS (aK - 1) 0 0 (K + 2 - minMult3 (gUp g) 1 - 1) 0 (r 2 - 1), ?_⟩
          have _c0 : ((r 2 - 1 : ℕ) : ℤ) = (r 2 : ℤ) - 1 := by omega
          have _c1 : ((K + 2 - minMult3 (gUp g) 1 - 1 : ℕ) : ℤ) = (K : ℤ) + 2 - minMult3 (gUp g) 1 - 1 := by omega
          have _c2 : ((aK - 1 : ℕ) : ℤ) = (aK : ℤ) - 1 := by omega
          have h1 : ((β₁ + 1 : ℕ) : ℤ) * g 1 + ((ε₁ + 1 : ℕ) : ℤ) * g 5 = ((K + 2 : ℕ) : ℤ) * g 3 := by exact_mod_cast hκ_rel
          have h2 : (minMult3 (gUp g) 1 : ℤ) * g 3 = r 0 * g 1 + r 2 * g 5 := by exact_mod_cast hrel
          have h3 : (((aK - 1) * g 0 + (bK + 1) * g 1 : ℕ) : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) := by exact_mod_cast hK1_0
          rw [hε0] at h1; rw [hr0_0] at h2; rw [hbK_eq] at h3
          push_cast at h1 h2 h3 hKs_z ⊢; rw [_c2] at h3; rw [_c0, _c1, _c2]; linarith only [h1, h2, h3, hs1, hKs_z]
    -- Minimality of `m'₂ = K + 2` in `S_DN` (exact mirror!)
    have hm2'_eq : minMult3 (gDn g) 1 = K + 2 := by
      have hle : minMult3 (gDn g) 1 ≤ K + 2 := by
        apply minMult3_le (r := ![β₁ + 1, 0, ε₁ + 1]) (by omega) (by simp)
        simpa [dot3, gDn] using hκ'_rel.symm
      obtain ⟨hm2_pos, r', hr'1, hrel⟩ := minMult3_spec (gDn g) (gDn_pos hS) 1
      change minMult3 (gDn g) 1 * g 2 = r' 0 * g 0 + r' 1 * g 2 + r' 2 * g 4 at hrel
      simp only [hr'1, zero_mul, add_zero] at hrel
      by_contra hne
      have hlt : minMult3 (gDn g) 1 < K + 2 := by omega
      by_cases hfit : r' 0 ≤ β₁ + D.p' ∧ r' 2 ≤ ε₁ + D.s'
      · have hQ_new : ![β₁ + D.p' - r' 0, D.q' + minMult3 (gDn g) 1, ε₁ + D.s' - r' 2] ∈ Z_DN g (F + δ) := by
          change (((β₁ + D.p' - r' 0) * g 0 + (D.q' + minMult3 (gDn g) 1) * g 2 + (ε₁ + D.s' - r' 2) * g 4 : ℕ) : ℤ) = F + δ
          have h2 : (((β₁ + D.p') * g 0 + D.q' * g 2 + (ε₁ + D.s') * g 4 : ℕ) : ℤ) = F + δ := by
            simpa [Z_DN, dot3, gDn] using hP2'
          have _c0 : ((β₁ + D.p' - r' 0 : ℕ) : ℤ) = (β₁ : ℤ) + D.p' - r' 0 := by omega
          have _c2 : ((ε₁ + D.s' - r' 2 : ℕ) : ℤ) = (ε₁ : ℤ) + D.s' - r' 2 := by omega
          have hrelz : (minMult3 (gDn g) 1 : ℤ) * g 2 = r' 0 * g 0 + r' 2 * g 4 := by exact_mod_cast hrel
          push_cast at h2 hrelz ⊢; rw [_c0, _c2]; linarith only [h2, hrelz]
        have hr0_ge : β₁ + 1 ≤ r' 0 := by
          by_contra hlt0
          exact ((proposition_2_4_z3dual_proved hS).1.2 _).mp hVA'
            ⟨_, hQ_new, fun i => by fin_cases i <;> simp <;> omega⟩
        have hr2_ge : ε₁ + 1 ≤ r' 2 := by
          by_contra hlt2
          exact ((proposition_2_4_z3dual_proved hS).1.2 _).mp hVB'
            ⟨_, hQ_new, fun i => by fin_cases i <;> simp <;> omega⟩
        have h1 : (β₁ + 1) * g 0 ≤ r' 0 * g 0 := Nat.mul_le_mul_right _ hr0_ge
        have h2 : (ε₁ + 1) * g 4 ≤ r' 2 * g 4 := Nat.mul_le_mul_right _ hr2_ge
        have h3 : minMult3 (gDn g) 1 * g 2 + g 2 ≤ (K + 2) * g 2 := by
          have := Nat.mul_le_mul_right (g 2) (show minMult3 (gDn g) 1 + 1 ≤ K + 2 by omega)
          linarith
        have := hS.gen_pos 2; omega
      · have hor : (β₁ + D.p' < r' 0 ∧ r' 2 ≤ ε₁) ∨ (ε₁ + D.s' < r' 2 ∧ r' 0 ≤ β₁) := by
          by_contra hboth
          have h1 : (β₁ + 1) * g 0 ≤ r' 0 * g 0 := Nat.mul_le_mul_right _ (by omega)
          have h2 : (ε₁ + 1) * g 4 ≤ r' 2 * g 4 := Nat.mul_le_mul_right _ (by omega)
          have h3 : minMult3 (gDn g) 1 * g 2 + g 2 ≤ (K + 2) * g 2 := by
            have := Nat.mul_le_mul_right (g 2) (show minMult3 (gDn g) 1 + 1 ≤ K + 2 by omega)
            linarith
          have := hS.gen_pos 2; omega
        rcases hor with ⟨hr0_gt, hr2_le⟩ | ⟨hr2_gt, hr0_le⟩
        · have hm4_le : minMult3 (gDn g) 2 ≤ ε₁ + 1 - r' 2 := by
            apply minMult3_le (r := ![r' 0 - (β₁ + 1), K + 2 - minMult3 (gDn g) 1, 0]) (by omega) (by simp)
            simp only [dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
            have hZ : (((ε₁ + 1 - r' 2) * g 4 : ℕ) : ℤ) =
                (((r' 0 - (β₁ + 1)) * g 0 + (K + 2 - minMult3 (gDn g) 1) * g 2 : ℕ) : ℤ) := by
              have _c0 : ((ε₁ + 1 - r' 2 : ℕ) : ℤ) = (ε₁ : ℤ) + 1 - r' 2 := by omega
              have _c1 : ((r' 0 - (β₁ + 1) : ℕ) : ℤ) = (r' 0 : ℤ) - (β₁ + 1) := by omega
              have _c2 : ((K + 2 - minMult3 (gDn g) 1 : ℕ) : ℤ) = (K : ℤ) + 2 - minMult3 (gDn g) 1 := by omega
              have h1 : ((β₁ + 1 : ℕ) : ℤ) * g 0 + ((ε₁ + 1 : ℕ) : ℤ) * g 4 = ((K + 2 : ℕ) : ℤ) * g 2 := by exact_mod_cast hκ'_rel
              have h2 : (minMult3 (gDn g) 1 : ℤ) * g 2 = r' 0 * g 0 + r' 2 * g 4 := by exact_mod_cast hrel
              push_cast at h1 ⊢; rw [_c0, _c1, _c2]; linarith only [h1, h2]
            exact_mod_cast hZ
          have hcK1 : cK = 1 := by omega
          have hβ0 : β₁ = 0 := by omega
          have hr2_0 : r' 2 = 0 := by omega
          have hc1_eq : c₁ + 1 = ε₁ + 1 := by omega
          apply h1_no3
          refine ⟨(r' 0 - 1) * g 0 + (K + 2 - minMult3 (gDn g) 1 - 1) * g 2 + (d₁ - 1) * g 5,
            by simpa only [zero_mul, add_zero, zero_add] using
              linComb_mem hS (r' 0 - 1) 0 (K + 2 - minMult3 (gDn g) 1 - 1) 0 0 (d₁ - 1), ?_⟩
          have e12 : (c₁ : ℤ) * g 4 + d₁ * g 5 = h₁ := by exact_mod_cast hrep1_2.2.2
          have _c0 : ((r' 0 - 1 : ℕ) : ℤ) = (r' 0 : ℤ) - 1 := by omega
          have _c1 : ((K + 2 - minMult3 (gDn g) 1 - 1 : ℕ) : ℤ) = (K : ℤ) + 2 - minMult3 (gDn g) 1 - 1 := by omega
          have _c2 : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
          have h1 : ((β₁ + 1 : ℕ) : ℤ) * g 0 + ((ε₁ + 1 : ℕ) : ℤ) * g 4 = ((K + 2 : ℕ) : ℤ) * g 2 := by exact_mod_cast hκ'_rel
          have h2 : (minMult3 (gDn g) 1 : ℤ) * g 2 = r' 0 * g 0 + r' 2 * g 4 := by exact_mod_cast hrel
          rw [hβ0] at h1; rw [hr2_0] at h2; rw [show (c₁ : ℤ) = ε₁ by omega] at e12
          push_cast at h1 h2 ⊢; rw [_c0, _c1, _c2]; linarith only [h1, h2, e12, hs1, hs2]
        · have hm0_le : minMult3 (gDn g) 0 ≤ β₁ + 1 - r' 0 := by
            apply minMult3_le (r := ![0, K + 2 - minMult3 (gDn g) 1, r' 2 - (ε₁ + 1)]) (by omega) (by simp)
            simp only [dot3, gDn, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons, zero_mul, zero_add]
            have hZ : (((β₁ + 1 - r' 0) * g 0 : ℕ) : ℤ) =
                (((K + 2 - minMult3 (gDn g) 1) * g 2 + (r' 2 - (ε₁ + 1)) * g 4 : ℕ) : ℤ) := by
              have _c0 : ((β₁ + 1 - r' 0 : ℕ) : ℤ) = (β₁ : ℤ) + 1 - r' 0 := by omega
              have _c1 : ((r' 2 - (ε₁ + 1) : ℕ) : ℤ) = (r' 2 : ℤ) - (ε₁ + 1) := by omega
              have _c2 : ((K + 2 - minMult3 (gDn g) 1 : ℕ) : ℤ) = (K : ℤ) + 2 - minMult3 (gDn g) 1 := by omega
              have h1 : ((β₁ + 1 : ℕ) : ℤ) * g 0 + ((ε₁ + 1 : ℕ) : ℤ) * g 4 = ((K + 2 : ℕ) : ℤ) * g 2 := by exact_mod_cast hκ'_rel
              have h2 : (minMult3 (gDn g) 1 : ℤ) * g 2 = r' 0 * g 0 + r' 2 * g 4 := by exact_mod_cast hrel
              push_cast at h1 ⊢; rw [_c0, _c1, _c2]; linarith only [h1, h2]
            exact_mod_cast hZ
          have haK1 : aK = 1 := by omega
          have hε0 : ε₁ = 0 := by omega
          have hr0_0 : r' 0 = 0 := by omega
          have ha1_eq : a₁ + 1 = β₁ + 1 := by omega
          apply h1_no3
          refine ⟨(b₁ - 1) * g 1 + (K + 2 - minMult3 (gDn g) 1 - 1) * g 2 + (r' 2 - 1) * g 4,
            by simpa only [zero_mul, add_zero, zero_add] using
              linComb_mem hS 0 (b₁ - 1) (K + 2 - minMult3 (gDn g) 1 - 1) 0 (r' 2 - 1) 0, ?_⟩
          have e10 : (a₁ : ℤ) * g 0 + b₁ * g 1 = h₁ := by exact_mod_cast hrep1_0.2.2
          have _c0 : ((r' 2 - 1 : ℕ) : ℤ) = (r' 2 : ℤ) - 1 := by omega
          have _c1 : ((K + 2 - minMult3 (gDn g) 1 - 1 : ℕ) : ℤ) = (K : ℤ) + 2 - minMult3 (gDn g) 1 - 1 := by omega
          have _c2 : ((b₁ - 1 : ℕ) : ℤ) = (b₁ : ℤ) - 1 := by omega
          have h1 : ((β₁ + 1 : ℕ) : ℤ) * g 0 + ((ε₁ + 1 : ℕ) : ℤ) * g 4 = ((K + 2 : ℕ) : ℤ) * g 2 := by exact_mod_cast hκ'_rel
          have h2 : (minMult3 (gDn g) 1 : ℤ) * g 2 = r' 0 * g 0 + r' 2 * g 4 := by exact_mod_cast hrel
          rw [hε0] at h1; rw [hr0_0] at h2; rw [show (a₁ : ℤ) = β₁ by omega] at e10
          push_cast at h1 h2 ⊢; rw [_c0, _c1, _c2]; linarith only [h1, h2, e10, hs0, hs1]
    exact ⟨hgcd1, hm3_eq, ⟨by simp, by rw [hm3_eq]; simpa [dot3, gUp] using hκ_rel.symm⟩,
      hm2'_eq, ⟨by simp, by rw [hm2'_eq]; simpa [dot3, gDn] using hκ'_rel.symm⟩⟩
  exact ⟨hpin_up, hpin_int⟩

set_option maxHeartbeats 800000 in
theorem aa_setup_part3 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K)
    {a₁ b₁ c₁ d₁ aK bK cK dK β₁ ε₁ : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁)
    (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK)
    (hsum : β₁ + ε₁ = K)
    (hW1 : ((β₁ * g 1 + ε₁ * g 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ))
    (hP2 : ![β₁ + D.p, D.q, ε₁ + D.s] ∈ Z_UP g (F - δ))
    (hVA : ![D.p, D.q + 1, 0] ∈ I_UP H g δ)
    (hnot_Ag1 : β₁ = 0 → D.s = d₁ → ∀ A : ℕ, bK + 1 ≤ A → A * g 1 ≠ (dK + 1) * g 5) :
    ∀ Pstar ∈ Z_UP g (F - δ), β₁ + D.p < Pstar 0 →
      Pstar 1 < D.q ∧ Pstar 2 < ε₁ + D.s ∧
      ∃ (x : ℕ) (r₁ : Fin 3 → ℕ),
        1 ≤ x ∧ IsHerzogRel3 (gUp g) 0 r₁ ∧ 1 ≤ r₁ 1 ∧ 1 ≤ r₁ 2 ∧
        ∀ t : Fin 3, (Pstar t : ℤ) =
          (![β₁ + D.p, D.q, ε₁ + D.s] t : ℤ) - (x : ℤ) * herzogVec3 (gUp g) 0 r₁ t := by
  have hK := D.hK
  have hK2 := D.hK
  have hcont := D.hwalk.1
  have hh1 : h₁ ∈ B0145 g := by simpa using hcont.2 0 (by omega)
  have hhK : h₁ + (K - 1) * δ ∈ B0145 g := hcont.2 (K - 1) (by omega)
  obtain ⟨_, _, _, _, _, hK_no2, _, _⟩ := B0145_spec' hS hhK
  obtain ⟨ha1, hb1⟩ := (B0145_rep_pos' hS hh1).1 a₁ b₁ hrep1_0
  obtain ⟨hc1, hd1⟩ := (B0145_rep_pos' hS hh1).2 c₁ d₁ hrep1_2
  obtain ⟨haK, hbK⟩ := (B0145_rep_pos' hS hhK).1 aK bK hrepK_0
  obtain ⟨hcK, hdK⟩ := (B0145_rep_pos' hS hhK).2 cK dK hrepK_2
  obtain ⟨hsa, hsb, hsc, hsd⟩ := walk_shift_ends hS hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨hq_lt, hq'_lt, hp_le, hs_le, hp'_le, hs'_le⟩ :=
    aa_basic_bounds hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨x₁, γ₁, η₁, hx1, hrepX1⟩ := (B0145_reps' hS hh1).2.2
  obtain ⟨xK, γK, ηK, hxK, hrepXK⟩ := (B0145_reps' hS hhK).2.2
  have h61 := lemma_6_1_6axis_proved hS hK hcont hrep1_0 hrep1_2 hrepK_0 hrepK_2 hx1 hrepX1 hxK hrepXK
  have hm1_bd : bK + 1 ≤ minMult3 (gUp g) 0 := h61.2.1.1
  have hm5_bd : dK + 1 ≤ minMult3 (gUp g) 2 := h61.2.1.2.1
  have hKs : (K - 1) * δ + δ = K * δ := by
    have : K = (K - 1) + 1 := by omega
    conv_rhs => rw [this, add_mul, one_mul]
  -- Part (3): Exceeding corners `Pstar ∈ Z_UP(F - δ)` with `β₁ + D.p < Pstar 0`
  have hexceed : ∀ Pstar ∈ Z_UP g (F - δ), β₁ + D.p < Pstar 0 →
      Pstar 1 < D.q ∧ Pstar 2 < ε₁ + D.s ∧
      ∃ (x : ℕ) (r₁ : Fin 3 → ℕ),
        1 ≤ x ∧ IsHerzogRel3 (gUp g) 0 r₁ ∧ 1 ≤ r₁ 1 ∧ 1 ≤ r₁ 2 ∧
        ∀ t : Fin 3, (Pstar t : ℤ) =
          (![β₁ + D.p, D.q, ε₁ + D.s] t : ℤ) - (x : ℤ) * herzogVec3 (gUp g) 0 r₁ t := by
    intro Pstar hPsZ hu_gt
    have hPs_dot : (Pstar 0 * g 1 + Pstar 1 * g 3 + Pstar 2 * g 5 : ℤ) = F - δ := by
      simpa [Z_UP, dot3, gUp] using hPsZ
    have hP2_dot : ((β₁ + D.p) * g 1 + D.q * g 3 + (ε₁ + D.s) * g 5 : ℤ) = F - δ := by
      simpa [Z_UP, dot3, gUp] using hP2
    -- Helper: killing `minMult3 (gUp g) 2 = dK + 1` with `β₁ = 0 ∧ D.s = d₁`
    have hkill_m5 : β₁ = 0 → D.s = d₁ → minMult3 (gUp g) 2 = dK + 1 → False := by
      intro hβ0 hsd1 hm5eq
      obtain ⟨hm5_pos, r5, hr5_2, hr5_rel⟩ := minMult3_spec (gUp g) (gUp_pos hS) 2
      change minMult3 (gUp g) 2 * g 5 = r5 0 * g 1 + r5 1 * g 3 + r5 2 * g 5 at hr5_rel
      simp only [hr5_2, zero_mul, add_zero] at hr5_rel
      rw [hm5eq] at hr5_rel
      have hK1_2 : (cK - 1) * g 4 + (dK + 1) * g 5 = h₁ + K * δ := by
        have e2 : cK * g 4 + dK * g 5 = h₁ + (K - 1) * δ := hrepK_2.2.2
        have hc' : cK * g 4 = (cK - 1) * g 4 + g 4 := by
          have : cK = (cK - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hs2' : g 5 = g 4 + δ := hS.step 2
        linarith only [e2, hc', hs2', hKs]
      by_cases hr5_1 : 1 ≤ r5 1
      · apply hK_no2
        refine ⟨r5 0 * g 1 + (r5 1 - 1) * g 3 + (cK - 1) * g 4,
          by simpa only [zero_mul, add_zero, zero_add] using linComb_mem hS 0 (r5 0) 0 (r5 1 - 1) (cK - 1) 0, ?_⟩
        have hr' : r5 1 * g 3 = (r5 1 - 1) * g 3 + g 3 := by
          have : r5 1 = (r5 1 - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        have hs1n : g 3 = g 2 + δ := hS.step 1; omega
      · have hr5_1z : r5 1 = 0 := by omega
        rw [hr5_1z, zero_mul, add_zero] at hr5_rel
        have hr5_0_ge : bK + 1 ≤ r5 0 := by
          have hr5_0_pos : 1 ≤ r5 0 := by
            have := Nat.mul_pos (show 0 < dK + 1 by omega) (hS.gen_pos 5)
            by_contra hz
            have h0 : r5 0 = 0 := by omega
            rw [h0, zero_mul] at hr5_rel; omega
          have hm1_le : minMult3 (gUp g) 0 ≤ r5 0 := by
            apply minMult3_le (r := ![0, 0, dK + 1]) hr5_0_pos (by simp)
            simpa [dot3, gUp] using hr5_rel.symm
          omega
        exact hnot_Ag1 hβ0 hsd1 (r5 0) hr5_0_ge hr5_rel.symm
    -- Show `Pstar 2 < ε₁ + D.s`
    have hw_lt : Pstar 2 < ε₁ + D.s := by
      by_contra hge
      by_cases hv_lt : Pstar 1 < D.q
      · have hmem : ![Pstar 0 - β₁, Pstar 1, Pstar 2 - ε₁] ∈ Z_UP g ((h₁ : ℤ) - δ - g 3) := by
          change (dot3 _ (gUp g) : ℤ) = (h₁ : ℤ) - δ - g 3
          simp only [dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]
          have _c0 : ((Pstar 0 - β₁ : ℕ) : ℤ) = (Pstar 0 : ℤ) - β₁ := by omega
          have _c2 : ((Pstar 2 - ε₁ : ℕ) : ℤ) = (Pstar 2 : ℤ) - ε₁ := by omega
          push_cast at hW1 ⊢; rw [_c0, _c2]; linarith only [hPs_dot, hW1]
        have := D.hq_min _ hmem; simp at this; omega
      · -- `Pstar 0 > u₂, Pstar 1 ≥ q, Pstar 2 ≥ w₂` contradicts `hPs_dot = hP2_dot`!
        have h1 : (β₁ + D.p + 1) * g 1 ≤ Pstar 0 * g 1 := Nat.mul_le_mul_right _ (by omega)
        have h2 : D.q * g 3 ≤ Pstar 1 * g 3 := Nat.mul_le_mul_right _ (by omega)
        have h3 : (ε₁ + D.s) * g 5 ≤ Pstar 2 * g 5 := Nat.mul_le_mul_right _ (by omega)
        have h1z : (((β₁ + D.p : ℕ) : ℤ) + 1) * g 1 ≤ Pstar 0 * g 1 := by exact_mod_cast h1
        have h2z : (D.q : ℤ) * g 3 ≤ Pstar 1 * g 3 := by exact_mod_cast h2
        have h3z : ((ε₁ + D.s : ℕ) : ℤ) * g 5 ≤ Pstar 2 * g 5 := by exact_mod_cast h3
        have hg1p : (0 : ℤ) < g 1 := by exact_mod_cast hS.gen_pos 1
        push_cast at hPs_dot hP2_dot h1z h3z; linarith only [hPs_dot, hP2_dot, h1z, h2z, h3z, hg1p]
    -- Show `Pstar 1 < D.q`
    have hv_lt : Pstar 1 < D.q := by
      by_contra hge
      have hm5_le : minMult3 (gUp g) 2 ≤ ε₁ + D.s - Pstar 2 := by
        apply minMult3_le (r := ![Pstar 0 - (β₁ + D.p), Pstar 1 - D.q, 0]) (by omega) (by simp)
        simp only [dot3, gUp, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
        have hZ : (((ε₁ + D.s - Pstar 2) * g 5 : ℕ) : ℤ) =
            (((Pstar 0 - (β₁ + D.p)) * g 1 + (Pstar 1 - D.q) * g 3 : ℕ) : ℤ) := by
          have _c0 : ((ε₁ + D.s - Pstar 2 : ℕ) : ℤ) = (ε₁ : ℤ) + D.s - Pstar 2 := by omega
          have _c1 : ((Pstar 0 - (β₁ + D.p) : ℕ) : ℤ) = (Pstar 0 : ℤ) - (β₁ + D.p) := by omega
          have _c2 : ((Pstar 1 - D.q : ℕ) : ℤ) = (Pstar 1 : ℤ) - D.q := by omega
          push_cast at hPs_dot hP2_dot ⊢; rw [_c0, _c1, _c2]; linarith only [hPs_dot, hP2_dot]
        exact_mod_cast hZ
      have hβ0 : β₁ = 0 := by omega
      have hsd1 : D.s = d₁ := by omega
      have hm5eq : minMult3 (gUp g) 2 = dK + 1 := by omega
      exact hkill_m5 hβ0 hsd1 hm5eq
    refine ⟨hv_lt, hw_lt, ?_⟩
    -- Apply `herzog_three_gen_proved` to `w := Pstar - P₂`!
    let w : Fin 3 → ℤ := fun t => (Pstar t : ℤ) - (![β₁ + D.p, D.q, ε₁ + D.s] t : ℤ)
    have hw_sum : (∑ t : Fin 3, w t * (gUp g t : ℤ)) = 0 := by
      rw [Fin.sum_univ_three]
      simp only [w, gUp, Matrix.cons_val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      push_cast at hPs_dot hP2_dot ⊢; linarith only [hPs_dot, hP2_dot]
    rcases herzog_three_gen_proved (gUp g) (gUp_pos hS) (gUp_min hS) with
      ⟨_, i, j, k, rk, hij, hik, hjk, hci_eq, hrk, hgen⟩ |
      ⟨_, r, hr_spec, hr_pos, _, hv_sum, hgen⟩
    · -- CI case: dispatch by `k : Fin 3`!
      obtain ⟨a, b, hw_eq⟩ := hgen w hw_sum
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · -- `k = 0`: `{i, j} = {1, 2}`, `m₃ g 3 = m₅ g 5`!
        have hw0 := hw_eq 0
        have hw1 := hw_eq 1
        have hw2 := hw_eq 2
        have h0ne_i : (0 : Fin 3) ≠ i := hik.symm
        have h0ne_j : (0 : Fin 3) ≠ j := hjk.symm
        simp only [w, herzogVec3, ↓reduceIte, h0ne_i, h0ne_j, mul_zero, zero_add,
          Matrix.cons_val_zero] at hw0
        have hm1_pos : (0 : ℤ) < minMult3 (gUp g) 0 := by
          have := (minMult3_spec (gUp g) (gUp_pos hS) 0).1; omega
        have hb_neg : b ≤ -1 := by
          by_contra hge; have : b * -(minMult3 (gUp g) 0 : ℤ) ≤ 0 := by nlinarith only [hge, hm1_pos]
          have : (0 : ℤ) < (Pstar 0 : ℤ) - ((β₁ + D.p : ℕ) : ℤ) := by omega
          linarith only [hw0, this, ‹b * -(minMult3 (gUp g) 0 : ℤ) ≤ 0›]
        set x := (-b).toNat
        have hx_eq : (x : ℤ) = -b := Int.toNat_of_nonneg (by omega)
        -- Determine `(i, j) = (1, 2)` or `(2, 1)` -> normalize sign of `a` to `a'` with `w 1 = -a' m₃ - x r₁ 1`, `w 2 = a' m₅ - x r₁ 2`
        have hij_cases : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
          fin_cases i <;> fin_cases j <;> simp at hij hik hjk ⊢
        have ha'_ex : ∃ a' : ℤ,
            (D.q : ℤ) - Pstar 1 = (x : ℤ) * rk 1 + a' * minMult3 (gUp g) 1 ∧
            ((ε₁ + D.s : ℕ) : ℤ) - Pstar 2 = (x : ℤ) * rk 2 - a' * minMult3 (gUp g) 2 ∧
            minMult3 (gUp g) 1 * g 3 = minMult3 (gUp g) 2 * g 5 := by
          rcases hij_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨a, ?_, ?_, by simpa [gUp] using hci_eq⟩
            · simp only [w, herzogVec3, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
                show (1 : Fin 3) ≠ 0 by decide] at hw1
              have hb : b = -(x : ℤ) := by omega
              rw [hb] at hw1; linarith only [hw1]
            · simp only [w, herzogVec3, ↓reduceIte, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
                show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] at hw2
              have hb : b = -(x : ℤ) := by omega
              rw [hb] at hw2; linarith only [hw2]
          · refine ⟨-a, ?_, ?_, by simpa [gUp] using hci_eq.symm⟩
            · simp only [w, herzogVec3, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
                show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide] at hw1
              have hb : b = -(x : ℤ) := by omega
              rw [hb] at hw1; linarith only [hw1]
            · simp only [w, herzogVec3, ↓reduceIte, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
                show (2 : Fin 3) ≠ 0 by decide] at hw2
              have hb : b = -(x : ℤ) := by omega
              rw [hb] at hw2; linarith only [hw2]
        obtain ⟨a', ha1_eq, ha2_eq, hm35_eq⟩ := ha'_ex
        have ha'_zero : a' = 0 := by
          by_contra hne
          rcases (show 1 ≤ a' ∨ a' ≤ -1 by omega) with hpos | hneg
          · have : (0 : ℤ) ≤ (x : ℤ) * rk 1 := by positivity
            have : (minMult3 (gUp g) 1 : ℤ) ≤ a' * minMult3 (gUp g) 1 := by
              have hm3p : (0 : ℤ) < minMult3 (gUp g) 1 := by
                have := (minMult3_spec (gUp g) (gUp_pos hS) 1).1; omega
              nlinarith only [hpos, hm3p]
            have : (D.q : ℤ) < minMult3 (gUp g) 1 := by exact_mod_cast hq_lt
            linarith only [ha1_eq, ‹(0 : ℤ) ≤ _›, ‹(minMult3 (gUp g) 1 : ℤ) ≤ _›, ‹(D.q : ℤ) < _›]
          · have : (0 : ℤ) ≤ (x : ℤ) * rk 2 := by positivity
            have hm5p : (0 : ℤ) < minMult3 (gUp g) 2 := by
              have := (minMult3_spec (gUp g) (gUp_pos hS) 2).1; omega
            have hle_m5 : (minMult3 (gUp g) 2 : ℤ) ≤ ((ε₁ + D.s : ℕ) : ℤ) - Pstar 2 := by
              nlinarith only [ha2_eq, hneg, hm5p, ‹(0 : ℤ) ≤ _›]
            have hβ0 : β₁ = 0 := by omega
            have hsd1 : D.s = d₁ := by omega
            have hm5eq : minMult3 (gUp g) 2 = dK + 1 := by omega
            exact hkill_m5 hβ0 hsd1 hm5eq
        rw [ha'_zero, zero_mul, add_zero] at ha1_eq
        rw [ha'_zero, zero_mul, sub_zero] at ha2_eq
        have hrk1_pos : 1 ≤ rk 1 := by
          by_contra hz
          have h0 : rk 1 = 0 := by omega
          rw [h0, Nat.cast_zero, mul_zero] at ha1_eq; omega
        have hrk2_pos : 1 ≤ rk 2 := by
          by_contra hz
          have h0 : rk 2 = 0 := by omega
          rw [h0, Nat.cast_zero, mul_zero] at ha2_eq; omega
        refine ⟨x, rk, by omega, hrk, hrk1_pos, hrk2_pos, fun t => ?_⟩
        have hwt := hw_eq t
        rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
        · simp only [w, herzogVec3, ↓reduceIte, Matrix.cons_val_zero] at hw0 ⊢
          have hb : b = -(x : ℤ) := by omega
          rw [hb] at hw0; linarith only [hw0]
        · simp only [herzogVec3, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]
          linarith only [ha1_eq]
        · simp only [herzogVec3, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          linarith only [ha2_eq]
      · -- `k = 1`: `{i, j} = {0, 2}`, `m₁ g 1 = m₅ g 5` -> `w 1 = b * (-m₃)` contradicts `q < m₃`!
        exfalso
        have hw1 := hw_eq 1
        have h1ne_i : (1 : Fin 3) ≠ i := hik.symm
        have h1ne_j : (1 : Fin 3) ≠ j := hjk.symm
        simp only [w, herzogVec3, ↓reduceIte, h1ne_i, h1ne_j, mul_zero, zero_add,
          Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] at hw1
        have hm3p : (0 : ℤ) < minMult3 (gUp g) 1 := by
          have := (minMult3_spec (gUp g) (gUp_pos hS) 1).1; omega
        have hb_pos : 1 ≤ b := by
          by_contra hle; have : 0 ≤ b * -(minMult3 (gUp g) 1 : ℤ) := by nlinarith only [hle, hm3p]
          linarith only [hw1, this, hv_lt]
        have hq_ltz : (D.q : ℤ) < minMult3 (gUp g) 1 := by exact_mod_cast hq_lt
        nlinarith only [hw1, hb_pos, hq_ltz, hm3p]
      · -- `k = 2`: `{i, j} = {0, 1}`, `m₁ g 1 = m₃ g 3` -> `w 2 = b * (-m₅)` kills `m₅ = dK + 1`!
        exfalso
        have hw2 := hw_eq 2
        have h2ne_i : (2 : Fin 3) ≠ i := hik.symm
        have h2ne_j : (2 : Fin 3) ≠ j := hjk.symm
        simp only [w, herzogVec3, ↓reduceIte, h2ne_i, h2ne_j, mul_zero, zero_add,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hw2
        have hm5p : (0 : ℤ) < minMult3 (gUp g) 2 := by
          have := (minMult3_spec (gUp g) (gUp_pos hS) 2).1; omega
        have hb_pos : 1 ≤ b := by
          by_contra hle; have : 0 ≤ b * -(minMult3 (gUp g) 2 : ℤ) := by nlinarith only [hle, hm5p]
          have : (Pstar 2 : ℤ) < ((ε₁ + D.s : ℕ) : ℤ) := by exact_mod_cast hw_lt
          linarith only [hw2, this, ‹0 ≤ b * -(minMult3 (gUp g) 2 : ℤ)›]
        have hle_m5 : (minMult3 (gUp g) 2 : ℤ) ≤ ((ε₁ + D.s : ℕ) : ℤ) - Pstar 2 := by
          nlinarith only [hw2, hb_pos, hm5p]
        have hβ0 : β₁ = 0 := by omega
        have hsd1 : D.s = d₁ := by omega
        have hm5eq : minMult3 (gUp g) 2 = dK + 1 := by omega
        exact hkill_m5 hβ0 hsd1 hm5eq
    · -- Non-CI case: `w = a * v₀ + b * v₁`, i.e., `Pstar - P₂ = x (-v₀) + y v₁` with `x = -a ≥ 1`, `y = b ≤ 0`!
      obtain ⟨a, b, hw_eq⟩ := hgen w hw_sum
      have hw0 := hw_eq 0; have hw1 := hw_eq 1; have hw2 := hw_eq 2
      simp only [w, herzogVec3, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, Matrix.cons_val_zero] at hw0
      simp only [w, herzogVec3, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] at hw1
      simp only [w, herzogVec3, ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hw2
      -- From `v₀ + v₁ + v₂ = 0`: `r 0 1 < m₃`, `r 0 2 + r 1 2 = m₅`, `r 1 0 < m₁`
      have hsum0 := hv_sum 0; have hsum1 := hv_sum 1; have hsum2 := hv_sum 2
      simp only [herzogVec3, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] at hsum0 hsum1 hsum2
      have hr01_pos : 1 ≤ r 0 1 := hr_pos 0 1 (by decide)
      have hr02_pos : 1 ≤ r 0 2 := hr_pos 0 2 (by decide)
      have hr10_pos : 1 ≤ r 1 0 := hr_pos 1 0 (by decide)
      have hr12_pos : 1 ≤ r 1 2 := hr_pos 1 2 (by decide)
      have hr21_pos : 1 ≤ r 2 1 := hr_pos 2 1 (by decide)
      -- First prove `a ≤ -1` (since `w 0 > 0` and `w 2 < 0` with `r 0 2, r 1 2 ≥ 1`)
      have ha_neg : a ≤ -1 := by
        by_contra hge
        have ha0 : 0 ≤ a := by omega
        have hb_pos : 1 ≤ b := by
          have : (0 : ℤ) < (Pstar 0 : ℤ) - ((β₁ + D.p : ℕ) : ℤ) := by omega
          by_contra hle; have : a * -(minMult3 (gUp g) 0 : ℤ) ≤ 0 := by nlinarith only [ha0]
          have : b * (r 1 0 : ℤ) ≤ 0 := by nlinarith only [hle, hr10_pos]
          linarith only [hw0, ‹(0 : ℤ) < _›, ‹a * _ ≤ 0›, ‹b * _ ≤ 0›]
        have : (0 : ℤ) ≤ a * (r 0 2 : ℤ) := by positivity
        have : (0 : ℤ) < b * (r 1 2 : ℤ) := by nlinarith only [hb_pos, hr12_pos]
        have : (Pstar 2 : ℤ) < ((ε₁ + D.s : ℕ) : ℤ) := by exact_mod_cast hw_lt
        linarith only [hw2, ‹(0 : ℤ) ≤ _›, ‹(0 : ℤ) < _›, ‹(Pstar 2 : ℤ) < _›]
      set x := (-a).toNat
      have hx_eq : (x : ℤ) = -a := Int.toNat_of_nonneg (by omega)
      -- Show `b ≤ 0` (if `b ≥ 1`, then `w 1 = -x r 0 1 - b m₃` gives `q - v* ≥ m₃ > q`!)
      have hb_le0 : b ≤ 0 := by
        by_contra hgt
        have : (0 : ℤ) ≤ (x : ℤ) * r 0 1 := by positivity
        have hm3p : (0 : ℤ) < minMult3 (gUp g) 1 := by
          have := (minMult3_spec (gUp g) (gUp_pos hS) 1).1; omega
        have hq_ltz : (D.q : ℤ) < minMult3 (gUp g) 1 := by exact_mod_cast hq_lt
        have ha : a = -(x : ℤ) := by omega
        rw [ha] at hw1
        nlinarith only [hw1, hgt, hm3p, hq_ltz, ‹(0 : ℤ) ≤ _›]
      -- Show `b = 0` (if `b ≤ -1`, then `y := -b ≥ 1` forces `y ≤ x - 1` from `q - v* ≥ 1`, hence `w₂ - w* ≥ 1 + m₅ > w₂`!)
      have hb_zero : b = 0 := by
        by_contra hne
        set y := (-b).toNat
        have hy_eq : (y : ℤ) = -b := Int.toNat_of_nonneg (by omega)
        have hy1 : 1 ≤ y := by omega
        have hy_lt_x : y < x := by
          -- `q - v* = x * r 0 1 - y * m₃ ≥ 1` and `r 0 1 < m₃` (since `r 0 1 + r 2 1 = m₃` and `r 2 1 ≥ 1`)!
          have hr01_lt : (r 0 1 : ℤ) < minMult3 (gUp g) 1 := by linarith only [hsum1, hr21_pos]
          by_contra hge
          have h1 : (x : ℤ) * r 0 1 < (x : ℤ) * minMult3 (gUp g) 1 := by nlinarith only [hr01_lt, hx_eq, ha_neg]
          have h2 : (x : ℤ) * minMult3 (gUp g) 1 ≤ (y : ℤ) * minMult3 (gUp g) 1 := by nlinarith only [hge]
          have ha : a = -(x : ℤ) := by omega
          have hb : b = -(y : ℤ) := by omega
          rw [ha, hb] at hw1; linarith only [hw1, h1, h2, hv_lt]
        -- Then `w₂ - w* = x r 0 2 + y r 1 2 = (x - 1) r 0 2 + (y - 1) r 1 2 + m₅ ≥ 1 + (dK + 1) > ε₁ + d₁ ≥ w₂`!
        have hm5_eq_sum : (minMult3 (gUp g) 2 : ℤ) = (r 0 2 : ℤ) + r 1 2 := by linarith only [hsum2]
        have h1 : (1 : ℤ) ≤ ((x - 1 : ℕ) : ℤ) * r 0 2 := by
          have : 1 ≤ x - 1 := by omega
          nlinarith only [this, hr02_pos]
        have h2 : (0 : ℤ) ≤ ((y - 1 : ℕ) : ℤ) * r 1 2 := by positivity
        have hsplit : (x : ℤ) * r 0 2 + (y : ℤ) * r 1 2 =
            ((x - 1 : ℕ) : ℤ) * r 0 2 + ((y - 1 : ℕ) : ℤ) * r 1 2 + minMult3 (gUp g) 2 := by
          have _cx : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
          have _cy : ((y - 1 : ℕ) : ℤ) = (y : ℤ) - 1 := by omega
          rw [_cx, _cy, hm5_eq_sum]; ring
        have : ((ε₁ + D.s : ℕ) : ℤ) - Pstar 2 ≥ 1 + minMult3 (gUp g) 2 := by
          have ha : a = -(x : ℤ) := by omega
          have hb : b = -(y : ℤ) := by omega
          rw [ha, hb] at hw2; linarith only [hw2, hsplit, h1, h2]
        omega
      refine ⟨x, r 0, by omega, hr_spec 0, hr01_pos, hr02_pos, fun t => ?_⟩
      have hwt := hw_eq t
      rw [hb_zero, zero_mul, add_zero] at hwt
      dsimp only [w] at hwt
      have ha : a = -(x : ℤ) := by omega
      rw [ha] at hwt; linarith only [hwt]
  exact hexceed

/-- Complete Lemma 7.1 (`lem:aa_setup`): weight rigidity, boundary exclusion, Herzog pinning,
and exceeding-corner geometry. -/
theorem lemma_7_1_aa_setup_proved {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K)
    {a₁ b₁ c₁ d₁ aK bK cK dK : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁)
    (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK) :
    ∃ β₁ ε₁ : ℕ,
      β₁ + ε₁ = K ∧
      ((β₁ * g 1 + ε₁ * g 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ) ∧
      ((β₁ * g 0 + ε₁ * g 4 : ℕ) : ℤ) = F - ((h₁ + (K - 1) * δ : ℕ) : ℤ) + (g 2 : ℤ) ∧
      (∀ x : Fin 6 → ℕ, (weightedDegree g x : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ) →
        x 0 = 0 ∧ x 1 = β₁ ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = ε₁) ∧
      (∀ x : Fin 6 → ℕ, (weightedDegree g x : ℤ) = F - ((h₁ + (K - 1) * δ : ℕ) : ℤ) + (g 2 : ℤ) →
        x 0 = β₁ ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = ε₁ ∧ x 5 = 0) ∧
      ![β₁ + D.p, D.q, ε₁ + D.s] ∈ Z_UP g (F - δ) ∧
      ![β₁ + D.p', D.q', ε₁ + D.s'] ∈ Z_DN g (F + δ) ∧
      ![D.p, D.q + 1, 0] ∈ I_UP H g δ ∧
      ![0, D.q + 1, D.s] ∈ I_UP H g δ ∧
      ¬ IntMem H ((D.q * g 3 : ℕ) - (g 1 : ℤ)) ∧
      ¬ IntMem H ((D.q * g 3 : ℕ) - (g 5 : ℤ)) ∧
      ¬ IntMem H ((D.q' * g 2 : ℕ) - (g 0 : ℤ)) ∧
      ¬ IntMem H ((D.q' * g 2 : ℕ) - (g 4 : ℤ)) ∧
      ((D.p = 0 ∨ D.s = 0) → ∀ P ∈ Z_UP g (F - δ), P 1 ≤ D.q) ∧
      ((D.p' = 0 ∨ D.s' = 0) → ∀ Q ∈ Z_DN g (F + δ), Q 1 ≤ D.q') ∧
      ¬ (cK = 1 ∧ β₁ = 0 ∧ D.s = d₁) ∧
      (β₁ = 0 → D.s = d₁ → ∀ A : ℕ, bK + 1 ≤ A → A * g 1 ≠ (dK + 1) * g 5) ∧
      (1 ≤ D.p → 1 ≤ D.s →
        ∃ κ : ℕ, 1 ≤ κ ∧
          ![D.p - 1, D.q + κ, D.s - 1] ∈ Z_UP g (F - δ) ∧
          (β₁ + 1) * g 1 + (ε₁ + 1) * g 5 = κ * g 3) ∧
      (1 ≤ D.p → 1 ≤ D.s → 1 ≤ D.p' → 1 ≤ D.s' →
        Nat.gcd (β₁ + 1) (ε₁ + 1) = 1 ∧
        minMult3 (gUp g) 1 = K + 2 ∧
        IsHerzogRel3 (gUp g) 1 ![β₁ + 1, 0, ε₁ + 1] ∧
        minMult3 (gDn g) 1 = K + 2 ∧
        IsHerzogRel3 (gDn g) 1 ![β₁ + 1, 0, ε₁ + 1]) ∧
      (∀ Pstar ∈ Z_UP g (F - δ), β₁ + D.p < Pstar 0 →
        Pstar 1 < D.q ∧ Pstar 2 < ε₁ + D.s ∧
        ∃ (x : ℕ) (r₁ : Fin 3 → ℕ),
          1 ≤ x ∧ IsHerzogRel3 (gUp g) 0 r₁ ∧ 1 ≤ r₁ 1 ∧ 1 ≤ r₁ 2 ∧
          ∀ t : Fin 3, (Pstar t : ℤ) =
            (![β₁ + D.p, D.q, ε₁ + D.s] t : ℤ) - (x : ℤ) * herzogVec3 (gUp g) 0 r₁ t) := by
  obtain ⟨β₁, ε₁, hsum, hW1, hWK, huniq1, huniqK, hP2, hP2', hVA, hVB, hVA', hVB',
    hq_no1, hq_no5, hq'_no0, hq'_no4, hcap_up, hcap_dn, hnot_bd, hnot_Ag1⟩ :=
    aa_setup_part1 hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2
  obtain ⟨hpin_up, hpin_int⟩ :=
    aa_setup_part2 hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2 hsum hW1 hWK hP2 hP2' hVA hVB hVA' hVB'
  have hexceed :=
    aa_setup_part3 hS D hrep1_0 hrep1_2 hrepK_0 hrepK_2 hsum hW1 hP2 hVA hnot_Ag1
  exact ⟨β₁, ε₁, hsum, hW1, hWK, huniq1, huniqK, hP2, hP2', hVA, hVB,
    hq_no1, hq_no5, hq'_no0, hq'_no4, hcap_up, hcap_dn, hnot_bd, hnot_Ag1, hpin_up, hpin_int, hexceed⟩


end BresinskyB.Proofs.Sec7
