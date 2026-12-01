/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import BresinskyB.Defs.Walks

@[expose] public section

namespace BresinskyB.Paper

open Bresinsky BresinskyB

theorem rosales_presentation_formula {e : ℕ} {g : Fin e → ℕ}
    (hg : ∀ i, 0 < g i)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    presentationNumber g = ∑ h ∈ bettiFinset g hc, (compCount g h - 1) := by
  sorry

theorem bettiFinset_iff_isBetti_and_finite {e : ℕ} {g : Fin e → ℕ}
    (hg : ∀ i, 0 < g i)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    (∀ h : ℕ, h ∈ bettiFinset g hc ↔ IsBetti g h) ∧ {h : ℕ | IsBetti g h}.Finite := by
  sorry

theorem herzog_three_gen (v : Fin 3 → ℕ)
    (hv_pos : ∀ i, 0 < v i)
    (hv_min : ∀ i, v i ∉ AddSubmonoid.closure (v '' {j : Fin 3 | j ≠ i})) :
    (IsCI3 v ∧
      ∃ (i j k : Fin 3) (rk : Fin 3 → ℕ),
        i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        minMult3 v i * v i = minMult3 v j * v j ∧
        IsHerzogRel3 v k rk ∧
        ∀ w : Fin 3 → ℤ, (∑ t : Fin 3, w t * (v t : ℤ)) = 0 →
          ∃! p : ℤ × ℤ,
            ∀ t : Fin 3, w t =
              p.1 * (if t = i then -(minMult3 v i : ℤ)
                     else if t = j then (minMult3 v j : ℤ) else 0) +
              p.2 * herzogVec3 v k rk t) ∨
    (¬ IsCI3 v ∧
      ∃ r : Fin 3 → Fin 3 → ℕ,
        (∀ i, IsHerzogRel3 v i (r i)) ∧
        (∀ i j, i ≠ j → 1 ≤ r i j) ∧
        (∀ i r', IsHerzogRel3 v i r' → r' = r i) ∧
        (∀ t : Fin 3, herzogVec3 v 0 (r 0) t + herzogVec3 v 1 (r 1) t +
          herzogVec3 v 2 (r 2) t = 0) ∧
        (∀ i j : Fin 3, i ≠ j →
          ∀ w : Fin 3 → ℤ, (∑ t : Fin 3, w t * (v t : ℤ)) = 0 →
            ∃! p : ℤ × ℤ,
              ∀ t : Fin 3, w t =
                p.1 * herzogVec3 v i (r i) t + p.2 * herzogVec3 v j (r j) t)) := by
  sorry

theorem delta_not_mem_and_foursums {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
    δ ∉ H ∧
    g 0 + g 3 = g 1 + g 2 ∧
    g 0 + g 5 = g 1 + g 4 ∧
    g 2 + g 5 = g 3 + g 4 := by
  sorry

theorem special_foursums_budget {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    rhoContrib g hc (fun h => IsSingletonFree g h ∧ IsSpecialFourSum g h) ≤ 6 := by
  sorry

theorem pair_quad_boundary_le_six {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
    (∀ i : Fin 3,
      {h : ℕ | h ∈ pairQuadSlot g i ∧ ¬ IsSpecialFourSum g h ∧
        ∃ a b : ℕ, IsUnwrappedRep6 g i h a b ∧ (a = 1 ∨ b = 1)}.ncard ≤ 2) ∧
    {h : ℕ | ∃ i : Fin 3, h ∈ pairQuadSlot g i ∧ ¬ IsSpecialFourSum g h ∧
      ∃ a b : ℕ, IsUnwrappedRep6 g i h a b ∧ (a = 1 ∨ b = 1)}.ncard ≤ 6 := by
  sorry

theorem pair_quad_sig_forbidden {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hh : h ∈ pairQuadSlot g 0) :
    pqSig01 H g h ≠ (false, false, false) ∧
    (pqSig01 H g h = (false, true, false) → h = g 2 + g 5) := by
  sorry

set_option backward.proofsInPublic true in
theorem sec2_pair_unwrapped_unique_and_sylvester {k : ℕ} {H : AddSubmonoid ℕ}
    {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) (i : Fin k) :
    (∀ x a₁ b₁ a₂ b₂ : ℕ,
      IsUnwrappedRep g i x a₁ b₁ →
      a₂ * g ⟨2 * i.val, by omega⟩ + b₂ * g ⟨2 * i.val + 1, by omega⟩ = x →
      a₁ = a₂ ∧ b₁ = b₂) ∧
    (∀ y : ℤ, (pairGcd g i : ℤ) ∣ y →
      (¬ IntMem (pairSubmonoid g i) y ↔
       IntMem (pairSubmonoid g i)
         ((cLo g i * g ⟨2 * i.val, by omega⟩ : ℕ) - (g ⟨2 * i.val, by omega⟩ : ℤ) -
           (g ⟨2 * i.val + 1, by omega⟩ : ℤ) - y))) ∧
    (¬ IntMem (pairSubmonoid g i)
        ((cLo g i * g ⟨2 * i.val, by omega⟩ : ℕ) - (g ⟨2 * i.val, by omega⟩ : ℤ) -
          (g ⟨2 * i.val + 1, by omega⟩ : ℤ)) ∧
     ∀ y : ℤ, (pairGcd g i : ℤ) ∣ y →
       ((cLo g i * g ⟨2 * i.val, by omega⟩ : ℕ) - (g ⟨2 * i.val, by omega⟩ : ℤ) -
         (g ⟨2 * i.val + 1, by omega⟩ : ℤ) < y) →
       IntMem (pairSubmonoid g i) y) := by
  sorry

set_option backward.proofsInPublic true in
theorem lemma_2_1_edge_collapse {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hh : h ∈ H)
    (hnot : ¬ IsSpecialFourSum g h) {i j : Fin 3} (hij : i ≠ j)
    (hedge : hasRosalesEdge g h ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩) :
    ∃ C ∈ compPartition g h,
      ⟨2 * i.val, by omega⟩ ∈ C ∧ ⟨2 * i.val + 1, by omega⟩ ∈ C ∧
      ⟨2 * j.val, by omega⟩ ∈ C ∧ ⟨2 * j.val + 1, by omega⟩ ∈ C := by
  sorry

set_option backward.proofsInPublic true in
theorem theorem_2_2_nowrap {k : ℕ} {H : AddSubmonoid ℕ}
    {g : Fin (2 * k) → ℕ} {F : ℤ} {δ : ℕ}
    (hS : ConstantStepSystem k H g F δ) {h : ℕ} (hh : h ∈ H)
    (hno_cross : ∀ u : Fin (2 * k), u.val < 2 → ∀ v : Fin (2 * k), 2 ≤ v.val →
      ¬ hasRosalesEdge g h u v)
    (hout : ∃ v : Fin (2 * k), 2 ≤ v.val ∧ IntMem H ((h : ℤ) - (g v : ℤ))) :
    (∀ a b : ℕ, a * g ⟨0, by have := hS.hk; omega⟩ + b * g ⟨1, by have := hS.hk; omega⟩ = h →
      a < cLo g ⟨0, by have := hS.hk; omega⟩ ∧ b < cHi g ⟨0, by have := hS.hk; omega⟩) ∧
    (∀ a₁ b₁ a₂ b₂ : ℕ,
      a₁ * g ⟨0, by have := hS.hk; omega⟩ + b₁ * g ⟨1, by have := hS.hk; omega⟩ = h →
      a₂ * g ⟨0, by have := hS.hk; omega⟩ + b₂ * g ⟨1, by have := hS.hk; omega⟩ = h →
      a₁ = a₂ ∧ b₁ = b₂) := by
  sorry

theorem corollary_2_3_nowrap_x {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
    (∀ X : ℕ, X ∈ pairSubmonoid6 g 1 →
      (∀ j : Fin 6, j ≠ 2 → j ≠ 3 → ¬ IntMem H ((X : ℤ) - (g j : ℤ))) →
      ∀ m ∈ pairSubmonoid6 g 1, m ≠ 0 →
        (X : ℤ) = (cLo6 g 1 * g 2 : ℤ) - (g 2 : ℤ) - (g 3 : ℤ) + (m : ℤ) →
        2 ≤ pairGcd6 g 1 ∧
        (∀ z : ℕ, pairGcd6 g 1 ∣ z → (z ∈ H ↔ z ∈ pairSubmonoid6 g 1)) ∧
        ((pairGcd6 g 1 : ℤ) ∣ F) ∧
        (X : ℤ) = F + (m : ℤ)) ∧
    (∀ h ∈ B0145 g,
      (∃! p : ℕ × ℕ, IsUnwrappedRep6 g 0 h p.1 p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2) ∧
      (∃! q : ℕ × ℕ, IsUnwrappedRep6 g 2 h q.1 q.2 ∧ 1 ≤ q.1 ∧ 1 ≤ q.2) ∧
      (∃ x : ℕ, (x : ℤ) = W05 g F h ∧
        (∃! r : ℕ × ℕ, IsUnwrappedRep6 g 1 x r.1 r.2) ∧
        (∀ γ η : ℕ, IsUnwrappedRep6 g 1 x γ η → γ + 2 ≤ cLo6 g 1 ∧ η + 2 ≤ cHi6 g 1))) ∧
    (∀ h₁ K : ℕ, IsContiguousWalk (B0145 g) δ h₁ K →
      IsJumpFree g F δ h₁ K ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ K →
        ∀ x₁ γ₁ η₁ xr γr ηr : ℕ,
          (x₁ : ℤ) = W05 g F h₁ → IsUnwrappedRep6 g 1 x₁ γ₁ η₁ →
          (xr : ℤ) = W05 g F (h₁ + (r - 1) * δ) → IsUnwrappedRep6 g 1 xr γr ηr →
          γr = γ₁ + (r - 1) ∧ ηr + (r - 1) = η₁) ∧
    (∀ h ∈ B123 g,
      (∃ x : ℕ, (x : ℤ) = W03 g F h ∧ IsUnwrapped6 g 2 x) ∧
      (∃ x : ℕ, (x : ℤ) = W05 g F h ∧ IsUnwrapped6 g 1 x) ∧
      (∃ x : ℕ, (x : ℤ) = W25 g F h ∧ IsUnwrapped6 g 0 x)) := by
  sorry

theorem proposition_2_4_z3dual {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
    ((∀ x : Fin 3 → ℕ, (x ∈ I_UP H g δ ↔ x ∉ D_UP g F δ)) ∧
     (∀ x : Fin 3 → ℕ, (x ∈ I_DN H g δ ↔ x ∉ D_DN g F δ))) ∧
    ((∀ P ∈ Z_UP g (F - δ), P 0 < cHi6 g 0 ∧ P 1 < cHi6 g 1 ∧ P 2 < cHi6 g 2) ∧
     (∀ Q ∈ Z_DN g (F + δ), Q 0 < cLo6 g 0 ∧ Q 1 < cLo6 g 1 ∧ Q 2 < cLo6 g 2)) ∧
    (((Z_UP g (F - δ)).ncard = 1 ↔
        (minMult3 (gUp g) 0 * g 1 + δ ∈ H ∧
         minMult3 (gUp g) 1 * g 3 + δ ∈ H ∧
         minMult3 (gUp g) 2 * g 5 + δ ∈ H)) ∧
     ((Z_DN g (F + δ)).ncard = 1 ↔
        (IntMem H ((minMult3 (gDn g) 0 * g 0 : ℕ) - (δ : ℤ)) ∧
         IntMem H ((minMult3 (gDn g) 1 * g 2 : ℕ) - (δ : ℤ)) ∧
         IntMem H ((minMult3 (gDn g) 2 * g 4 : ℕ) - (δ : ℤ))))) := by
  sorry

theorem lemma_2_5_axis_uncond {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h₁ K : ℕ} (hK : 2 ≤ K)
    (hwalk : IsContiguousWalk (B0145 g) δ h₁ K ∨ IsContiguousWalk (B123 g) δ h₁ K) :
    (∀ a₁ b₁ c₁ d₁ p v s : ℕ,
      IsUnwrappedRep6 g 0 h₁ a₁ b₁ → IsUnwrappedRep6 g 2 h₁ c₁ d₁ →
      ((p * g 1 + v * g 3 + s * g 5 : ℕ) : ℤ) = (h₁ : ℤ) - (δ : ℤ) →
      p ≤ b₁ ∧ s ≤ d₁ ∧
      (IsContiguousWalk (B123 g) δ h₁ K →
        ∀ c'₁ d'₁ : ℕ, IsUnwrappedRep6 g 1 h₁ c'₁ d'₁ → v ≤ d'₁)) ∧
    (∀ aK bK cK dK p' v' s' : ℕ,
      IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK →
      IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK →
      p' * g 0 + v' * g 2 + s' * g 4 = h₁ + K * δ →
      p' ≤ aK ∧ s' ≤ cK ∧
      (IsContiguousWalk (B123 g) δ h₁ K →
        ∀ c'K d'K : ℕ, IsUnwrappedRep6 g 1 (h₁ + (K - 1) * δ) c'K d'K → v' ≤ c'K)) := by
  sorry

theorem lemma_3_1_orbits13 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    rhoContrib g hc (IsSingletonContaining g) ≤ 12 ∧
    all13OrbitReps.length = 13 ∧
    (∀ i j : Fin all13OrbitReps.length, i ≠ j →
      ¬ InOrbit (all13OrbitReps.get i) (all13OrbitReps.get j)) ∧
    (∀ h : ℕ, IsBetti g h → IsSingletonFree g h → ¬ IsSpecialFourSum g h →
      ∃ R ∈ all13OrbitReps, InOrbit R (compPartition g h)) := by
  sorry

theorem proposition_3_2_unified6 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    rhoContrib g hc (fun h => IsSingletonFree g h ∧ ¬ IsSpecialFourSum g h ∧
      InWitnessOrbits g h) ≤ 6 := by
  sorry

theorem proposition_3_3_rem3 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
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
  sorry

theorem proposition_3_4_nonmatched_budget {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    rhoContrib g hc (fun h => ¬ IsPureMatchedBetti g h) ≤ 60 := by
  sorry

theorem maximal_walks_finite {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (i j : Fin 3) (hij : i ≠ j) :
    {p : ℕ × ℕ | IsMaximalWalk (twoPairSlot g i j) δ p.1 p.2}.Finite := by
  sorry

set_option backward.proofsInPublic true in
theorem lemma_4_1_walklock {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {i j : Fin 3} (hij : i ≠ j)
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
    (hno_h'_up : (b = 0 ∨ d = 0) →
      ¬ IntMem H ((h' : ℤ) - g ⟨2 * i.val + 1, by omega⟩ - g ⟨2 * j.val + 1, by omega⟩)) :
    h' = h + (a - a') * δ ∧ a - a' = c - c' := by
  sorry

theorem lemma_4_2_opp3 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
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
  sorry

theorem lemma_4_3_gaplock {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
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
  sorry

theorem lemma_4_4_gaplock_dn {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) (C : Set ℕ) (hC : IsSameOrientChain g δ 0 2 C) :
    {p : ℕ × ℕ | p.1 ∈ C ∧ IsMaximalWalk (B0145 g) δ p.1 p.2 ∧
      IsLowerStopA H g δ p.1 1}.ncard ≤ 2 := by
  sorry

theorem proposition_4_5_twopair_budget {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    (∀ i j : Fin 3, i ≠ j →
      (∀ h ∈ twoPairSlot g i j,
        (∃! p : ℕ × ℕ, IsUnwrappedRep6 g i h p.1 p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2) ∧
        (∃! q : ℕ × ℕ, IsUnwrappedRep6 g j h q.1 q.2 ∧ 1 ≤ q.1 ∧ 1 ≤ q.2)) ∧
      (∃ (m : ℕ) (Cs : Fin m → Set ℕ), m ≤ 3 ∧
        (∀ t, IsSameOrientChain g δ i j (Cs t)) ∧
        (∀ t, ∃ r₀, Cs t ⊆ stepLine δ r₀) ∧
        (∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (Cs t₁) (Cs t₂)) ∧
        (∀ h, h ∈ twoPairSlot g i j ↔ ∃ t, h ∈ Cs t)) ∧
      (∀ C : Set ℕ, IsSameOrientChain g δ i j C →
        {p : ℕ × ℕ | p.1 ∈ C ∧ IsMaximalWalk (twoPairSlot g i j) δ p.1 p.2}.ncard ≤ 3 ∧
        {p : ℕ × ℕ | p.1 ∈ C ∧ IsMaximalWalk (twoPairSlot g i j) δ p.1 p.2 ∧
          IsUpperStopA H g δ p.1 p.2 (absentPair i j)}.ncard ≤ 2 ∧
        {p : ℕ × ℕ | p.1 ∈ C ∧ IsMaximalWalk (twoPairSlot g i j) δ p.1 p.2 ∧
          IsLowerStopA H g δ p.1 (absentPair i j)}.ncard ≤ 2)) ∧
    {h : ℕ | IsTwoPair g h}.ncard ≤ 27 * Kmax g δ ∧
    rhoContrib g hc (IsTwoPair g) ≤ 27 * Kmax g δ := by
  sorry

theorem sec4_pq_dual_identities {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hnb : IsNonBoundaryPQ01 g h) :
    (∃ u4 u5 v2 v3 : ℕ,
      W03 g F h = (u4 * g 4 + u5 * g 5 : ℕ) ∧
      W05 g F h = (v2 * g 2 + v3 * g 3 : ℕ) ∧
      Hstar g F h = ((v2 + 1) * g 2 + v3 * g 3 : ℕ) ∧
      Hstar g F h = ((u4 + 1) * g 4 + u5 * g 5 : ℕ) ∧
      Hsub g F δ h = (v2 * g 2 + (v3 + 1) * g 3 : ℕ) ∧
      Hsub g F δ h = (u4 * g 4 + (u5 + 1) * g 5 : ℕ)) ∧
    (∀ u ∈ matchedPair 1, ∀ v ∈ matchedPair 2,
      ¬ IntMem H (Hstar g F h - g u - g v) ∧ ¬ IntMem H (Hsub g F δ h - g u - g v)) ∧
    (Hstar g F h - g 0 = F - ((h : ℤ) - g 2 - g 5) ∧
     Hstar g F h - g 1 = F - ((h : ℤ) - g 2 - g 4) ∧
     Hsub g F δ h - g 0 = F - ((h : ℤ) - g 3 - g 5) ∧
     Hsub g F δ h - g 1 = F - ((h : ℤ) - g 2 - g 5)) := by
  sorry

theorem proposition_4_6_c6_minmult {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
    {h : ℕ | InSpureAll H g F δ h}.ncard ≤ 6 := by
  sorry

theorem theorem_4_7_c6_sharp {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    (∀ C : Set ℕ, IsSameOrientChain g δ 1 2 C →
      {h : ℕ | InSmain01 H g F δ h ∧
        ∃ y : ℕ, (y : ℤ) = pqDualImg01 H g F δ h ∧ y ∈ C}.ncard ≤ 3 * Kmax g δ + 1) ∧
    {h : ℕ | IsPairQuad g h ∧ ¬ IsSpecialFourSum g h}.ncard ≤ 27 * Kmax g δ + 21 ∧
    rhoContrib g hc (fun h => IsPairQuad g h ∧ ¬ IsSpecialFourSum g h) ≤ 27 * Kmax g δ + 21 := by
  sorry

theorem sec5_b123_unique_reps {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h : ℕ} (hh : h ∈ B123 g) (i : Fin 3) :
    ∃! p : ℕ × ℕ, IsUnwrappedRep6 g i h p.1 p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 := by
  sorry

set_option backward.proofsInPublic true in
theorem lemma_5_1_o12_line {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) :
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
  sorry

theorem theorem_5_2_o12_sharp :
    (∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ},
      SixConstantStep H g F δ →
      M3 g ≤ 3 ∧
      ((B123 g).Nonempty →
        ∃ h₁ K : ℕ, 1 ≤ K ∧ K ≤ 3 ∧ M3 g = K ∧
          B123 g = {h : ℕ | ∃ r < K, h = h₁ + r * δ} ∧
          (Hstar g F h₁ = ((h₁ + (K - 1) * δ : ℕ) : ℤ) ∨
           Hstar g F h₁ = ((h₁ + (K - 1) * δ : ℕ) : ℤ) - (δ : ℤ)))) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ),
      SixConstantStep H g F δ ∧ M3 g = 3) := by
  sorry

theorem table1_three_pair_rho_le_six {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    rhoContrib g hc (fun h => h ∈ B123 g) ≤ 2 * M3 g ∧
    rhoContrib g hc (fun h => h ∈ B123 g) ≤ 6 := by
  sorry

theorem witness_5_2_m3_eq_0 :
    SixConstantStep (AddSubmonoid.closure (Set.range gWitnessM3Zero)) gWitnessM3Zero 13 1 ∧
    B123 gWitnessM3Zero = ∅ ∧
    M3 gWitnessM3Zero = 0 := by
  sorry

theorem witness_5_2_m3_eq_3 :
    SixConstantStep (AddSubmonoid.closure (Set.range gWitnessM3)) gWitnessM3 881 31 ∧
    B123 gWitnessM3 = ({591, 622, 653} : Set ℕ) ∧
    M3 gWitnessM3 = 3 := by
  sorry

theorem sec6_walk_shift_and_endpoints {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h₁ K : ℕ}
    (hwalk : IsContiguousWalk (B0145 g) δ h₁ K)
    {a₁ b₁ c₁ d₁ aK bK cK dK : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK) :
    (∀ r < K, ∀ ar br cr dr : ℕ,
      IsUnwrappedRep6 g 0 (h₁ + r * δ) ar br → IsUnwrappedRep6 g 2 (h₁ + r * δ) cr dr →
      ar = aK + (K - 1 - r) ∧ br = b₁ + r ∧ cr = cK + (K - 1 - r) ∧ dr = d₁ + r) ∧
    (K ≤ a₁ ∧ K ≤ bK ∧ K ≤ c₁ ∧ K ≤ dK) ∧
    (¬ IntMem H ((h₁ : ℤ) - δ - g 2) ∧
     ¬ IntMem H ((h₁ : ℤ) - δ - g 0 - g 5) ∧
     ¬ IntMem H ((h₁ : ℤ) - δ - g 1 - g 4)) ∧
    (¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 3) ∧
     ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 0 - g 5) ∧
     ¬ IntMem H (((h₁ + K * δ : ℕ) : ℤ) - g 1 - g 4)) := by
  sorry

theorem sec6_type_b_forces_boundary {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (hwalk : IsMaximalWalk (B0145 g) δ h₁ K)
    {a₁ b₁ c₁ d₁ aK bK cK dK : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK) :
    (lowerStopType H g δ h₁ 0 2 = StopType.B → b₁ = 1 ∨ d₁ = 1) ∧
    (upperStopType H g δ h₁ K 0 2 = StopType.B → aK = 1 ∨ cK = 1) := by
  sorry

theorem lemma_6_1_6axis {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h₁ K : ℕ} (hK : 2 ≤ K)
    (hwalk : IsContiguousWalk (B0145 g) δ h₁ K)
    {a₁ b₁ c₁ d₁ aK bK cK dK x₁ γ₁ η₁ xK γK ηK : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁)
    (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK)
    (hx1 : (x₁ : ℤ) = W05 g F h₁) (hrepX1 : IsUnwrappedRep6 g 1 x₁ γ₁ η₁)
    (hxK : (xK : ℤ) = W05 g F (h₁ + (K - 1) * δ)) (hrepXK : IsUnwrappedRep6 g 1 xK γK ηK) :
    (K + 1 ≤ cHi6 g 0 ∧ K + 1 ≤ cHi6 g 1 ∧ K + 1 ≤ cHi6 g 2) ∧
    (bK + 1 ≤ minMult3 (gUp g) 0 ∧ dK + 1 ≤ minMult3 (gUp g) 2 ∧
     a₁ + 1 ≤ minMult3 (gDn g) 0 ∧ c₁ + 1 ≤ minMult3 (gDn g) 2 ∧
     η₁ + 1 ≤ minMult3 (gUp g) 1 ∧
     (∀ r : Fin 3 → ℕ, IsHerzogRel3 (gUp g) 1 r →
       η₁ + min γ₁ (r 0 + r 2) + 1 ≤ minMult3 (gUp g) 1) ∧
     (1 ≤ γ₁ → η₁ + 2 ≤ minMult3 (gUp g) 1) ∧
     (2 ≤ γ₁ → η₁ + 3 ≤ minMult3 (gUp g) 1) ∧
     (∀ r' : Fin 3 → ℕ, IsHerzogRel3 (gDn g) 1 r' →
       γK + min ηK (r' 0 + r' 2) + 1 ≤ minMult3 (gDn g) 1)) ∧
    (![bK - 1, 0, 0] ∈ D_UP g F δ ∧ ![0, η₁ - 1, 0] ∈ D_UP g F δ ∧ ![0, 0, dK - 1] ∈ D_UP g F δ ∧
     ![a₁ - 1, 0, 0] ∈ D_DN g F δ ∧ ![0, γK - 1, 0] ∈ D_DN g F δ ∧ ![0, 0, c₁ - 1] ∈ D_DN g F δ) ∧
    (∀ r : ℕ, r < K →
      ∀ cr dr xr γr ηr A B C : ℕ,
        IsUnwrappedRep6 g 2 (h₁ + r * δ) cr dr →
        (xr : ℤ) = W05 g F (h₁ + r * δ) → IsUnwrappedRep6 g 1 xr γr ηr →
        1 ≤ A → A * g 1 = B * g 3 + C * g 5 →
        ¬ (B ≤ ηr ∧ C ≤ dr) ∧ ¬ (B = ηr + 1 ∧ C + 1 ≤ dr ∧ 1 ≤ γr)) := by
  sorry

theorem proposition_6_2_c_kill {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h₁ K : ℕ}
    (hwalk : IsMaximalWalk (B0145 g) δ h₁ K)
    (hC : lowerStopType H g δ h₁ 0 2 = StopType.C ∨
          upperStopType H g δ h₁ K 0 2 = StopType.C) :
    K ≤ 1 := by
  sorry

theorem lemma_6_3_bot_compare {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ}
    (hS : SixConstantStep H g F δ) {h₁ K : ℕ} (hK : 2 ≤ K)
    (hwalk : IsMaximalWalk (B0145 g) δ h₁ K)
    {a₁ b₁ c₁ d₁ aK bK cK dK x₁ γ₁ η₁ xK γK ηK : ℕ}
    (hrep1_0 : IsUnwrappedRep6 g 0 h₁ a₁ b₁) (hrep1_2 : IsUnwrappedRep6 g 2 h₁ c₁ d₁)
    (hrepK_0 : IsUnwrappedRep6 g 0 (h₁ + (K - 1) * δ) aK bK)
    (hrepK_2 : IsUnwrappedRep6 g 2 (h₁ + (K - 1) * δ) cK dK)
    (hx1 : (x₁ : ℤ) = W05 g F h₁) (hrepX1 : IsUnwrappedRep6 g 1 x₁ γ₁ η₁)
    (hxK : (xK : ℤ) = W05 g F (h₁ + (K - 1) * δ)) (hrepXK : IsUnwrappedRep6 g 1 xK γK ηK) :
    (lowerStopType H g δ h₁ 0 2 = StopType.B → b₁ = 1 →
      (∃ u'₀ v'₀ w'₀ : ℕ,
        ((u'₀ * g 0 + v'₀ * g 2 + w'₀ * g 4 : ℕ) : ℤ) = F - ((h₁ : ℤ) - (δ : ℤ)) + (g 1 : ℤ)) ∧
      (∀ u'₀ v'₀ w'₀ : ℕ,
        ((u'₀ * g 0 + v'₀ * g 2 + w'₀ * g 4 : ℕ) : ℤ) = F - ((h₁ : ℤ) - (δ : ℤ)) + (g 1 : ℤ) →
        (2 ≤ d₁ → u'₀ = 0) ∧
        ![a₁ + u'₀, v'₀, w'₀] ∈ Z_DN g (F + δ) ∧
        ((u'₀ * g 0 + v'₀ * g 2 + w'₀ * g 4 + g 4 : ℕ) : ℤ) = (x₁ : ℤ) + (δ : ℤ) ∧
        v'₀ ≤ γ₁ ∧
        ∀ Q ∈ Z_DN g (F + δ), v'₀ < Q 1 →
          minMult3 (gDn g) 1 ≤ Q 1 - v'₀ ∧
          ¬ IntMem H ((minMult3 (gDn g) 1 * g 2 : ℕ) - (δ : ℤ)))) ∧
    (upperStopType H g δ h₁ K 0 2 = StopType.B → cK = 1 →
      (∃ u₀ v₀ w₀ : ℕ,
        ((u₀ * g 1 + v₀ * g 3 + w₀ * g 5 : ℕ) : ℤ) = F - ((h₁ + K * δ : ℕ) : ℤ) + (g 4 : ℤ)) ∧
      (∀ u₀ v₀ w₀ : ℕ,
        ((u₀ * g 1 + v₀ * g 3 + w₀ * g 5 : ℕ) : ℤ) = F - ((h₁ + K * δ : ℕ) : ℤ) + (g 4 : ℤ) →
        (2 ≤ aK → w₀ = 0) ∧
        ![u₀, v₀, dK + w₀] ∈ Z_UP g (F - δ) ∧
        ((u₀ * g 1 + v₀ * g 3 + w₀ * g 5 + g 1 : ℕ) : ℤ) = (xK : ℤ) - (δ : ℤ) ∧
        v₀ ≤ ηK ∧
        ∀ P ∈ Z_UP g (F - δ), v₀ < P 1 →
          minMult3 (gUp g) 1 ≤ P 1 - v₀ ∧
          minMult3 (gUp g) 1 * g 3 + δ ∉ H)) := by
  sorry

theorem proposition_6_4_ba_sharp :
    (∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ} {h₁ K : ℕ},
      SixConstantStep H g F δ →
      IsMaximalWalk (B0145 g) δ h₁ K →
      ((lowerStopType H g δ h₁ 0 2 = StopType.B ∧ upperStopType H g δ h₁ K 0 2 = StopType.A) ∨
       (lowerStopType H g δ h₁ 0 2 = StopType.A ∧ upperStopType H g δ h₁ K 0 2 = StopType.B)) →
      K ≤ 3) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ h₁ : ℕ),
      SixConstantStep H g F δ ∧
      IsMaximalWalk (B0145 g) δ h₁ 3 ∧
      lowerStopType H g δ h₁ 0 2 = StopType.B ∧
      upperStopType H g δ h₁ 3 0 2 = StopType.A) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ h₁ : ℕ),
      SixConstantStep H g F δ ∧
      IsMaximalWalk (B0145 g) δ h₁ 3 ∧
      lowerStopType H g δ h₁ 0 2 = StopType.A ∧
      upperStopType H g δ h₁ 3 0 2 = StopType.B) := by
  sorry

theorem witness_6_4_ba_len_3 :
    SixConstantStep (AddSubmonoid.closure (Set.range gWitnessBA)) gWitnessBA 707 13 ∧
    IsMaximalWalk (B0145 gWitnessBA) 13 461 3 ∧
    lowerStopType (AddSubmonoid.closure (Set.range gWitnessBA)) gWitnessBA 13 461 0 2 = StopType.B ∧
    upperStopType (AddSubmonoid.closure (Set.range gWitnessBA)) gWitnessBA 13 461 3 0 2 = StopType.A := by
  sorry

theorem witness_6_4_ab_len_3 :
    SixConstantStep (AddSubmonoid.closure (Set.range gWitnessAB)) gWitnessAB 407 7 ∧
    presentationNumber gWitnessAB = 20 ∧
    IsMaximalWalk (B0145 gWitnessAB) 7 299 3 ∧
    lowerStopType (AddSubmonoid.closure (Set.range gWitnessAB)) gWitnessAB 7 299 0 2 = StopType.A ∧
    upperStopType (AddSubmonoid.closure (Set.range gWitnessAB)) gWitnessAB 7 299 3 0 2 = StopType.B := by
  sorry

theorem proposition_6_5_bb_sharp :
    (∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ} {h₁ K : ℕ},
      SixConstantStep H g F δ →
      IsMaximalWalk (B0145 g) δ h₁ K →
      lowerStopType H g δ h₁ 0 2 = StopType.B →
      upperStopType H g δ h₁ K 0 2 = StopType.B →
      K ≤ 2) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ h₁ : ℕ),
      SixConstantStep H g F δ ∧
      IsMaximalWalk (B0145 g) δ h₁ 2 ∧
      lowerStopType H g δ h₁ 0 2 = StopType.B ∧
      upperStopType H g δ h₁ 2 0 2 = StopType.B) := by
  sorry

theorem witness_6_5_bb_len_2 :
    SixConstantStep (AddSubmonoid.closure (Set.range gWitnessBB)) gWitnessBB 323 39 ∧
    IsMaximalWalk (B0145 gWitnessBB) 39 159 2 ∧
    lowerStopType (AddSubmonoid.closure (Set.range gWitnessBB)) gWitnessBB 39 159 0 2 = StopType.B ∧
    upperStopType (AddSubmonoid.closure (Set.range gWitnessBB)) gWitnessBB 39 159 2 0 2 = StopType.B := by
  sorry

theorem sec7_aa_walk_data_exists {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (hK2 : 2 ≤ K)
    (hwalk : IsMaximalWalk (B0145 g) δ h₁ K)
    (hloA : lowerStopType H g δ h₁ 0 2 = StopType.A)
    (hhiA : upperStopType H g δ h₁ K 0 2 = StopType.A) :
    (∀ x : Fin 6 → ℕ, (weightedDegree g x : ℤ) = (h₁ : ℤ) - δ - g 3 →
      x 0 = 0 ∧ x 2 = 0 ∧ x 4 = 0) ∧
    (∀ x : Fin 6 → ℕ, (weightedDegree g x : ℤ) = ((h₁ + K * δ : ℕ) : ℤ) - g 2 →
      x 1 = 0 ∧ x 3 = 0 ∧ x 5 = 0) ∧
    (∃ D : AAWalkData H g F δ h₁ K, D.q < minMult3 (gUp g) 1 ∧ D.q' < minMult3 (gDn g) 1) := by
  sorry

theorem lemma_7_1_aa_setup {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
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
        minMult3 (gUp g) 0 * g 1 ≠ minMult3 (gUp g) 2 * g 5 ∧
        minMult3 (gUp g) 0 * g 1 ≠ minMult3 (gUp g) 1 * g 3 ∧
        ∃ (x : ℕ) (r₁ : Fin 3 → ℕ),
          1 ≤ x ∧ IsHerzogRel3 (gUp g) 0 r₁ ∧ 1 ≤ r₁ 1 ∧ 1 ≤ r₁ 2 ∧
          ∀ t : Fin 3, (Pstar t : ℤ) =
            (![β₁ + D.p, D.q, ε₁ + D.s] t : ℤ) - (x : ℤ) * herzogVec3 (gUp g) 0 r₁ t) := by
  sorry

theorem proposition_7_2_aa_interior {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K)
    (hp : 1 ≤ D.p) (hs : 1 ≤ D.s) (hp' : 1 ≤ D.p') (hs' : 1 ≤ D.s') :
    K ≤ 3 := by
  sorry

theorem lemma_7_3_aa_uxkill_eta0 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K) (hK4 : 4 ≤ K)
    {β₁ ε₁ x₁ γ₁ η₁ xK γK ηK : ℕ}
    (hW1 : ((β₁ * g 1 + ε₁ * g 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ))
    (hsum : β₁ + ε₁ = K)
    (hx1 : (x₁ : ℤ) = W05 g F h₁) (hrepX1 : IsUnwrappedRep6 g 1 x₁ γ₁ η₁)
    (hxK : (xK : ℤ) = W05 g F (h₁ + (K - 1) * δ)) (hrepXK : IsUnwrappedRep6 g 1 xK γK ηK) :
    ((1 ≤ ηK → γK + 2 ≤ K + 1 →
        ∀ P ∈ Z_UP g (F - δ), P 0 ≤ β₁ + D.p ∧ P 2 ≤ ε₁ + D.s) ∧
     (1 ≤ γ₁ → η₁ + 2 ≤ K + 1 →
        ∀ Q ∈ Z_DN g (F + δ), Q 0 ≤ β₁ + D.p' ∧ Q 2 ≤ ε₁ + D.s')) ∧
    (1 ≤ ηK ∧ 1 ≤ γ₁) := by
  sorry

theorem lemma_7_4_aa_xjump_g2 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K)
    (hg2 : g 0 ≤ g 2 ∧ g 4 ≤ g 2) :
    K ≤ 3 := by
  sorry

theorem lemma_7_5_aa_g0_g4 {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
    (hS : SixConstantStep H g F δ) (D : AAWalkData H g F δ h₁ K) (hK4 : 4 ≤ K)
    (hzero : D.p = 0 ∨ D.s = 0 ∨ D.p' = 0 ∨ D.s' = 0)
    {β₁ ε₁ : ℕ}
    (hW1 : ((β₁ * g 1 + ε₁ * g 5 : ℕ) : ℤ) = F - (h₁ : ℤ) + (g 3 : ℤ))
    (hsum : β₁ + ε₁ = K)
    (hup : ∃ Pstar ∈ Z_UP g (F - δ), β₁ + D.p < Pstar 0)
    (hdn : ∃ Qstar ∈ Z_DN g (F + δ), β₁ + D.p' < Qstar 0)
    (hmax : (g 2 ≤ g 0 ∧ g 4 ≤ g 0) ∨ (g 0 ≤ g 4 ∧ g 2 ≤ g 4)) :
    False := by
  sorry

theorem lemma_7_6_boundary_sat {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ h₁ K : ℕ}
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
  sorry

theorem theorem_7_7_aa_sharp :
    (∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ} {h₁ K : ℕ},
      SixConstantStep H g F δ →
      IsMaximalWalk (B0145 g) δ h₁ K →
      lowerStopType H g δ h₁ 0 2 = StopType.A →
      upperStopType H g δ h₁ K 0 2 = StopType.A →
      K ≤ 3) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ h₁ : ℕ),
      SixConstantStep H g F δ ∧
      IsMaximalWalk (B0145 g) δ h₁ 3 ∧
      lowerStopType H g δ h₁ 0 2 = StopType.A ∧
      upperStopType H g δ h₁ 3 0 2 = StopType.A) := by
  sorry

theorem witness_7_7_aa_len_3_rho_22 :
    SixConstantStep (AddSubmonoid.closure (Set.range gWitnessAA)) gWitnessAA 605 11 ∧
    presentationNumber gWitnessAA = 22 ∧
    IsMaximalWalk (B0145 gWitnessAA) 11 411 3 ∧
    lowerStopType (AddSubmonoid.closure (Set.range gWitnessAA)) gWitnessAA 11 411 0 2 = StopType.A ∧
    upperStopType (AddSubmonoid.closure (Set.range gWitnessAA)) gWitnessAA 11 411 3 0 2 = StopType.A := by
  sorry

theorem theorem_1_1_part1 :
    (∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ},
      SixConstantStep H g F δ → M3 g ≤ 3) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ),
      SixConstantStep H g F δ ∧ M3 g = 3) := by
  sorry

theorem theorem_1_1_part2 :
    (∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ},
      SixConstantStep H g F δ →
      (∀ (i j : Fin 3) (h₁ K : ℕ), i ≠ j → IsMaximalWalk (twoPairSlot g i j) δ h₁ K →
        ((lowerStopType H g δ h₁ i j = StopType.C ∨ upperStopType H g δ h₁ K i j = StopType.C) →
          K ≤ 1) ∧
        (lowerStopType H g δ h₁ i j = StopType.B → upperStopType H g δ h₁ K i j = StopType.B →
          K ≤ 2) ∧
        (((lowerStopType H g δ h₁ i j = StopType.B ∧ upperStopType H g δ h₁ K i j = StopType.A) ∨
          (lowerStopType H g δ h₁ i j = StopType.A ∧ upperStopType H g δ h₁ K i j = StopType.B)) →
          K ≤ 3) ∧
        (lowerStopType H g δ h₁ i j = StopType.A → upperStopType H g δ h₁ K i j = StopType.A →
          K ≤ 3)) ∧
      Kmax g δ ≤ 3) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) (i j : Fin 3) (h₁ : ℕ),
      SixConstantStep H g F δ ∧ i ≠ j ∧ IsMaximalWalk (twoPairSlot g i j) δ h₁ 2 ∧
      lowerStopType H g δ h₁ i j = StopType.B ∧ upperStopType H g δ h₁ 2 i j = StopType.B) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) (i j : Fin 3) (h₁ : ℕ),
      SixConstantStep H g F δ ∧ i ≠ j ∧ IsMaximalWalk (twoPairSlot g i j) δ h₁ 3 ∧
      lowerStopType H g δ h₁ i j = StopType.B ∧ upperStopType H g δ h₁ 3 i j = StopType.A) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) (i j : Fin 3) (h₁ : ℕ),
      SixConstantStep H g F δ ∧ i ≠ j ∧ IsMaximalWalk (twoPairSlot g i j) δ h₁ 3 ∧
      lowerStopType H g δ h₁ i j = StopType.A ∧ upperStopType H g δ h₁ 3 i j = StopType.B) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) (i j : Fin 3) (h₁ : ℕ),
      SixConstantStep H g F δ ∧ i ≠ j ∧ IsMaximalWalk (twoPairSlot g i j) δ h₁ 3 ∧
      lowerStopType H g δ h₁ i j = StopType.A ∧ upperStopType H g δ h₁ 3 i j = StopType.A) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ),
      SixConstantStep H g F δ ∧ Kmax g δ = 3) := by
  sorry

theorem theorem_1_1_part3 :
    (∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ},
      SixConstantStep H g F δ →
      presentationNumber g ≤ 81 + 54 * Kmax g δ + 2 * M3 g ∧
      81 + 54 * Kmax g δ + 2 * M3 g ≤ 249) ∧
    S_CS6 ≤ 249 := by
  sorry

theorem theorem_1_1_main :
    (∀ {H : AddSubmonoid ℕ} {g : Fin 6 → ℕ} {F : ℤ} {δ : ℕ},
      SixConstantStep H g F δ →
      M3 g ≤ 3 ∧
      (∀ (i j : Fin 3) (h₁ K : ℕ), i ≠ j → IsMaximalWalk (twoPairSlot g i j) δ h₁ K →
        ((lowerStopType H g δ h₁ i j = StopType.C ∨ upperStopType H g δ h₁ K i j = StopType.C) →
          K ≤ 1) ∧
        (lowerStopType H g δ h₁ i j = StopType.B → upperStopType H g δ h₁ K i j = StopType.B →
          K ≤ 2) ∧
        (((lowerStopType H g δ h₁ i j = StopType.B ∧ upperStopType H g δ h₁ K i j = StopType.A) ∨
          (lowerStopType H g δ h₁ i j = StopType.A ∧ upperStopType H g δ h₁ K i j = StopType.B)) →
          K ≤ 3) ∧
        (lowerStopType H g δ h₁ i j = StopType.A → upperStopType H g δ h₁ K i j = StopType.A →
          K ≤ 3)) ∧
      Kmax g δ ≤ 3 ∧
      presentationNumber g ≤ 81 + 54 * Kmax g δ + 2 * M3 g ∧
      presentationNumber g ≤ 249) ∧
    S_CS6 ≤ 249 ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ),
      SixConstantStep H g F δ ∧ M3 g = 3) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) (i j : Fin 3) (h₁ : ℕ),
      SixConstantStep H g F δ ∧ i ≠ j ∧ IsMaximalWalk (twoPairSlot g i j) δ h₁ 2 ∧
      lowerStopType H g δ h₁ i j = StopType.B ∧ upperStopType H g δ h₁ 2 i j = StopType.B) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) (i j : Fin 3) (h₁ : ℕ),
      SixConstantStep H g F δ ∧ i ≠ j ∧ IsMaximalWalk (twoPairSlot g i j) δ h₁ 3 ∧
      lowerStopType H g δ h₁ i j = StopType.B ∧ upperStopType H g δ h₁ 3 i j = StopType.A) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) (i j : Fin 3) (h₁ : ℕ),
      SixConstantStep H g F δ ∧ i ≠ j ∧ IsMaximalWalk (twoPairSlot g i j) δ h₁ 3 ∧
      lowerStopType H g δ h₁ i j = StopType.A ∧ upperStopType H g δ h₁ 3 i j = StopType.B) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ) (i j : Fin 3) (h₁ : ℕ),
      SixConstantStep H g F δ ∧ i ≠ j ∧ IsMaximalWalk (twoPairSlot g i j) δ h₁ 3 ∧
      lowerStopType H g δ h₁ i j = StopType.A ∧ upperStopType H g δ h₁ 3 i j = StopType.A) ∧
    (∃ (H : AddSubmonoid ℕ) (g : Fin 6 → ℕ) (F : ℤ) (δ : ℕ),
      SixConstantStep H g F δ ∧ Kmax g δ = 3) := by
  sorry

end BresinskyB.Paper
