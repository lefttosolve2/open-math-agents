import Mathlib

/-!
# Conductor of character

Source: https://mathoverflow.net/questions/78210

The conductor exponent of the square is the first level at which the
character takes only the values ±1. Thus squaring cannot increase the
conductor, and a strict drop occurs exactly when the character is already
quadratic or trivial on the unit group one level below its conductor.
-/

namespace OMA.S_mo_78210

open ValuativeRel
open scoped Classical

def AtLevel {K : Type*} [Field K] [ValuativeRel K] (n : ℕ) (u : (𝒪[K])ˣ) : Prop :=
  (u : 𝒪[K]) - 1 ∈ IsLocalRing.maximalIdeal (𝒪[K]) ^ n

noncomputable def value {K : Type*} [Field K] [ValuativeRel K] (χ : Kˣ →* ℂˣ)
    (u : (𝒪[K])ˣ) : ℂ :=
  ↑(χ (Units.map (algebraMap (𝒪[K]) K).toMonoidHom u))

theorem main : ∀ {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (χ : Kˣ →* ℂˣ)
    (hχ : ∃ n, ∀ u, AtLevel n u → value χ u = 1),
    ∃ hsq : (∃ n, ∀ (u : (𝒪[K])ˣ), AtLevel n u → value (χ ^ 2) u = 1),
      Nat.find hsq ≤ Nat.find hχ ∧
      (∀ n, Nat.find hsq ≤ n ↔
        ∀ u, AtLevel n u → value χ u = 1 ∨ value χ u = -1) ∧
      (Nat.find hsq < Nat.find hχ ↔
        0 < Nat.find hχ ∧
          ∀ u, AtLevel (Nat.find hχ - 1) u → value χ u = 1 ∨ value χ u = -1) := by
  sorry

end OMA.S_mo_78210
