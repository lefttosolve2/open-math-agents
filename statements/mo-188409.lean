import Mathlib

/-!
# Nonnegativity and population decay for the SIRS system

https://mathoverflow.net/questions/188409
The answer uses the invariant nonnegative region and the decreasing living
population. In particular, the infected population is nonincreasing if the
initial living population is at or below the infection threshold.
-/

namespace OMA.S_mo_188409

open Set

theorem main : ∀ (α β ζ ρ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hζ : 0 ≤ ζ) (hρ : 0 ≤ ρ)
    (S I R : ℝ → ℝ) (hScont : Continuous S) (hIcont : Continuous I)
    (hS₀ : 0 ≤ S 0) (hI₀ : 0 ≤ I 0) (hR₀ : 0 ≤ R 0)
    (hS : ∀ t ∈ Ici (0 : ℝ), HasDerivAt S (-(α * S t * I t) + ζ * R t) t)
    (hI : ∀ t ∈ Ici (0 : ℝ), HasDerivAt I (α * S t * I t - β * I t - ρ * I t) t)
    (hR : ∀ t ∈ Ici (0 : ℝ), HasDerivAt R (β * I t - ζ * R t) t),
    (∀ t ∈ Ici (0 : ℝ), 0 ≤ S t ∧ 0 ≤ I t ∧ 0 ≤ R t) ∧
    AntitoneOn (fun t => S t + I t + R t) (Ici (0 : ℝ)) ∧
    (α * (S 0 + I 0 + R 0) ≤ β + ρ → AntitoneOn I (Ici (0 : ℝ))) := by
  sorry

end OMA.S_mo_188409
