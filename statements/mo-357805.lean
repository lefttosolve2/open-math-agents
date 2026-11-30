import Mathlib

/-!
# Exponential-map domains in the flat Lorentzian half-plane

https://mathoverflow.net/questions/357805

The open half-plane t > 0 carries the constant Lorentz metric dx² − dt² and the
unit observer ∂t. Its geodesic equation in these coordinates is zero acceleration,
and the observer norm squared of a tangent vector v is v.1² + v.2².
The largest open observer ball in the domain at p has radius p.2, so there is
no uniform positive lower bound even on this single flat spacetime.
-/

open Set

namespace OMA.S_mo_357805

/-- The geodesic with initial data p and v exists in the half-plane up to time one. -/
def InExpDomain (p v : ℝ × ℝ) : Prop :=
  ∃ x t vx vt : ℝ → ℝ,
    x 0 = p.1 ∧ t 0 = p.2 ∧ vx 0 = v.1 ∧ vt 0 = v.2 ∧
    ∀ s ∈ Icc (0 : ℝ) 1, 0 < t s ∧
      HasDerivAt x (vx s) s ∧ HasDerivAt t (vt s) s ∧
      HasDerivAt vx 0 s ∧ HasDerivAt vt 0 s

theorem main :
    (∀ p v : ℝ × ℝ, 0 < p.2 → (InExpDomain p v ↔ 0 < p.2 + v.2)) ∧
    (∀ p : ℝ × ℝ, 0 < p.2 → ∀ r : ℝ, 0 ≤ r →
      ((∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 < r ^ 2 → InExpDomain p v) ↔ r ≤ p.2)) ∧
    (∀ r : ℝ, 0 < r → ∃ p v : ℝ × ℝ,
      0 < p.2 ∧ v.1 ^ 2 + v.2 ^ 2 < r ^ 2 ∧ ¬ InExpDomain p v) := by
  sorry

end OMA.S_mo_357805
