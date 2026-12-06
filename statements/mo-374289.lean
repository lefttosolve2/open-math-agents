import Mathlib

/-! # On strong ℂ-linear convexity
https://mathoverflow.net/questions/374289
We use the holomorphic convexity characterization of pseudoconvexity for domains in ℂⁿ: every compact subset has compact holomorphic hull. -/
namespace OMA.S_mo_374289
open Set
abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)
def Defines {n : ℕ} (D : Set (E n)) (r : E n → ℝ) : Prop :=
  D = {z | r z < 0} ∧ ContDiff ℝ 1 r ∧ ∀ w ∈ frontier D, fderiv ℝ r w ≠ 0
noncomputable def delta {n : ℕ} (r : E n → ℝ) (w z : E n) : ℂ :=
  ((fderiv ℝ r w (z-w) : ℝ) - Complex.I * (fderiv ℝ r w (Complex.I • (z-w)) : ℝ)) / 2
def hull {n : ℕ} (D K : Set (E n)) : Set (E n) :=
  {z ∈ D | ∀ f : E n → ℂ, DifferentiableOn ℂ f D → ∀ M : ℝ, (∀ x ∈ K, ‖f x‖ ≤ M) → ‖f z‖ ≤ M}
theorem main : ∀ (n : ℕ), 0 < n → ∀ D : Set (E n), IsOpen D → IsConnected D →
  (∃ r, Defines D r) →
  (∀ r, Defines D r → ∃ C : ℝ, 0 < C ∧ ∀ w ∈ frontier D, ∀ z ∈ closure D,
    C * ‖z-w‖^2 ≤ ‖delta r w z‖) →
  ∀ K ⊆ D, IsCompact K → IsCompact (hull D K) := by sorry
end OMA.S_mo_374289
