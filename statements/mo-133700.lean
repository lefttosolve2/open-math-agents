import Mathlib

/-!
# A real-holomorphic Hamiltonian field is Killing

MathOverflow 133700, Q1 and Vladimir S Matveev's answer.
https://mathoverflow.net/questions/133700

These are local coordinate expressions on an arbitrary open chart. The
alternating form is closed, its contraction with the field is the derivative
of a potential, and the Lie derivative of the complex structure vanishes.
The metric is recovered from the form and complex structure by compatibility.
Only the differentiability used in this implication is required.
-/

namespace OMA.S_mo_133700

theorem main :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E},
    IsOpen U →
    ∀ (V : E → E) (J : E → E →L[ℝ] E)
      (ω g : E → E →L[ℝ] E →L[ℝ] ℝ) (H : E → ℝ),
    DifferentiableOn ℝ V U → DifferentiableOn ℝ J U →
    DifferentiableOn ℝ ω U → ContDiffOn ℝ 2 H U →
    (∀ x ∈ U, ∀ u v, ω x u v = -ω x v u) →
    (∀ x ∈ U, ∀ a u v,
      fderiv ℝ ω x a u v - fderiv ℝ ω x u a v + fderiv ℝ ω x v a u = 0) →
    (∀ x ∈ U, ∀ u, ω x (V x) u = fderiv ℝ H x u) →
    (∀ x ∈ U, ∀ u,
      fderiv ℝ J x (V x) u + J x (fderiv ℝ V x u) - fderiv ℝ V x (J x u) = 0) →
    (∀ x ∈ U, ∀ u v, g x u v = ω x u (J x v)) →
    ∀ x ∈ U, ∀ u v,
      fderiv ℝ (fun y => g y u v) x (V x) +
        g x (fderiv ℝ V x u) v + g x u (fderiv ℝ V x v) = 0 := by
  sorry

end OMA.S_mo_133700
