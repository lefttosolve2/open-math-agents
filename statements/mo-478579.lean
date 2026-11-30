import Mathlib

/-!
# Construct a differentiable function whose gradient has a prescribed modulus of continuity

Source: https://mathoverflow.net/questions/478579 (Akira)
Credit: @MattGaiser

The dimension d is an arbitrary positive natural number, as is standard for Euclidean space
in the question. The norm is the Euclidean norm and volume is Lebesgue measure. The function
psi is exactly the piecewise modulus in the question, and the same positive constant bounds
the potential, its gradient growth and its gradient modulus. Failure of local Lipschitzness
means that the gradient fails to be locally Lipschitz at at least one point.
-/

namespace OMA.S_mo_478579

noncomputable def alpha : ℝ := Real.exp (-(1 + Real.sqrt 2))

noncomputable def psi (x : ℝ) : ℝ :=
  if x = 0 then 0 else if x ≤ alpha then x * |Real.log x| ^ 2 else x - 2 * alpha * Real.log alpha

theorem main :
    ∀ d : ℕ, 0 < d → ∃ V : EuclideanSpace ℝ (Fin d) → ℝ,
      Differentiable ℝ V ∧ ¬ ConvexOn ℝ Set.univ V ∧
      MeasureTheory.Integrable (fun x => Real.exp (-V x)) ∧
      (∃ C : ℝ, 0 < C ∧
        (∀ x, -C ≤ V x ∧ |V x| + ‖gradient V x‖^2 ≤ C * (1 + ‖x‖^2)) ∧
        ∀ x y, ‖gradient V x - gradient V y‖^2 ≤ C * psi (‖x-y‖^2)) ∧
      ¬ LocallyLipschitz (gradient V) := by
  sorry

end OMA.S_mo_478579
