import OMAStatements.S_mo_461229
import Mathlib

/-!
The derivative facts follow from the chain rule. For the integral, the integrand equals
exp (-(k^2)*(t+s)) * exp ((2*k^2) * r), and the integral of exp (a*r) over (-inf, s] is
exp (a*s) / a for a > 0. The last fact is the special case s = 0, t = 1/k^2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_461229.main := by
  intro k hk
  have hk2 : (k ^ 2 : ℝ) ≠ 0 := by positivity
  have key : ∀ s t : ℝ, (∫ r in Set.Iic s, Real.exp (-(k^2)*(t-r)) *
      Real.exp (-(k^2)*(s-r))) = Real.exp (-(k^2)*(t-s)) / (2*k^2) := by
    intro s t
    have h1 : ∀ r : ℝ, Real.exp (-(k^2)*(t-r)) * Real.exp (-(k^2)*(s-r)) =
        Real.exp (-(k^2)*(t+s)) * Real.exp ((2*k^2) * r) := by
      intro r
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    simp only [h1]
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Iic (by positivity),
      ← mul_div_assoc, ← Real.exp_add]
    congr 2
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    convert ((hasDerivAt_id' t).const_mul (-(k^2))).exp using 1
    ring
  · intro x
    constructor
    · convert ((hasDerivAt_id' x).const_mul k).cos using 1
      ring
    · exact ((((hasDerivAt_id' x).const_mul k).sin).const_mul (-k)).congr_deriv (by ring)
  · intro s t _
    exact key s t
  · rw [key 0 (1/k^2), sub_zero, neg_mul, mul_one_div_cancel hk2]
