import OMAStatements.S_mo_442862
import Mathlib.Analysis.Calculus.MeanValue

private theorem constant_of_zero_derivative {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : ∀ t, HasDerivAt f 0 t) (s t : ℝ) :
    f s = f t := by
  refine is_const_of_fderiv_eq_zero (fun x => (hf x).differentiableAt) ?_ s t
  intro x
  rw [← toSpanSingleton_deriv, (hf x).deriv, ContinuousLinearMap.toSpanSingleton_zero]

-- The formal statement assumes that V has zero derivative on all of ℝ.
theorem OMA.solution : type_of% @OMA.S_mo_442862.main := by
  intro E _ _ Y V hY hV hNonneg
  have hVzero (t : ℝ) : V t = 0 :=
    (constant_of_zero_derivative hV t 0).trans (hNonneg 0 le_rfl)
  refine ⟨hVzero, constant_of_zero_derivative (f := Y) ?_⟩
  intro t
  simpa only [hVzero t] using hY t
