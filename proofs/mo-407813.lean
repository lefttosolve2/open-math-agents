import OMAStatements.S_mo_407813
import Mathlib

private lemma tanh_deriv (x : ℝ) : HasDerivAt Real.tanh (1 - (Real.tanh x)^2) x := by
  have hn := (Real.cosh_pos x).ne'
  convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hn using 1 <;> try rfl <;> try infer_instance <;> try subsingleton <;> try (with_reducible_and_instances rfl) <;> try (first | exact Real.instAddCommGroup.ext | rfl') 
  · funext y
    exact Real.tanh_eq_sinh_div_cosh y
  · rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_407813.main := by
  intro x
  have h := tanh_deriv x
  refine ⟨h, ?_⟩
  simpa using ((h.pow 2).const_sub (1 : ℝ))
