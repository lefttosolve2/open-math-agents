import OMAStatements.S_mse_877074
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_877074.main := by
  intro u hu hode h0
  have hgd : Differentiable ℝ (fun x => (u x - 1) * Real.exp x) := (hu.sub_const 1).mul Real.differentiable_exp
  have hderiv : ∀ x, deriv (fun x => (u x - 1) * Real.exp x) x = 0 := by
    intro x
    have h1 : HasDerivAt (fun x => (u x - 1) * Real.exp x) (deriv u x * Real.exp x + (u x - 1) * Real.exp x) x :=
      ((hu x).hasDerivAt.sub_const 1).mul (Real.hasDerivAt_exp x)
    rw [h1.deriv]
    have h2 := hode x
    linear_combination (Real.exp x) * h2
  have hconst := is_const_of_deriv_eq_zero hgd hderiv
  have hval : ∀ x, u x = 1 - Real.exp (-x) := by
    intro x
    have h1 := hconst x 0
    simp only [h0, Real.exp_zero] at h1
    have hex : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add]
      simp
    linear_combination (Real.exp (-x)) * h1 - (u x - 1) * hex
  have h2 := (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) Filter.atTop (nhds 1)).sub Real.tendsto_exp_neg_atTop_nhds_zero
  rw [sub_zero] at h2
  exact h2.congr (fun x => (hval x).symm)
