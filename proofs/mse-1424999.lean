import OMAStatements.S_mse_1424999
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1424999.main := by
  intro f f' a b k hab hc hd ha hb
  obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_zero (f := fun x => Real.exp (k * x) * f x)
    (f' := fun x => Real.exp (k * x) * k * f x + Real.exp (k * x) * f' x) hab
    (ContinuousOn.mul (by fun_prop) hc) (by simp [ha, hb]) (by
      intro x hx
      have hk : HasDerivAt (fun y : ℝ => k * y) k x := by
        simpa using (hasDerivAt_id' x).const_mul k
      exact hk.exp.mul (hd x hx))
  refine ⟨c, hc1, ?_⟩
  have hc3 : Real.exp (k * c) * k * f c + Real.exp (k * c) * f' c = 0 := hc2
  have he := Real.exp_pos (k * c)
  have h4 : Real.exp (k * c) * (k * f c + f' c) = 0 := by linear_combination hc3
  exact (mul_eq_zero.mp h4).resolve_left he.ne'
