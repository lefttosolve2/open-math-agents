import OMAStatements.S_arxiv_2311_04347
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_04347.main := by
  intro α scale s hα hsc hs
  have hscC : (scale : ℂ) ≠ 0 := by exact_mod_cast hsc.ne'
  have hpow : (scale : ℂ) ^ (α : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hscC]; exact Complex.exp_ne_zero _
  have ha : 0 < ((α : ℂ) + s - 1).re := by
    have e : ((α : ℂ) + s - 1).re = α + s.re - 1 := by simp
    rw [e]; linarith
  have hr : 0 < 1 / scale := by positivity
  have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
      (t : ℂ) ^ (s - 1) • OMA.S_arxiv_2311_04347.gammaWeight α scale t =
      ((t : ℂ) ^ ((α : ℂ) + s - 1 - 1) * Complex.exp (-(((1 / scale : ℝ) : ℂ) * t))) *
        ((scale : ℂ) ^ (α : ℂ) * Complex.Gamma α)⁻¹ := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (Set.mem_Ioi.1 ht).ne'
    have e1 : (t : ℂ) ^ ((α : ℂ) + s - 1 - 1) =
        (t : ℂ) ^ (s - 1) * (t : ℂ) ^ ((α : ℂ) - 1) := by
      rw [← Complex.cpow_add _ _ ht0]; congr 1; ring
    have e2 : ((Real.exp (-(t / scale)) : ℝ) : ℂ) =
        Complex.exp (-(((1 / scale : ℝ) : ℂ) * t)) := by
      push_cast; congr 1; ring
    unfold OMA.S_arxiv_2311_04347.gammaWeight
    rw [smul_eq_mul, e1, e2]
    ring
  unfold mellin
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    MeasureTheory.integral_mul_const, Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hr]
  have h1 : (1 / ((1 / scale : ℝ) : ℂ)) = (scale : ℂ) := by push_cast; field_simp
  have h2 : (scale : ℂ) ^ ((α : ℂ) + s - 1) =
      (scale : ℂ) ^ (s - 1) * (scale : ℂ) ^ (α : ℂ) := by
    rw [← Complex.cpow_add _ _ hscC]; congr 1; ring
  have h3 := mul_inv_cancel₀ hpow
  rw [h1, h2, mul_inv, div_eq_mul_inv]
  linear_combination ((scale : ℂ) ^ (s - 1) * Complex.Gamma ((α : ℂ) + s - 1) *
    (Complex.Gamma (α : ℂ))⁻¹) * h3
