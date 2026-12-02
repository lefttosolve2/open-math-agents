import OMAReductions.R_mo_499750_R2_H2_R1

/-!
# mo-499750 step `R2.H2.R1.H1`: the continuous majorant is monotone above 32.

Let `g x = x / (log x - 11/10)`. On `[32, inf)` the denominator is positive, and
`g' x = (log x - 21/10) / (log x - 11/10)^2 >= 0`, because `log x >= log 32 = 5 log 2 > 21/10`.
Hence `g` is monotone on `[32, inf)`.
-/

open Filter

/-- The continuous majorant whose monotonicity on `[32, inf)` is needed. -/
noncomputable def moG (x : ℝ) : ℝ := x / (Real.log x - 11/10)

theorem moG_mono : MonotoneOn moG (Set.Ici (32 : ℝ)) := by
  have hlog_gt : ∀ x : ℝ, (32 : ℝ) ≤ x → (11/10 : ℝ) < Real.log x := by
    intro x hx
    have h1 : Real.log 32 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have h2 : (11/10 : ℝ) < Real.log 32 := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
      push_cast
      linarith [Real.log_two_gt_d9]
    linarith
  refine monotoneOn_of_deriv_nonneg (convex_Ici (32 : ℝ)) ?_ ?_ ?_
  · have hlogc : ContinuousOn (fun x : ℝ => Real.log x) (Set.Ici (32 : ℝ)) :=
      Real.continuousOn_log.mono (by
        intro x hx
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [Set.mem_Ici.mp hx])
    refine ContinuousOn.div continuousOn_id (hlogc.sub continuousOn_const) ?_
    intro x hx
    have := hlog_gt x hx
    intro hzero
    linarith
  · intro x hx
    have hx32 : (32 : ℝ) < x := by simpa [interior_Ici] using hx
    have hx0 : x ≠ 0 := by linarith
    have hden : Real.log x - 11/10 ≠ 0 := by
      have := hlog_gt x hx32.le
      intro h
      linarith
    apply DifferentiableAt.differentiableWithinAt
    exact DifferentiableAt.div differentiableAt_id
      ((Real.differentiableAt_log hx0).sub_const (11/10)) hden
  · intro x hx
    have hx32 : (32 : ℝ) < x := by simpa [interior_Ici] using hx
    have hx0 : x ≠ 0 := by linarith
    have hlog21 : (21/10 : ℝ) ≤ Real.log x := by
      have h1 : Real.log 32 ≤ Real.log x := Real.log_le_log (by norm_num) hx32.le
      have h3 : (21/10 : ℝ) ≤ Real.log 32 := by
        rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
        push_cast
        linarith [Real.log_two_gt_d9]
      linarith
    have hden : Real.log x - 11/10 ≠ 0 := by
      have := hlog_gt x hx32.le
      intro h
      linarith
    have h1 : HasDerivAt (fun y : ℝ => Real.log y - 11/10) (x⁻¹) x :=
      (Real.hasDerivAt_log hx0).sub_const (11/10)
    have h2 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have h3 := h2.div h1 hden
    have h4 : (1 * (Real.log x - 11/10) - x * x⁻¹) = Real.log x - 21/10 := by
      rw [mul_inv_cancel₀ hx0, one_mul]
      ring
    rw [h4] at h3
    change 0 ≤ deriv (fun y : ℝ => y / (Real.log y - 11/10)) x
    have hk : deriv ((fun y : ℝ => y) / fun y : ℝ => Real.log y - 11/10) x
        = (Real.log x - 21/10) / (Real.log x - 11/10) ^ 2 := h3.deriv
    rw [show (fun y : ℝ => y / (Real.log y - 11/10))
          = ((fun y : ℝ => y) / fun y : ℝ => Real.log y - 11/10) from rfl, hk]
    apply div_nonneg _ (sq_nonneg _)
    linarith

theorem OMA.solution : OMA.R_mo_499750_R2_H2_R1.H1 := by
  intro a b ha hab
  exact moG_mono (by simpa using ha) (by simp only [Set.mem_Ici]; linarith) hab
