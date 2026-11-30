import OMAStatements.S_mo_66613
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_66613.main := by
  intro ε hε m
  set K : ℝ := 2 / ε with hK
  let F : ℝ → ℝ := fun x => ε / 2 * (1 + Real.sin (K * (x - 1 / 2)))
  let H : ℝ → ℝ := fun x => (4 * x * (1 - x)) ^ m * F x
  have hFc : ContDiff ℝ ⊤ F := by
    apply contDiff_const.mul
    exact contDiff_const.add (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hgc : ContDiff ℝ ⊤ (fun x : ℝ => (4 * x * (1 - x)) ^ m) :=
    ((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).pow m
  refine ⟨H, hgc.mul hFc, ?_, ⟨F, hFc, fun x => rfl⟩, ?_⟩
  · intro x hx
    have hg0 : 0 ≤ 4 * x * (1 - x) := by nlinarith [hx.1, hx.2]
    have hg1 : 4 * x * (1 - x) ≤ 1 := by nlinarith [sq_nonneg (2 * x - 1)]
    have hpow0 : 0 ≤ (4 * x * (1 - x)) ^ m := pow_nonneg hg0 m
    have hpow1 : (4 * x * (1 - x)) ^ m ≤ 1 := pow_le_one₀ hg0 hg1
    have hs1 := Real.sin_le_one (K * (x - 1 / 2))
    have hs2 := Real.neg_one_le_sin (K * (x - 1 / 2))
    have hF0 : 0 ≤ F x := by simp only [F]; nlinarith
    have hF1 : F x ≤ ε := by simp only [F]; nlinarith
    refine ⟨mul_nonneg hpow0 hF0, ?_⟩
    calc (4 * x * (1 - x)) ^ m * F x ≤ 1 * F x := mul_le_mul_of_nonneg_right hpow1 hF0
      _ ≤ ε := by linarith
  · have h1 : HasDerivAt (fun x : ℝ => 4 * x) 4 (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul (4 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 : ℝ)
    have hg : HasDerivAt (fun x : ℝ => 4 * x * (1 - x)) 0 (1 / 2) := by
      have := h1.fun_mul h2
      exact this.congr_deriv (by norm_num)
    have hgm := hg.fun_pow m
    have hF : HasDerivAt F (ε / 2 * (Real.cos (K * (1 / 2 - 1 / 2)) * (K * 1))) (1 / 2) := by
      have := ((((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).const_mul K).sin.const_add 1).const_mul
        (ε / 2)
      simpa [F] using this
    have hH := hgm.fun_mul hF
    have hd : deriv H (1 / 2) = _ := hH.deriv
    have hval : (4 * (1 / 2 : ℝ) * (1 - 1 / 2)) = 1 := by norm_num
    have key : deriv H (1 / 2) = 1 := by
      rw [hd]
      simp only [hval, one_pow, mul_zero, zero_mul, zero_add, one_mul, sub_self,
        Real.cos_zero, mul_one]
      rw [hK]; field_simp
    have hs : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [key]
    linarith
