import OMAStatements.S_arxiv_2610_04944
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04944.main := by
  have hf : Continuous (fun u : ℝ => u ^ 2 * (u - 1) / (1 + u ^ 2)) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun u => by positivity)
  have hderiv : ∀ t : ℝ, HasDerivAt OMA.S_arxiv_2610_04944.potential
      (120 * (t ^ 2 * (t - 1) / (1 + t ^ 2))) t := fun t =>
    ((hf.integral_hasStrictDerivAt 1 t).hasDerivAt).const_mul 120
  have hd : deriv OMA.S_arxiv_2610_04944.potential =
      fun t : ℝ => 120 * (t ^ 2 * (t - 1) / (1 + t ^ 2)) := funext fun t => (hderiv t).deriv
  have h2 : ∀ t : ℝ, HasDerivAt (deriv OMA.S_arxiv_2610_04944.potential)
      (120 * (1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2)) t := by
    intro t
    rw [hd]
    have hN : HasDerivAt (fun u : ℝ => u ^ 2 * (u - 1)) (2 * t * (t - 1) + t ^ 2 * 1) t := by
      have h := (hasDerivAt_pow 2 t).fun_mul ((hasDerivAt_id t).sub_const 1)
      simpa using h
    have hD : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * t) t := by
      have h := (hasDerivAt_pow 2 t).const_add 1
      simpa using h
    have hpos : (1 + t ^ 2) ≠ 0 := by positivity
    refine ((hN.fun_div hD hpos).const_mul 120).congr_deriv ?_
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_arxiv_2610_04944.potential
    simp
  · unfold OMA.S_arxiv_2610_04944.potential
    rw [intervalIntegral.integral_symm]
    have hmono : ∫ u in (0 : ℝ)..1, (u ^ 3 - u ^ 2) ≤
        ∫ u in (0 : ℝ)..1, u ^ 2 * (u - 1) / (1 + u ^ 2) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (hf.intervalIntegrable _ _)
      intro u hu
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg u) (sq_nonneg u)) (sub_nonneg.mpr hu.2)]
    have hval : ∫ u in (0 : ℝ)..1, (u ^ 3 - u ^ 2) = -(1 / 12) := by
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow, integral_pow]
      norm_num
    linarith
  · rw [(hderiv 0).deriv]; norm_num
  · rw [(hderiv 1).deriv]; norm_num
  · intro t
    refine ⟨?_, hderiv t, h2 t, ?_⟩
    · unfold OMA.S_arxiv_2610_04944.potential
      rcases le_or_gt 1 t with ht | ht
      · apply mul_nonneg (by norm_num)
        apply intervalIntegral.integral_nonneg ht
        intro u hu
        exact div_nonneg (mul_nonneg (sq_nonneg u) (by linarith [hu.1])) (by positivity)
      · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
        apply mul_nonneg (by norm_num)
        apply intervalIntegral.integral_nonneg ht.le
        intro u hu
        have h3 : u ^ 2 * (u - 1) / (1 + u ^ 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) (by linarith [hu.2])) (by positivity)
        linarith
    · rw [(h2 t).deriv]
      have hq1 : (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (t ^ 2), sq_nonneg (t - 1), sq_nonneg t]
      have hq2 : -2 ≤ (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (t ^ 2), sq_nonneg (t + 1), sq_nonneg t]
      rw [abs_le]
      constructor <;> linarith
