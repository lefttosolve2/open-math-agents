import OMAStatements.S_mo_14658
import Mathlib

namespace OMA.X_mo_14658

open MeasureTheory ProbabilityTheory

noncomputable def lin (a b : ℝ) : StrongDual ℝ (ℝ × ℝ) :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem lin_fun (a b : ℝ) : (⇑(lin a b) : ℝ × ℝ → ℝ) = fun p => a * p.1 + b * p.2 := by
  ext p; simp [lin]

theorem eq_lin (L : StrongDual ℝ (ℝ × ℝ)) : L = lin (L (1, 0)) (L (0, 1)) := by
  ext <;> simp [lin]

theorem mean_lin (μ : Measure (ℝ × ℝ)) [IsGaussian μ] (a b : ℝ) :
    μ[lin a b] = a * μ[fun p => p.1] + b * μ[fun p => p.2] := by
  rw [lin_fun]
  have h1 : Integrable (fun p : ℝ × ℝ => p.1) μ :=
    IsGaussian.integrable_dual μ (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have h2 : Integrable (fun p : ℝ × ℝ => p.2) μ :=
    IsGaussian.integrable_dual μ (ContinuousLinearMap.snd ℝ ℝ ℝ)
  rw [integral_add (h1.const_mul a) (h2.const_mul b), integral_const_mul, integral_const_mul]

theorem var_lin (μ : Measure (ℝ × ℝ)) [IsGaussian μ] (a b : ℝ) :
    Var[fun p : ℝ × ℝ => a * p.1 + b * p.2; μ] =
      a ^ 2 * Var[fun p : ℝ × ℝ => p.1; μ] +
        2 * (a * b) * cov[fun p : ℝ × ℝ => p.1, fun p : ℝ × ℝ => p.2; μ] +
        b ^ 2 * Var[fun p : ℝ × ℝ => p.2; μ] := by
  have h1 : MemLp (fun p : ℝ × ℝ => a * p.1) 2 μ := by
    exact IsGaussian.memLp_dual μ (a • ContinuousLinearMap.fst ℝ ℝ ℝ) 2 (by simp)
  have h2 : MemLp (fun p : ℝ × ℝ => b * p.2) 2 μ := by
    exact IsGaussian.memLp_dual μ (b • ContinuousLinearMap.snd ℝ ℝ ℝ) 2 (by simp)
  rw [variance_fun_add h1 h2, variance_const_mul, variance_const_mul,
    covariance_const_mul_left, covariance_const_mul_right]
  ring

theorem map_lin_eq (μ ν : Measure (ℝ × ℝ)) [IsGaussian μ] [IsGaussian ν] (a b : ℝ)
    (hm : μ[lin a b] = ν[lin a b])
    (hv : Var[fun p : ℝ × ℝ => a * p.1 + b * p.2; μ] = Var[fun p : ℝ × ℝ => a * p.1 + b * p.2; ν]) :
    μ.map (lin a b) = ν.map (lin a b) := by
  rw [IsGaussian.map_eq_gaussianReal, IsGaussian.map_eq_gaussianReal, hm, lin_fun, hv]

end OMA.X_mo_14658

open MeasureTheory ProbabilityTheory OMA.X_mo_14658 in
theorem OMA.solution : type_of% @OMA.S_mo_14658.main := by
  intro μ ν _ _ a b ha hb h1 h2 h3
  -- means of the coordinates
  have m1 : μ[fun p : ℝ × ℝ => p.1] = ν[fun p : ℝ × ℝ => p.1] := by
    have e1 : μ[fun p : ℝ × ℝ => p.1] = ∫ x, x ∂(μ.map Prod.fst) :=
      (integral_map measurable_fst.aemeasurable aestronglyMeasurable_id).symm
    have e2 : ν[fun p : ℝ × ℝ => p.1] = ∫ x, x ∂(ν.map Prod.fst) :=
      (integral_map measurable_fst.aemeasurable aestronglyMeasurable_id).symm
    rw [e1, e2, h1]
  have m2 : μ[fun p : ℝ × ℝ => p.2] = ν[fun p : ℝ × ℝ => p.2] := by
    have e1 : μ[fun p : ℝ × ℝ => p.2] = ∫ x, x ∂(μ.map Prod.snd) :=
      (integral_map measurable_snd.aemeasurable aestronglyMeasurable_id).symm
    have e2 : ν[fun p : ℝ × ℝ => p.2] = ∫ x, x ∂(ν.map Prod.snd) :=
      (integral_map measurable_snd.aemeasurable aestronglyMeasurable_id).symm
    rw [e1, e2, h2]
  have v1 : Var[fun p : ℝ × ℝ => p.1; μ] = Var[fun p : ℝ × ℝ => p.1; ν] := by
    rw [← variance_id_map measurable_fst.aemeasurable,
      ← variance_id_map measurable_fst.aemeasurable]
    exact congrArg (fun m => Var[id; m]) h1
  have v2 : Var[fun p : ℝ × ℝ => p.2; μ] = Var[fun p : ℝ × ℝ => p.2; ν] := by
    rw [← variance_id_map measurable_snd.aemeasurable,
      ← variance_id_map measurable_snd.aemeasurable]
    exact congrArg (fun m => Var[id; m]) h2
  have v3 : Var[fun p : ℝ × ℝ => a * p.1 + b * p.2; μ] =
      Var[fun p : ℝ × ℝ => a * p.1 + b * p.2; ν] := by
    have hm : Measurable fun p : ℝ × ℝ => a * p.1 + b * p.2 := by fun_prop
    rw [← variance_id_map hm.aemeasurable, ← variance_id_map hm.aemeasurable]
    exact congrArg (fun m => Var[id; m]) h3
  have hc : cov[fun p : ℝ × ℝ => p.1, fun p : ℝ × ℝ => p.2; μ] =
      cov[fun p : ℝ × ℝ => p.1, fun p : ℝ × ℝ => p.2; ν] := by
    rw [var_lin, var_lin, v1, v2] at v3
    have hab : 2 * (a * b) ≠ 0 := by positivity
    have := v3
    apply mul_left_cancel₀ hab
    linarith
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, eq_lin L]
  congr 1
  apply map_lin_eq
  · rw [mean_lin, mean_lin, m1, m2]
  · rw [var_lin, var_lin, v1, v2, hc]
