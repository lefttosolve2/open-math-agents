import OMAStatements.S_mo_14658
import Mathlib


open MeasureTheory ProbabilityTheory

theorem varL (μ : Measure (ℝ × ℝ)) [IsGaussian μ] (L : StrongDual ℝ (ℝ × ℝ)) :
    covarianceBilinDual μ L L = Var[id; μ.map L] := by
  rw [covarianceBilinDual_self_eq_variance (IsGaussian.memLp_two_id), variance_map]
  · rfl
  · exact measurable_id.aemeasurable
  · exact L.continuous.aemeasurable

theorem OMA.solution : type_of% @OMA.S_mo_14658.main := by
  intro μ ν _ _ a b ha hb h1 h2 h3
  set F : StrongDual ℝ (ℝ × ℝ) := ContinuousLinearMap.fst ℝ ℝ ℝ
  set S : StrongDual ℝ (ℝ × ℝ) := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hFF : covarianceBilinDual μ F F = covarianceBilinDual ν F F := by
    rw [varL, varL]
    show Var[id; μ.map Prod.fst] = Var[id; ν.map Prod.fst]
    rw [h1]
  have hSS : covarianceBilinDual μ S S = covarianceBilinDual ν S S := by
    rw [varL, varL]
    show Var[id; μ.map Prod.snd] = Var[id; ν.map Prod.snd]
    rw [h2]
  have hAA : covarianceBilinDual μ (a • F + b • S) (a • F + b • S) =
      covarianceBilinDual ν (a • F + b • S) (a • F + b • S) := by
    rw [varL, varL]
    have e : (⇑(a • F + b • S) : ℝ × ℝ → ℝ) = fun p => a * p.1 + b * p.2 := by
      funext p; simp [F, S]
    rw [e, h3]
  have expand : ∀ (m : Measure (ℝ × ℝ)) [IsGaussian m],
      covarianceBilinDual m (a • F + b • S) (a • F + b • S) =
        a ^ 2 * covarianceBilinDual m F F + 2 * (a * b) * covarianceBilinDual m F S +
          b ^ 2 * covarianceBilinDual m S S := by
    intro m _
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    rw [covarianceBilinDual_comm (μ := m) S F]
    ring
  have hFS : covarianceBilinDual μ F S = covarianceBilinDual ν F S := by
    have := hAA
    rw [expand μ, expand ν, hFF, hSS] at this
    have hab : 2 * (a * b) ≠ 0 := by positivity
    have := mul_left_cancel₀ hab (by linarith : 2 * (a * b) * covarianceBilinDual μ F S =
      2 * (a * b) * covarianceBilinDual ν F S)
    exact this
  apply IsGaussian.ext_covarianceBilinDual
  · -- means
    have hiμ : Integrable id μ := IsGaussian.integrable_id
    have hiν : Integrable id ν := IsGaussian.integrable_id
    apply Prod.ext
    · rw [fst_integral hiμ, fst_integral hiν]
      have e1 : ∫ x, (id x).1 ∂μ = ∫ t, t ∂(μ.map Prod.fst) :=
        (integral_map measurable_fst.aemeasurable aestronglyMeasurable_id).symm
      have e2 : ∫ x, (id x).1 ∂ν = ∫ t, t ∂(ν.map Prod.fst) :=
        (integral_map measurable_fst.aemeasurable aestronglyMeasurable_id).symm
      rw [e1, e2, h1]
    · rw [snd_integral hiμ, snd_integral hiν]
      have e1 : ∫ x, (id x).2 ∂μ = ∫ t, t ∂(μ.map Prod.snd) :=
        (integral_map measurable_snd.aemeasurable aestronglyMeasurable_id).symm
      have e2 : ∫ x, (id x).2 ∂ν = ∫ t, t ∂(ν.map Prod.snd) :=
        (integral_map measurable_snd.aemeasurable aestronglyMeasurable_id).symm
      rw [e1, e2, h2]
  · ext L L'
    have hL : L = L (1, 0) • F + L (0, 1) • S := by
      ext p <;> simp [F, S]
    have hL' : L' = L' (1, 0) • F + L' (0, 1) • S := by
      ext p <;> simp [F, S]
    rw [hL, hL']
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    rw [covarianceBilinDual_comm (μ := μ) S F, covarianceBilinDual_comm (μ := ν) S F, hFF, hSS, hFS]
