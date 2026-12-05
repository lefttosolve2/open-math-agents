import OMAStatements.S_mo_14658
import Mathlib

open MeasureTheory ProbabilityTheory

namespace OMA14658

lemma map_aux {μ ν : Measure (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (h : μ.map f = ν.map f) : μ[f] = ν[f] ∧ Var[f; μ] = Var[f; ν] := by
  constructor
  · have h1 : ∫ x, x ∂(μ.map f) = ∫ p, f p ∂μ :=
      integral_map hf.aemeasurable aestronglyMeasurable_id
    have h2 : ∫ x, x ∂(ν.map f) = ∫ p, f p ∂ν :=
      integral_map hf.aemeasurable aestronglyMeasurable_id
    rw [← h1, ← h2, h]
  · rw [← variance_id_map hf.aemeasurable, ← variance_id_map hf.aemeasurable, h]

lemma var_comb (μ : Measure (ℝ × ℝ)) [IsGaussian μ] (c d : ℝ) :
    Var[fun p : ℝ × ℝ ↦ c * p.1 + d * p.2; μ] =
      c ^ 2 * Var[Prod.fst; μ] + 2 * (c * d * cov[Prod.fst, Prod.snd; μ])
        + d ^ 2 * Var[Prod.snd; μ] := by
  have h1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 μ :=
    IsGaussian.memLp_dual μ (ContinuousLinearMap.fst ℝ ℝ ℝ) 2 (by simp)
  have h2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 μ :=
    IsGaussian.memLp_dual μ (ContinuousLinearMap.snd ℝ ℝ ℝ) 2 (by simp)
  have h1' : MemLp (fun p : ℝ × ℝ ↦ c * p.1) 2 μ := h1.const_mul c
  have h2' : MemLp (fun p : ℝ × ℝ ↦ d * p.2) 2 μ := h2.const_mul d
  rw [variance_fun_add h1' h2', variance_const_mul, variance_const_mul,
    covariance_const_mul_left, covariance_const_mul_right]
  ring

lemma mean_comb (μ : Measure (ℝ × ℝ)) [IsGaussian μ] (c d : ℝ) :
    ∫ p : ℝ × ℝ, c * p.1 + d * p.2 ∂μ = c * μ[Prod.fst] + d * μ[Prod.snd] := by
  have h1 : Integrable (Prod.fst : ℝ × ℝ → ℝ) μ :=
    IsGaussian.integrable_dual μ (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have h2 : Integrable (Prod.snd : ℝ × ℝ → ℝ) μ :=
    IsGaussian.integrable_dual μ (ContinuousLinearMap.snd ℝ ℝ ℝ)
  rw [integral_add (h1.const_mul c) (h2.const_mul d), integral_const_mul, integral_const_mul]

lemma dual_eq (L : StrongDual ℝ (ℝ × ℝ)) :
    (L : ℝ × ℝ → ℝ) = fun p ↦ L (1, 0) * p.1 + L (0, 1) * p.2 := by
  funext p
  have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_smul]
  simp [mul_comm]

end OMA14658

theorem OMA.solution : type_of% @OMA.S_mo_14658.main := by
  intro μ ν _ _ a b ha hb hfst hsnd hcomb
  obtain ⟨m1, v1⟩ := OMA14658.map_aux measurable_fst hfst
  obtain ⟨m2, v2⟩ := OMA14658.map_aux measurable_snd hsnd
  obtain ⟨-, v3⟩ := OMA14658.map_aux (f := fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) (by fun_prop) hcomb
  rw [OMA14658.var_comb μ a b, OMA14658.var_comb ν a b, v1, v2] at v3
  have hcov : cov[Prod.fst, Prod.snd; μ] = cov[Prod.fst, Prod.snd; ν] := by
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    have : a * b * cov[Prod.fst, Prod.snd; μ] = a * b * cov[Prod.fst, Prod.snd; ν] := by
      linarith
    exact mul_left_cancel₀ hab this
  apply Measure.ext_of_charFunDual
  funext L
  have hm : μ[L] = ν[L] := by
    rw [OMA14658.dual_eq L, OMA14658.mean_comb μ, OMA14658.mean_comb ν, m1, m2]
  have hv : Var[L; μ] = Var[L; ν] := by
    rw [OMA14658.dual_eq L, OMA14658.var_comb μ, OMA14658.var_comb ν, v1, v2, hcov]
  rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq, hv, integral_complex_ofReal,
    integral_complex_ofReal, hm]
