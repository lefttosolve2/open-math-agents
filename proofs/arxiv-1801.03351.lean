import OMAStatements.S_arxiv_1801_03351
import Mathlib

open OMA.S_arxiv_1801_03351
open MeasureTheory ProbabilityTheory

namespace OMA.P_arxiv_1801_03351

lemma int_x_exp (v : NNReal) (s : ℝ) :
    ∫ x, x * Real.exp (s * x) ∂(gaussianReal 0 v) = v * s * Real.exp (v * s ^ 2 / 2) := by
  have h := deriv_mgf (X := id) (μ := gaussianReal 0 v) (t := s) (by simp)
  rw [mgf_id_gaussianReal] at h
  simp only [id] at h
  rw [← h]
  have hf : (fun t : ℝ => Real.exp (0 * t + v * t ^ 2 / 2)) = fun t => Real.exp (v * t ^ 2 / 2) := by
    funext t; ring_nf
  rw [hf]
  have hd : HasDerivAt (fun t : ℝ => Real.exp (v * t ^ 2 / 2))
      (Real.exp (v * s ^ 2 / 2) * (v * (2 * s ^ (2 - 1)) / 2)) s :=
    (((hasDerivAt_pow 2 s).const_mul (v : ℝ)).div_const 2).exp
  rw [hd.deriv]; ring_nf

lemma int_exp (v : NNReal) (s : ℝ) :
    ∫ x, Real.exp (s * x) ∂(gaussianReal 0 v) = Real.exp (v * s ^ 2 / 2) := by
  have := mgf_id_gaussianReal (μ := 0) (v := v)
  have h2 := congrFun this s
  simp only [mgf, id] at h2
  rw [h2]; ring_nf

lemma int_affine_exp (v : NNReal) (a b c d s : ℝ) :
    ∫ x, (a + b * x + c * Real.exp (s * x) + d * (x * Real.exp (s * x))) ∂(gaussianReal 0 v)
      = a + c * Real.exp (v * s ^ 2 / 2) + d * (v * s * Real.exp (v * s ^ 2 / 2)) := by
  have i1 : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl
  have i2 : Integrable (fun x : ℝ => Real.exp (s * x)) (gaussianReal 0 v) :=
    integrable_exp_mul_gaussianReal s
  have i3 : Integrable (fun x : ℝ => x * Real.exp (s * x)) (gaussianReal 0 v) := by
    have := integrable_pow_mul_exp_of_mem_interior_integrableExpSet (X := id)
      (μ := gaussianReal 0 v) (v := s) (by simp) 1
    simpa using this
  have j1 : Integrable (fun x : ℝ => a + b * x + c * Real.exp (s * x)) (gaussianReal 0 v) :=
    ((integrable_const a).add (i1.const_mul b)).add (i2.const_mul c)
  have j2 : Integrable (fun x : ℝ => a + b * x) (gaussianReal 0 v) :=
    (integrable_const a).add (i1.const_mul b)
  rw [integral_add j1 (i3.const_mul d), integral_add j2 (i2.const_mul c),
    integral_add (integrable_const a) (i1.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul, int_exp, int_x_exp]
  have : ∫ x, x ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal
  rw [this]; simp

end OMA.P_arxiv_1801_03351

open OMA.P_arxiv_1801_03351 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1801_03351.main := by
  intro Ω _ P _ B M μ ρ σ T hM hσ hρ hμρ hT hlaw S₀ S₁RV S₁AK
  have hB : AEMeasurable B P := aemeasurable_of_map_neZero (by rw [hlaw]; infer_instance)
  have hv : ((T.toNNReal : NNReal) : ℝ) = T := Real.coe_toNNReal T hT.le
  have hd : μ - ρ ≠ 0 := by linarith
  have hT0 : T ≠ 0 := hT.ne'
  -- transfer
  have key : ∀ a b c d : ℝ,
      ∫ ω, (a + b * B ω + c * Real.exp (σ * B ω) + d * (B ω * Real.exp (σ * B ω))) ∂P
        = a + c * Real.exp (T * σ ^ 2 / 2) + d * (T * σ * Real.exp (T * σ ^ 2 / 2)) := by
    intro a b c d
    have hc : Continuous (fun x : ℝ =>
        a + b * x + c * Real.exp (σ * x) + d * (x * Real.exp (σ * x))) := by fun_prop
    have := integral_map (μ := P) hB hc.aestronglyMeasurable
    rw [hlaw, int_affine_exp, hv] at this
    exact this.symm
  have hE : Real.exp ((μ - σ ^ 2 / 2) * T) * Real.exp (T * σ ^ 2 / 2) = Real.exp (μ * T) := by
    rw [← Real.exp_add]; ring_nf
  have hRV : ∫ ω, S₀ ω + S₁RV ω ∂P = M * (σ ^ 2 / (4 * (μ - ρ)) * Real.exp (ρ * T) +
      (1 + σ ^ 2 / (4 * (μ - ρ))) * Real.exp (μ * T)) := by
    have hf : (fun ω => S₀ ω + S₁RV ω) = fun ω =>
        (M * (σ ^ 2 * T / 2) / (2 * (μ - ρ) * T) * Real.exp (ρ * T)) +
        (-(M * σ) / (2 * (μ - ρ) * T) * Real.exp (ρ * T)) * B ω +
        (M * (1 - σ ^ 2 * T / 2 / (2 * (μ - ρ) * T)) * Real.exp ((μ - σ ^ 2 / 2) * T)) *
          Real.exp (σ * B ω) +
        (M * σ / (2 * (μ - ρ) * T) * Real.exp ((μ - σ ^ 2 / 2) * T)) *
          (B ω * Real.exp (σ * B ω)) := by
      funext ω
      simp only [S₀, S₁RV, Real.exp_add]
      field_simp
      ring
    rw [hf, key, ← hE]
    field_simp
    ring
  have hAK : ∫ ω, S₀ ω + S₁AK ω ∂P = M * (σ ^ 2 / (4 * (μ - ρ)) * Real.exp (ρ * T) +
      (1 - σ ^ 2 / (4 * (μ - ρ))) * Real.exp (μ * T)) := by
    have hf : (fun ω => S₀ ω + S₁AK ω) = fun ω =>
        (M * (σ ^ 2 * T / 2) / (2 * (μ - ρ) * T) * Real.exp (ρ * T)) +
        (-(M * σ) / (2 * (μ - ρ) * T) * Real.exp (ρ * T)) * B ω +
        (M * (1 - (σ ^ 2 * T + σ ^ 2 * T / 2) / (2 * (μ - ρ) * T)) *
          Real.exp ((μ - σ ^ 2 / 2) * T)) * Real.exp (σ * B ω) +
        (M * σ / (2 * (μ - ρ) * T) * Real.exp ((μ - σ ^ 2 / 2) * T)) *
          (B ω * Real.exp (σ * B ω)) := by
      funext ω
      simp only [S₀, S₁AK, Real.exp_add]
      field_simp
      ring
    rw [hf, key, ← hE]
    field_simp
    ring
  have hk : 0 < σ ^ 2 / (4 * (μ - ρ)) := by
    have : 0 < μ - ρ := by linarith
    positivity
  have he : Real.exp (ρ * T) < Real.exp (μ * T) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hμρ hT)
  have h1 := mul_pos (mul_pos hM hk) (sub_pos.mpr he)
  have h2 := mul_pos (mul_pos hM hk) (Real.exp_pos (ρ * T))
  refine ⟨hRV, hAK, ?_, ?_⟩
  · rw [hAK]; nlinarith
  · rw [hRV]; nlinarith
