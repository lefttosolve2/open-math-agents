import OMAStatements.S_arxiv_1801_03351
import Mathlib

/-!
For `B ~ N(0, T)`: `E B = 0`, `E e^{σB} = e^{Tσ²/2}` (the Gaussian MGF) and
`E[B e^{σB}] = Tσ e^{Tσ²/2}` (the derivative of the MGF). Both wealth expressions are affine
combinations of `1, B, e^{σB}, B e^{σB}`, and `e^{(μ-σ²/2)T} e^{Tσ²/2} = e^{μT}`; the two
inequalities reduce to `e^{ρT} < e^{μT}`.
-/

open MeasureTheory ProbabilityTheory

private lemma gauss_facts (T σ : ℝ) (hT : 0 < T) :
    let γ := gaussianReal 0 T.toNNReal
    Integrable (fun x : ℝ => x) γ ∧ Integrable (fun x : ℝ => Real.exp (σ * x)) γ ∧
    Integrable (fun x : ℝ => x * Real.exp (σ * x)) γ ∧
    ∫ x, x ∂γ = 0 ∧ ∫ x, Real.exp (σ * x) ∂γ = Real.exp (T * σ ^ 2 / 2) ∧
    ∫ x, x * Real.exp (σ * x) ∂γ = T * σ * Real.exp (T * σ ^ 2 / 2) := by
  intro γ
  have hTT : ((T.toNNReal : NNReal) : ℝ) = T := Real.coe_toNNReal _ hT.le
  have hint : ∀ v : ℝ, v ∈ interior (integrableExpSet (fun x : ℝ => x) γ) := by simp [γ]
  refine ⟨integrable_of_mem_interior_integrableExpSet (hint 0), ?_, ?_, ?_, ?_, ?_⟩
  · exact integrable_exp_mul_gaussianReal σ
  · simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet (hint σ) 1
  · simp [γ]
  · have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := T.toNNReal)) σ
    rw [hTT] at this
    simp only [mgf] at this
    rw [this]; ring_nf
  · have h := deriv_mgf (hint σ)
    rw [mgf_fun_id_gaussianReal] at h
    rw [← h, hTT]
    have h2 : HasDerivAt (fun t : ℝ => 0 * t + T * t ^ 2 / 2) (T * σ) σ := by
      have h := ((hasDerivAt_pow 2 σ).const_mul T).div_const 2
      have e : (fun t : ℝ => 0 * t + T * t ^ 2 / 2) = fun t => T * t ^ 2 / 2 := by
        funext t; ring
      rw [e]; exact h.congr_deriv (by push_cast; ring)
    have hd := h2.exp
    rw [hd.deriv]; ring_nf

private lemma int4 (γ : Measure ℝ) [IsProbabilityMeasure γ] (A0 A1 A2 A3 σ : ℝ)
    (h1 : Integrable (fun x : ℝ => x) γ) (h2 : Integrable (fun x : ℝ => Real.exp (σ * x)) γ)
    (h3 : Integrable (fun x : ℝ => x * Real.exp (σ * x)) γ) :
    ∫ x, A0 + A1 * x + A2 * Real.exp (σ * x) + A3 * (x * Real.exp (σ * x)) ∂γ =
      A0 + A1 * ∫ x, x ∂γ + A2 * ∫ x, Real.exp (σ * x) ∂γ + A3 * ∫ x, x * Real.exp (σ * x) ∂γ := by
  rw [integral_add, integral_add, integral_add, integral_const, integral_const_mul,
    integral_const_mul, integral_const_mul]
  · simp
  all_goals first
    | exact integrable_const _
    | exact h1.const_mul _
    | exact h2.const_mul _
    | exact h3.const_mul _
    | exact (integrable_const _).add (h1.const_mul _)
    | exact ((integrable_const _).add (h1.const_mul _)).add (h2.const_mul _)

private theorem fin_thm :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B_T : Ω → ℝ)
      (M μ ρ σ T : ℝ), 0 < M → 0 < σ → 0 < ρ → ρ < μ → 0 < T →
      P.map B_T = gaussianReal 0 T.toNNReal →
      let S₀ : Ω → ℝ := fun ω =>
        M * (σ ^ 2 * T / 2 - σ * B_T ω) / (2 * (μ - ρ) * T) * Real.exp (ρ * T)
      let S₁RV : Ω → ℝ := fun ω =>
        M * (1 + (σ * B_T ω - σ ^ 2 * T / 2) / (2 * (μ - ρ) * T)) *
          Real.exp ((μ - σ ^ 2 / 2) * T + σ * B_T ω)
      let S₁AK : Ω → ℝ := fun ω =>
        M * (1 + (σ * B_T ω - σ ^ 2 * T - σ ^ 2 * T / 2) / (2 * (μ - ρ) * T)) *
          Real.exp ((μ - σ ^ 2 / 2) * T + σ * B_T ω)
      (∫ ω, S₀ ω + S₁RV ω ∂P = M * (σ ^ 2 / (4 * (μ - ρ)) * Real.exp (ρ * T) +
          (1 + σ ^ 2 / (4 * (μ - ρ))) * Real.exp (μ * T))) ∧
      (∫ ω, S₀ ω + S₁AK ω ∂P = M * (σ ^ 2 / (4 * (μ - ρ)) * Real.exp (ρ * T) +
          (1 - σ ^ 2 / (4 * (μ - ρ))) * Real.exp (μ * T))) ∧
      ∫ ω, S₀ ω + S₁AK ω ∂P < M * Real.exp (μ * T) ∧
      M * Real.exp (μ * T) < ∫ ω, S₀ ω + S₁RV ω ∂P := by
  intro Ω _ P _ B M μ ρ σ T hM hσ hρ hρμ hT hmap S₀ S₁RV S₁AK
  obtain ⟨h1, h2, h3, E1, E2, E3⟩ := gauss_facts T σ hT
  set γ := gaussianReal 0 T.toNNReal
  have hB : AEMeasurable B P := aemeasurable_of_map_neZero (by rw [hmap]; infer_instance)
  have hμρ : 0 < μ - ρ := by linarith
  have hD : (2 * (μ - ρ) * T) ≠ 0 := by positivity
  set K := Real.exp ((μ - σ ^ 2 / 2) * T) with hKdef
  have hKE : K * Real.exp (T * σ ^ 2 / 2) = Real.exp (μ * T) := by
    rw [← Real.exp_add]; congr 1; ring
  have transfer : ∀ c : ℝ, ∫ ω, S₀ ω + (M * (1 + (σ * B ω - σ ^ 2 * T / 2 - c) / (2 * (μ - ρ) * T)) *
      Real.exp ((μ - σ ^ 2 / 2) * T + σ * B ω)) ∂P =
      M * (σ ^ 2 * T / 2) / (2 * (μ - ρ) * T) * Real.exp (ρ * T) +
        (-(M * σ / (2 * (μ - ρ) * T) * Real.exp (ρ * T))) * 0 +
        (M * K * (1 - (σ ^ 2 * T / 2 + c) / (2 * (μ - ρ) * T))) * Real.exp (T * σ ^ 2 / 2) +
        (M * K * σ / (2 * (μ - ρ) * T)) * (T * σ * Real.exp (T * σ ^ 2 / 2)) := by
    intro c
    have hfun : ∀ x : ℝ, M * (σ ^ 2 * T / 2 - σ * x) / (2 * (μ - ρ) * T) * Real.exp (ρ * T) +
        M * (1 + (σ * x - σ ^ 2 * T / 2 - c) / (2 * (μ - ρ) * T)) *
          Real.exp ((μ - σ ^ 2 / 2) * T + σ * x) =
        M * (σ ^ 2 * T / 2) / (2 * (μ - ρ) * T) * Real.exp (ρ * T) +
          (-(M * σ / (2 * (μ - ρ) * T) * Real.exp (ρ * T))) * x +
          (M * K * (1 - (σ ^ 2 * T / 2 + c) / (2 * (μ - ρ) * T))) * Real.exp (σ * x) +
          (M * K * σ / (2 * (μ - ρ) * T)) * (x * Real.exp (σ * x)) := by
      intro x
      rw [Real.exp_add, ← hKdef]
      field_simp
      ring
    have hcont : Continuous (fun x : ℝ => M * (σ ^ 2 * T / 2 - σ * x) / (2 * (μ - ρ) * T) *
        Real.exp (ρ * T) + M * (1 + (σ * x - σ ^ 2 * T / 2 - c) / (2 * (μ - ρ) * T)) *
          Real.exp ((μ - σ ^ 2 / 2) * T + σ * x)) := by fun_prop
    have := integral_map hB hcont.aestronglyMeasurable
    rw [hmap] at this
    simp only [S₀]
    rw [← this]
    simp_rw [hfun]
    rw [int4 γ _ _ _ _ σ h1 h2 h3, E1, E2, E3]
  have eRV : ∫ ω, S₀ ω + S₁RV ω ∂P = M * (σ ^ 2 / (4 * (μ - ρ)) * Real.exp (ρ * T) +
          (1 + σ ^ 2 / (4 * (μ - ρ))) * Real.exp (μ * T)) := by
    have := transfer 0
    simp only [sub_zero, add_zero] at this
    simp only [S₁RV]
    rw [this, ← hKE]
    field_simp
    ring
  have eAK : ∫ ω, S₀ ω + S₁AK ω ∂P = M * (σ ^ 2 / (4 * (μ - ρ)) * Real.exp (ρ * T) +
          (1 - σ ^ 2 / (4 * (μ - ρ))) * Real.exp (μ * T)) := by
    have := transfer (σ ^ 2 * T)
    have e : ∀ ω, S₁AK ω = M * (1 + (σ * B ω - σ ^ 2 * T / 2 - σ ^ 2 * T) / (2 * (μ - ρ) * T)) *
        Real.exp ((μ - σ ^ 2 / 2) * T + σ * B ω) := by
      intro ω; simp only [S₁AK]; ring_nf
    simp_rw [e]
    rw [this, ← hKE]
    field_simp
    ring
  have hexp : Real.exp (ρ * T) < Real.exp (μ * T) := Real.exp_lt_exp.2 (by nlinarith)
  have hc : 0 < σ ^ 2 / (4 * (μ - ρ)) := by
    have : 0 < μ - ρ := by linarith
    positivity
  refine ⟨eRV, eAK, ?_, ?_⟩
  · rw [eAK]; nlinarith [mul_pos (mul_pos hM hc) (sub_pos.2 hexp)]
  · rw [eRV]; nlinarith [mul_pos (mul_pos hM hc) (Real.exp_pos (ρ * T)),
      mul_pos (mul_pos hM hc) (Real.exp_pos (μ * T))]

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_03351.main := by
  exact fin_thm
