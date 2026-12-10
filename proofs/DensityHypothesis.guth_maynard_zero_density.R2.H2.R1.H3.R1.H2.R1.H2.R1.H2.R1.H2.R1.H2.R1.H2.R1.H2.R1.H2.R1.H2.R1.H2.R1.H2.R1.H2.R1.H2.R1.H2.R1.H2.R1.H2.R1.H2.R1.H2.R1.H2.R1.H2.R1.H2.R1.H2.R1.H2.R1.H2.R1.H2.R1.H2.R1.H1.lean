import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Layer 27 (`H1`): Leibniz Differentiation Under the Dual Mode Integral & Mode-Sum Reorganization

Proves `OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1` (`0 sorryAx`) using the globally continuous cutoff logarithm
`L(u) = Real.log (max u (1/4))` (which agrees identically with `Real.log u` on `[1/2, 5/2]`),
`intervalIntegral.integral_finsetSum`, `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`,
and `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous`.
-/

open Complex Finset MeasureTheory
open scoped BigOperators

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N I σ c w L F₀ F₁ G G'
  have hCont_w : Continuous w := by
    dsimp only [w]
    fun_prop
  have hCont_L : Continuous L := by
    dsimp only [L]
    exact Continuous.log (continuous_id.max continuous_const) (fun u => by positivity)
  have hContF₀ : Continuous F₀ := by
    dsimp only [F₀]
    refine (((continuous_const.mul (Complex.continuous_ofReal.comp hCont_w)).mul ?_).mul ?_)
    · exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul hCont_L)).mul continuous_const)
    · refine continuous_finsetSum I (fun k _ => ?_)
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  have hContF₁ : Continuous F₁ := by
    dsimp only [F₁]
    exact (hContF₀.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul hCont_L))).mul continuous_const
  have hLogEq : ∀ u ∈ Set.uIcc (1 / 2 : ℝ) (5 / 2 : ℝ), L u = Real.log u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2)] at hu
    dsimp only [L]
    rw [max_eq_left (by linarith [hu.1])]
  have hGEqReg : ∀ τ : ℝ,
      G τ = ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        F₀ u * Complex.exp (((σ * τ * L u : ℝ) : ℂ) * Complex.I) := by
    intro τ
    dsimp only [G]
    rw [Finset.mul_sum]
    have hEach : ∀ k ∈ I,
        ((N : ℝ) : ℂ) *
          (∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
            ((w u : ℝ) : ℂ) *
              Complex.exp ((((σ * τ + c) * Real.log u -
                2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I)) =
        ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          ((N : ℝ) : ℂ) * (((w u : ℝ) : ℂ) *
            Complex.exp ((((σ * τ + c) * L u -
              2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I)) := by
      intro k _hk
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      rw [hLogEq u hu]
    rw [Finset.sum_congr rfl hEach]
    have hIntEach : ∀ k ∈ I,
        IntervalIntegrable (fun u : ℝ =>
          ((N : ℝ) : ℂ) * (((w u : ℝ) : ℂ) *
            Complex.exp ((((σ * τ + c) * L u -
              2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I)))
          volume (1 / 2 : ℝ) (5 / 2 : ℝ) := by
      intro k _hk
      refine (continuous_const.mul ((Complex.continuous_ofReal.comp hCont_w).mul ?_)).intervalIntegrable
        (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ)
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          ((continuous_const.mul hCont_L).sub (continuous_const.mul continuous_id))).mul
          continuous_const)
    rw [← intervalIntegral.integral_finsetSum hIntEach]
    refine intervalIntegral.integral_congr (fun u _hu => ?_)
    dsimp only [F₀]
    calc ∑ k ∈ I,
          ((N : ℝ) : ℂ) * (((w u : ℝ) : ℂ) *
            Complex.exp ((((σ * τ + c) * L u -
              2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I))
        = ∑ k ∈ I,
            (((N : ℝ) : ℂ) * ((w u : ℝ) : ℂ) *
              Complex.exp (((c * L u : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((-2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((σ * τ * L u : ℝ) : ℂ) * Complex.I) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          have hExp :
              Complex.exp ((((σ * τ + c) * L u -
                2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I) =
              Complex.exp (((c * L u : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((-2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((σ * τ * L u : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 1
            push_cast
            ring
          rw [hExp]
          ring
      _ = (((N : ℝ) : ℂ) * ((w u : ℝ) : ℂ) *
            Complex.exp (((c * L u : ℝ) : ℂ) * Complex.I) *
            ∑ k ∈ I, Complex.exp (((-2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((σ * τ * L u : ℝ) : ℂ) * Complex.I) := by
          rw [Finset.mul_sum, Finset.sum_mul]
  have hGEq : ∀ τ : ℝ,
      G τ = ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        F₀ u * Complex.exp (((σ * τ * Real.log u : ℝ) : ℂ) * Complex.I) := by
    intro τ
    rw [hGEqReg τ]
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [hLogEq u hu]
  have hG'EqReg : ∀ τ : ℝ,
      G' τ = ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        F₁ u * Complex.exp (((σ * τ * L u : ℝ) : ℂ) * Complex.I) := by
    intro τ
    dsimp only [G']
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [hLogEq u hu]
  let Φ : ℝ → ℝ → ℂ := fun τ u =>
    F₀ u * Complex.exp (((σ * τ * L u : ℝ) : ℂ) * Complex.I)
  let Φ' : ℝ → ℝ → ℂ := fun τ u =>
    F₁ u * Complex.exp (((σ * τ * L u : ℝ) : ℂ) * Complex.I)
  have hContPhi : ∀ τ : ℝ, Continuous (Φ τ) := by
    intro τ
    dsimp only [Φ]
    exact hContF₀.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul hCont_L)).mul continuous_const))
  have hContPhi' : ∀ τ : ℝ, Continuous (Φ' τ) := by
    intro τ
    dsimp only [Φ']
    exact hContF₁.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul hCont_L)).mul continuous_const))
  have hDeriv : ∀ τ₀ : ℝ, HasDerivAt G (G' τ₀) τ₀ := by
    intro τ₀
    have hFunG : G = fun τ => ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), Φ τ u := funext hGEqReg
    rw [hFunG, hG'EqReg τ₀]
    have hLeib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := (1 / 2 : ℝ)) (b := (5 / 2 : ℝ))
      (bound := fun u => ‖F₁ u‖) (F := Φ) (F' := Φ') (x₀ := τ₀) (s := Set.univ)
      Filter.univ_mem
      (Filter.Eventually.of_forall (fun τ => (hContPhi τ).aestronglyMeasurable))
      ((hContPhi τ₀).intervalIntegrable (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ))
      (hContPhi' τ₀).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun u _hu τ _hτ => by
        dsimp only [Φ']
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]))
      ((Continuous.norm hContF₁).intervalIntegrable (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ))
      (Filter.Eventually.of_forall (fun u _hu τ _hτ => by
        have hOfReal : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) τ :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_id' τ)
        have hPhase : HasDerivAt (fun x : ℝ => (((σ * x * L u : ℝ) : ℂ) * Complex.I))
            (((σ * L u : ℝ) : ℂ) * Complex.I) τ := by
          have h1 : HasDerivAt (fun x : ℝ => (((σ * L u : ℝ) : ℂ) * Complex.I) * (x : ℂ))
              ((((σ * L u : ℝ) : ℂ) * Complex.I) * (1 : ℂ)) τ :=
            hOfReal.const_mul (((σ * L u : ℝ) : ℂ) * Complex.I)
          refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun x => ?_))).congr_deriv (by ring)
          dsimp only
          push_cast
          ring
        exact (hPhase.cexp.const_mul (F₀ u)).congr_deriv (by dsimp only [Φ', F₁]; ring)))).2
    exact hLeib
  have hContG' : Continuous G' := by
    have hFunG' : G' = fun τ => ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), Φ' τ u := funext hG'EqReg
    rw [hFunG']
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (f := Φ') (a₀ := (1 / 2 : ℝ)) ?_ continuous_const
    dsimp only [Function.uncurry, Φ']
    exact (hContF₁.comp continuous_snd).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (((continuous_const.mul continuous_fst).mul (hCont_L.comp continuous_snd)))).mul
          continuous_const))
  exact ⟨hContF₀, hContF₁, hGEq, hDeriv, hContG'⟩
