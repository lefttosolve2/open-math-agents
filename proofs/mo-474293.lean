import OMAStatements.S_mo_474293

open OMA.S_mo_474293 MeasureTheory
open scoped FourierTransform

lemma mo474293_int (d : ℕ) (s : ℝ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ((Real.exp (-‖y‖ ^ 2 + s * ‖y‖) : ℝ) : ℂ)) := by
  have hg : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      Complex.exp (-((1 / 2 : ℝ) : ℂ) * ‖y‖ ^ 2 + (0 : ℂ) * (inner ℝ (0 : EuclideanSpace ℝ (Fin d)) y : ℝ))) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simp) _ _
  have hg1 := hg.norm
  have hg' := hg1.const_mul (Real.exp (s ^ 2 / 2))
  refine hg'.mono' (by fun_prop) (Filter.Eventually.of_forall fun y => ?_)
  have h1 : ‖((Real.exp (-‖y‖ ^ 2 + s * ‖y‖) : ℝ) : ℂ)‖ = Real.exp (-‖y‖ ^ 2 + s * ‖y‖) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [h1]
  have h2 : ‖Complex.exp (-((1 / 2 : ℝ) : ℂ) * ‖y‖ ^ 2 +
      (0 : ℂ) * (inner ℝ (0 : EuclideanSpace ℝ (Fin d)) y : ℝ))‖ =
      Real.exp (-(1 / 2) * ‖y‖ ^ 2) := by
    rw [Complex.norm_exp]
    congr 1
    simp
    norm_cast
  show _ ≤ Real.exp (s ^ 2 / 2) * ‖Complex.exp (-((1 / 2 : ℝ) : ℂ) * ‖y‖ ^ 2 +
      (0 : ℂ) * (inner ℝ (0 : EuclideanSpace ℝ (Fin d)) y : ℝ))‖
  rw [h2, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (‖y‖ - s)]

lemma mo474293_core (d : ℕ) (hd : 0 < d) (r : ℝ) (hr : 0 ≤ r) :
    ENNReal.ofReal (Real.exp (r / 4)) ≤ cConst d r := by
  set s := Real.sqrt r with hs
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun y => ((Real.exp (-‖y‖ ^ 2 + s * ‖y‖) : ℝ) : ℂ)
  have hgi : Integrable g := mo474293_int d s
  have hgc : Continuous g := by fun_prop
  have hcong : ∀ x : EuclideanSpace ℝ (Fin d),
      (∫ y : EuclideanSpace ℝ (Fin d),
        Complex.exp (2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x y : ℝ) : ℂ)) * g y) =
        𝓕⁻ g x := by
    intro x
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul]
    congr 2
    rw [real_inner_comm]
    push_cast
    ring
  have hC : cConst d r = ∫⁻ x, ‖𝓕⁻ g x‖ₑ := by
    unfold cConst
    congr 1
    funext x
    rw [← hcong x]
  rw [hC]
  by_cases hlt : ∫⁻ x, ‖𝓕⁻ g x‖ₑ < ⊤
  swap
  · rw [not_lt, top_le_iff] at hlt
    rw [hlt]
    exact le_top
  have hc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by simp only [innerₗ_apply_apply]; exact continuous_inner) hgi
  have hneg : ∀ x, 𝓕⁻ g x = 𝓕 g (-x) := fun x => Real.fourierInv_eq_fourier_neg g x
  have hc' : Continuous (𝓕⁻ g) := by
    have : 𝓕⁻ g = fun x => 𝓕 g (-x) := funext hneg
    rw [this]
    exact hc.comp continuous_neg
  have hI : Integrable (𝓕⁻ g) := ⟨hc'.aestronglyMeasurable, hlt⟩
  have hF : Integrable (𝓕 g) := by
    have := hI.comp_neg
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp [hneg]
  have hinv := hgc.fourier_fourierInv_eq hgi hF
  let v : EuclideanSpace ℝ (Fin d) := (s / 2) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg r
  have hv : ‖v‖ = s / 2 := by
    simp [v, norm_smul, abs_of_nonneg hs0]
  have hgv : ‖g v‖ = Real.exp (r / 4) := by
    have : ‖g v‖ = Real.exp (-‖v‖ ^ 2 + s * ‖v‖) := by
      show ‖((Real.exp (-‖v‖ ^ 2 + s * ‖v‖) : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [this, hv]
    congr 1
    have h2 : s ^ 2 = r := Real.sq_sqrt hr
    nlinarith
  have hle : ‖g v‖ ≤ ∫ w, ‖𝓕⁻ g w‖ := by
    have h1 := congrFun hinv v
    rw [← h1]
    exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  rw [← hgv, ← ofReal_integral_norm_eq_lintegral_enorm hI]
  exact ENNReal.ofReal_le_ofReal hle

theorem OMA.solution : type_of% @OMA.S_mo_474293.main := by
  intro d hd
  refine ⟨fun r hr => mo474293_core d hd r hr, ?_⟩
  rintro ⟨C, hC⟩
  have h := le_trans (mo474293_core d hd (4 * ((C : ℝ) + 1)) (by positivity)) (hC _ (by positivity))
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff C.coe_nonneg] at h
  have h2 : 4 * ((C : ℝ) + 1) / 4 = (C : ℝ) + 1 := by ring
  rw [h2] at h
  have := Real.add_one_le_exp ((C : ℝ) + 1)
  linarith
