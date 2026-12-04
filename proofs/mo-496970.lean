import OMAStatements.S_mo_496970

open MeasureTheory Set OMA.S_mo_496970

theorem OMA.solution : type_of% @OMA.S_mo_496970.main := by
  let D (μ ν : ProbabilityMeasure ℝ) (t : ℝ) :=
    ‖charFun (μ : Measure ℝ) t-charFun (ν : Measure ℝ) t‖ / Real.exp (2*|t|)
  have hn (μ ν : ProbabilityMeasure ℝ) (t : ℝ) : 0 ≤ D μ ν t := by dsimp [D]; positivity
  have hb (μ ν : ProbabilityMeasure ℝ) : BddAbove (range (D μ ν)) := by
    refine ⟨2,?_⟩
    rintro _ ⟨t,rfl⟩
    dsimp [D]
    have he : 1 ≤ Real.exp (2*|t|) := Real.one_le_exp (by positivity)
    have h := (norm_sub_le (charFun (μ : Measure ℝ) t) (charFun (ν : Measure ℝ) t)).trans
      (add_le_add (norm_charFun_le_one t) (norm_charFun_le_one t))
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
  have hle (μ ν : ProbabilityMeasure ℝ) (t : ℝ) : D μ ν t ≤ fourierDist μ ν := le_ciSup (hb μ ν) t
  have hsup (μ ν : ProbabilityMeasure ℝ) (b : ℝ) (h : ∀ t, D μ ν t ≤ b) : fourierDist μ ν ≤ b :=
    ciSup_le h
  refine ⟨fun μ ν => (hn μ ν 0).trans (hle μ ν 0),?_,?_,?_,?_⟩
  · intro μ ν
    constructor
    · intro h
      apply ProbabilityMeasure.toMeasure_injective
      apply Measure.ext_of_charFun
      funext t
      have hz : D μ ν t = 0 := le_antisymm (h ▸ hle μ ν t) (hn μ ν t)
      have hf := (div_eq_zero_iff.mp hz).resolve_right (Real.exp_ne_zero _)
      exact sub_eq_zero.mp (norm_eq_zero.mp hf)
    · rintro rfl
      apply le_antisymm
      · apply hsup
        intro t
        simp [D]
      · exact (hn μ μ 0).trans (hle μ μ 0)
  · intro μ ν
    have h : D μ ν = D ν μ := by
      funext t
      dsimp [D]
      rw [norm_sub_rev]
    change (⨆ t, D μ ν t) = ⨆ t, D ν μ t
    rw [h]
  · intro μ ν ξ
    apply hsup
    intro t
    refine le_trans ?_ (add_le_add (hle μ ν t) (hle ν ξ t))
    dsimp [D]
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  · intro n C μ ν hN hC hμ hν h
    apply hsup
    intro t
    let f (z : ℂ) := Complex.exp ((t : ℂ)*z*Complex.I)
    have hf : DifferentiableOn ℂ f (Metric.ball 0 2) := by
      dsimp [f]
      fun_prop
    have hball : ∀ z ∈ Metric.ball (0 : ℂ) 2, ‖f z‖ ≤ Real.exp (2*|t|) := by
      intro z hz
      rw [Metric.mem_ball,dist_zero_right] at hz
      dsimp [f]
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,zero_mul,add_zero,zero_add,mul_one,zero_sub]
      have him := (Complex.abs_im_le_norm z).trans hz.le
      calc
        -(t*z.im) ≤ |t*z.im| := neg_le_abs _
        _ = |t| * |z.im| := abs_mul _ _
        _ ≤ |t| * 2 := mul_le_mul_of_nonneg_left him (abs_nonneg t)
        _ = 2 * |t| := mul_comm _ _
    have hh := h f _ hf hball
    change ‖(∫ x : ℝ, Complex.exp ((t:ℂ)*(x:ℂ)*Complex.I) ∂(μ : Measure ℝ)) -
        ∫ x : ℝ, Complex.exp ((t:ℂ)*(x:ℂ)*Complex.I) ∂(ν : Measure ℝ)‖ ≤ _ at hh
    rw [← charFun_apply_real,← charFun_apply_real] at hh
    exact (div_le_iff₀ (Real.exp_pos _)).mpr hh
