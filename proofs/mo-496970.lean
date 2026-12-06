import OMAStatements.S_mo_496970
namespace OMA.Aux_mo496970
open MeasureTheory Complex OMA.S_mo_496970

lemma term_le (μ ν : ProbabilityMeasure ℝ) (t : ℝ) :
    ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) ≤ 2 := by
  have h1 : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ ≤ 2 := by
    calc _ ≤ ‖charFun (μ : Measure ℝ) t‖ + ‖charFun (ν : Measure ℝ) t‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_charFun_le_one _) (norm_charFun_le_one _)
      _ = 2 := by norm_num
  have h2 : 1 ≤ Real.exp (2 * |t|) := Real.one_le_exp (by positivity)
  calc _ ≤ ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ := div_le_self (norm_nonneg _) h2
    _ ≤ 2 := h1

lemma bdd (μ ν : ProbabilityMeasure ℝ) :
    BddAbove (Set.range fun t : ℝ =>
      ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|)) :=
  ⟨2, by rintro _ ⟨t, rfl⟩; exact term_le μ ν t⟩

lemma term_le_dist (μ ν : ProbabilityMeasure ℝ) (t : ℝ) :
    ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) ≤ fourierDist μ ν :=
  le_ciSup (f := fun t : ℝ => ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|)) (bdd μ ν) t

lemma nonneg (μ ν : ProbabilityMeasure ℝ) : 0 ≤ fourierDist μ ν :=
  Real.iSup_nonneg fun t => by positivity

lemma symm' (μ ν : ProbabilityMeasure ℝ) : fourierDist μ ν = fourierDist ν μ := by
  unfold fourierDist
  congr 1; ext t
  rw [norm_sub_rev]

lemma tri (μ ν ξ : ProbabilityMeasure ℝ) : fourierDist μ ξ ≤ fourierDist μ ν + fourierDist ν ξ := by
  apply ciSup_le
  intro t
  have h : ‖charFun (μ : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖ ≤
      ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ +
      ‖charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖ := by
    calc _ = ‖(charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t) +
          (charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  have hp : 0 < Real.exp (2 * |t|) := Real.exp_pos _
  calc _ ≤ (‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ +
      ‖charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖) / Real.exp (2 * |t|) :=
        div_le_div_of_nonneg_right h hp.le
    _ = _ := add_div _ _ _
    _ ≤ _ := add_le_add (term_le_dist μ ν t) (term_le_dist ν ξ t)

lemma zero_iff (μ ν : ProbabilityMeasure ℝ) : fourierDist μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h
    have hc : ∀ t, charFun (μ : Measure ℝ) t = charFun (ν : Measure ℝ) t := by
      intro t
      have h1 := term_le_dist μ ν t
      rw [h] at h1
      have hp : 0 < Real.exp (2 * |t|) := Real.exp_pos _
      have h2 : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ ≤ 0 := by
        have := (div_le_iff₀ hp).1 h1
        simpa using this
      have h3 := norm_le_zero_iff.1 h2
      exact sub_eq_zero.1 h3
    haveI i1 : IsProbabilityMeasure (μ : Measure ℝ) := μ.prop
    haveI i2 : IsProbabilityMeasure (ν : Measure ℝ) := ν.prop
    apply Subtype.ext
    exact Measure.ext_of_charFun (μ := (μ : Measure ℝ)) (ν := (ν : Measure ℝ)) (funext hc)
  · rintro rfl
    simp [fourierDist]

lemma last (n : ℕ) (C : ℝ) (μ ν : ProbabilityMeasure ℝ) (hn : 0 < n) (hC : 0 ≤ C)
    (hTB : TestBound (C / n) μ ν) : fourierDist μ ν ≤ C / n := by
  apply ciSup_le
  intro t
  have hp : 0 < Real.exp (2 * |t|) := Real.exp_pos _
  have hd : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (Complex.I * t * z)) (Metric.ball 0 2) := by
    apply Differentiable.differentiableOn
    fun_prop
  have hb : ∀ z ∈ Metric.ball (0 : ℂ) 2, ‖Complex.exp (Complex.I * t * z)‖ ≤ Real.exp (2 * |t|) := by
    intro z hz
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have hz2 : ‖z‖ < 2 := by simpa using hz
    have : (Complex.I * t * z).re = -(t * z.im) := by simp
    rw [this]
    have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    calc -(t * z.im) ≤ |t * z.im| := neg_le_abs _
      _ = |t| * |z.im| := abs_mul _ _
      _ ≤ |t| * 2 := by gcongr; linarith
      _ = 2 * |t| := by ring
  have := hTB _ _ hd hb
  have e : ∀ (κ : Measure ℝ) [IsFiniteMeasure κ], ∫ x : ℝ, Complex.exp (Complex.I * t * (x : ℂ)) ∂κ = charFun κ t := by
    intro κ _
    rw [charFun_apply_real]
    congr 1; ext x; congr 1; ring
  rw [e (μ : Measure ℝ), e (ν : Measure ℝ)] at this
  rw [div_le_iff₀ hp]
  linarith

end OMA.Aux_mo496970

theorem OMA.solution : type_of% @OMA.S_mo_496970.main := by
  refine ⟨OMA.Aux_mo496970.nonneg, OMA.Aux_mo496970.zero_iff, OMA.Aux_mo496970.symm',
    OMA.Aux_mo496970.tri, ?_⟩
  intro n C μ ν hn hC _ _ hTB
  exact OMA.Aux_mo496970.last n C μ ν hn hC hTB
