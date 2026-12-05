import OMAStatements.S_mo_496970

open OMA.S_mo_496970

namespace OMA.P_mo_496970

open MeasureTheory Complex

theorem term_le (μ ν : ProbabilityMeasure ℝ) (t : ℝ) :
    ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) ≤ 2 := by
  have h1 := norm_charFun_le_one (μ := (μ : Measure ℝ)) t
  have h2 := norm_charFun_le_one (μ := (ν : Measure ℝ)) t
  have h3 := norm_sub_le (charFun (μ : Measure ℝ) t) (charFun (ν : Measure ℝ) t)
  have h4 : 1 ≤ Real.exp (2 * |t|) := Real.one_le_exp (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem bdd (μ ν : ProbabilityMeasure ℝ) :
    BddAbove (Set.range fun t : ℝ =>
      ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|)) :=
  ⟨2, by rintro _ ⟨t, rfl⟩; exact term_le μ ν t⟩

theorem term_le_dist (μ ν : ProbabilityMeasure ℝ) (t : ℝ) :
    ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) ≤
      fourierDist μ ν :=
  le_ciSup (bdd μ ν) t

theorem nonneg (μ ν : ProbabilityMeasure ℝ) : 0 ≤ fourierDist μ ν :=
  Real.iSup_nonneg (fun t => by positivity)

theorem eq_zero_iff (μ ν : ProbabilityMeasure ℝ) : fourierDist μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h
    suffices hcf : charFun (μ : Measure ℝ) = charFun (ν : Measure ℝ) by
      have hm : (μ : Measure ℝ) = (ν : Measure ℝ) := Measure.ext_of_charFun hcf
      exact Subtype.ext hm
    funext t
    have h1 := term_le_dist μ ν t
    rw [h] at h1
    have h2 : 0 ≤ ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) := by
      positivity
    have h3 : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) = 0 :=
      le_antisymm h1 h2
    rw [div_eq_zero_iff] at h3
    rcases h3 with h3 | h3
    · exact sub_eq_zero.mp (norm_eq_zero.mp h3)
    · exact absurd h3 (Real.exp_pos _).ne'
  · rintro rfl
    simp [fourierDist]

theorem symm (μ ν : ProbabilityMeasure ℝ) : fourierDist μ ν = fourierDist ν μ := by
  unfold fourierDist
  congr 1
  funext t
  rw [norm_sub_rev]

theorem tri (μ ν ξ : ProbabilityMeasure ℝ) :
    fourierDist μ ξ ≤ fourierDist μ ν + fourierDist ν ξ := by
  apply ciSup_le
  intro t
  have h1 := term_le_dist μ ν t
  have h2 := term_le_dist ν ξ t
  have h3 := norm_sub_le_norm_sub_add_norm_sub (charFun (μ : Measure ℝ) t)
    (charFun (ν : Measure ℝ) t) (charFun (ξ : Measure ℝ) t)
  have h4 : ‖charFun (μ : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖ / Real.exp (2 * |t|) ≤
      (‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ +
        ‖charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖) / Real.exp (2 * |t|) :=
    div_le_div_of_nonneg_right h3 (Real.exp_pos _).le
  rw [add_div] at h4
  linarith

theorem last (ε : ℝ) (μ ν : ProbabilityMeasure ℝ) (h : TestBound ε μ ν) :
    fourierDist μ ν ≤ ε := by
  apply ciSup_le
  intro t
  have hb := h (fun z => cexp (t * z * I)) (Real.exp (2 * |t|)) (by fun_prop) (by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : ((t : ℂ) * z * I).re = -(t * z.im) := by simp
    rw [hre]
    have h1 : |z.im| ≤ ‖z‖ := abs_im_le_norm z
    have h2 : |t * z.im| = |t| * |z.im| := abs_mul _ _
    have h3 := neg_abs_le (t * z.im)
    have h4 : |t| * |z.im| ≤ |t| * 2 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
    linarith)
  rw [charFun_apply_real, charFun_apply_real, div_le_iff₀ (Real.exp_pos _)]
  exact hb

end OMA.P_mo_496970

theorem OMA.solution : type_of% @OMA.S_mo_496970.main := by
  refine ⟨OMA.P_mo_496970.nonneg, OMA.P_mo_496970.eq_zero_iff, OMA.P_mo_496970.symm,
    OMA.P_mo_496970.tri, ?_⟩
  intro n C μ ν _ _ _ _ h
  exact OMA.P_mo_496970.last _ μ ν h
