import OMAStatements.S_mo_496970

open MeasureTheory Complex OMA.S_mo_496970

private lemma bdd (μ ν : ProbabilityMeasure ℝ) :
    BddAbove (Set.range fun t : ℝ =>
      ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|)) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨t, rfl⟩
  have := (norm_sub_le (charFun (μ : Measure ℝ) t) (charFun (ν : Measure ℝ) t)).trans
    (add_le_add (norm_charFun_le_one t) (norm_charFun_le_one t))
  rw [div_le_iff₀ (Real.exp_pos _)]
  nlinarith [Real.one_le_exp (show 0 ≤ 2 * |t| by positivity)]

private lemma le_sup (μ ν : ProbabilityMeasure ℝ) (t : ℝ) :
    ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) ≤
      fourierDist μ ν := le_ciSup (bdd μ ν) t

theorem OMA.solution : type_of% @OMA.S_mo_496970.main := by
  refine ⟨fun μ ν => Real.iSup_nonneg fun _ => by positivity, ?_, ?_, ?_, ?_⟩
  · intro μ ν
    constructor
    · intro h0
      have := μ.prop
      have := ν.prop
      refine Subtype.ext (Measure.ext_of_charFun (funext fun t => ?_))
      have h := le_sup μ ν t
      rw [h0, div_le_iff₀ (Real.exp_pos _), zero_mul] at h
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
    · rintro rfl
      simp [fourierDist]
  · intro μ ν
    simp [fourierDist, norm_sub_rev]
  · intro μ ν ξ
    refine ciSup_le fun t => le_trans ?_ (add_le_add (le_sup μ ν t) (le_sup ν ξ t))
    rw [← add_div]
    exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) (Real.exp_pos _).le
  · intro n C μ ν hn hC _ _ htb
    refine ciSup_le fun t => ?_
    rw [div_le_iff₀ (Real.exp_pos _)]
    have hbound := htb (fun z => Complex.exp (Complex.I * t * z)) (Real.exp (2 * |t|))
      (by fun_prop) fun z hz => by
      rw [Metric.mem_ball, dist_zero_right] at hz
      have := (Complex.abs_im_le_norm z).trans hz.le
      simpa [Complex.norm_exp] using (le_abs_self (-t * z.im)).trans
        (by rw [abs_mul, abs_neg]; nlinarith [abs_nonneg t, abs_nonneg z.im, abs_le.1 this])
    have hch : ∀ ρ : ProbabilityMeasure ℝ,
        ∫ x : ℝ, Complex.exp (Complex.I * t * x) ∂(ρ : Measure ℝ) = charFun (ρ : Measure ℝ) t :=
      fun ρ => by simp [charFun_apply_real, mul_comm, mul_left_comm]
    beta_reduce at hbound
    rwa [hch μ, hch ν] at hbound
