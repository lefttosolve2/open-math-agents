import OMAStatements.S_mo_159654

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

private lemma beta_support {α β : ℝ} :
    ∀ᵐ x ∂betaMeasure α β, x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [betaMeasure, ae_withDensity_iff]
  · filter_upwards with x hx
    by_contra! h
    have hx' : x ≤ 0 ∨ 1 ≤ x := by
      rcases le_or_gt x 0 with h₀ | h₀
      · exact Or.inl h₀
      · exact Or.inr (le_of_not_gt fun h₁ => h ⟨h₀, h₁⟩)
    rcases hx' with h | h
    · exact hx (betaPDF_eq_zero_of_nonpos h)
    · exact hx (betaPDF_eq_zero_of_one_le h)
  · exact (measurable_betaPDFReal α β).ennreal_ofReal

private lemma beta_moment {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    (∫ x, (1-x)^k ∂betaMeasure α β) = beta α (β + k) / beta α β := by
  have integraldensity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      (∫ x, (betaPDF a b x).toReal) = 1 := by
    let := isProbabilityMeasureBeta ha hb
    have h := integral_withDensity_eq_integral_toReal_smul
      (μ := (volume : Measure ℝ)) (f := betaPDF a b) (measurable_betaPDFReal a b).ennreal_ofReal
      (ae_of_all _ (fun x => ENNReal.ofReal_lt_top)) (fun _ => (1 : ℝ))
    change (∫ _ : ℝ, (1 : ℝ) ∂betaMeasure a b) = _ at h
    simpa using h.symm
  have hβk : 0 < β + (k : ℝ) := by positivity
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul
    (f := betaPDF α β) (measurable_betaPDFReal α β).ennreal_ofReal
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
  have hfactor : beta α (β + k) / beta α β =
      (beta α (β + k) / beta α β) * ∫ x, (betaPDF α (β + k) x).toReal := by
    rw [integraldensity hα hβk, mul_one]
  rw [hfactor, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Set.Ioo (0:ℝ) 1
  · have hx₁ : 0 < 1-x := sub_pos.mpr hx.2
    rw [betaPDF_of_pos_lt_one hx.1 hx.2, betaPDF_of_pos_lt_one hx.1 hx.2]
    have hp {b : ℝ} (hb : 0 < b) :
        0 ≤ 1 / beta α b * x ^ (α-1) * (1-x)^(b-1) :=
      mul_nonneg (mul_nonneg (by positivity [beta_pos hα hb])
        (Real.rpow_nonneg hx.1.le _)) (Real.rpow_nonneg hx₁.le _)
    rw [ENNReal.toReal_ofReal (hp hβ), ENNReal.toReal_ofReal (hp hβk), smul_eq_mul]
    rw [show β + (k : ℝ) - 1 = (β - 1) + k by ring, Real.rpow_add hx₁,
      Real.rpow_natCast]
    field_simp [(beta_pos hα hβ).ne', (beta_pos hα hβk).ne']
    <;> ring
  · have hx' : x ≤ 0 ∨ 1 ≤ x := by
      rcases le_or_gt x 0 with h₀ | h₀
      · exact Or.inl h₀
      · exact Or.inr (le_of_not_gt fun h₁ => hx ⟨h₀, h₁⟩)
    rcases hx' with h | h <;>
      simp [betaPDF_eq_zero_of_nonpos, betaPDF_eq_zero_of_one_le, h]

theorem OMA.solution : type_of% @OMA.S_mo_159654.main := by
  intro α β a hα hβ ha
  let μ := betaMeasure α β
  let : IsProbabilityMeasure μ := isProbabilityMeasureBeta hα hβ
  let z : ℝ := 1 / (a+1)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz' : z < 1 := by dsimp [z]; exact (div_lt_one (by positivity)).mpr (by linarith)
  let term (n : ℕ) (x : ℝ) := ((1-x)*z)^(n+1) / ((n : ℝ)+1)
  have term_bound (n : ℕ) : ∀ᵐ x ∂μ, ‖term n x‖ ≤ z^(n+1) := by
    filter_upwards [beta_support (α := α) (β := β)] with x hx
    have h : 0 ≤ (1-x)*z := mul_nonneg (by linarith [hx.2]) hz
    have h' : (1-x)*z ≤ z := mul_le_of_le_one_left hz (by linarith [hx.1])
    have hn : (1 : ℝ) ≤ (n : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg h _) (by positivity))]
    exact (div_le_self (pow_nonneg h _) hn).trans (pow_le_pow_left₀ h h' _)
  have term_int (n : ℕ) : Integrable (term n) μ :=
    (integrable_const (z^(n+1))).mono' (by
      apply Continuous.aestronglyMeasurable
      dsimp [term]
      fun_prop) (term_bound n)
  have sm : Summable fun n => ∫ x, ‖term n x‖ ∂μ := by
    refine ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hz hz')).of_nonneg_of_le ?_ ?_
    · intro n
      exact integral_nonneg fun _ => norm_nonneg _
    · intro n
      simpa using integral_mono_ae (term_int n).norm (integrable_const (z^(n+1))) (term_bound n)
  have he : (fun x => Real.log (x+a)) =ᵐ[μ]
      fun x => Real.log (a+1) - ∑' n, term n x := by
    filter_upwards [beta_support (α := α) (β := β)] with x hx
    have h : 0 ≤ (1-x)*z := mul_nonneg (by linarith [hx.2]) hz
    have hh : |(1-x)*z| < 1 := by
      rw [abs_of_nonneg h]
      exact (mul_le_of_le_one_left hz (by linarith [hx.1])).trans_lt hz'
    have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one hh).tsum_eq
    have hsum : (∑' n, term n x) = -Real.log (1 - (1-x)*z) := by
      simpa only [term, Nat.cast_add, Nat.cast_one] using hlog
    have hc : 0 < x+a := by linarith [hx.1]
    have hd : 0 < a+1 := by positivity
    have hval : 1 - (1-x)*z = (x+a)/(a+1) := by dsimp [z]; field_simp; ring
    rw [hsum, hval, Real.log_div hc.ne' hd.ne']
    ring
  have logInt : Integrable (fun x => Real.log (x+a)) μ := by
    apply (integrable_const (|Real.log a| + |Real.log (a+1)|)).mono'
    · exact (Real.measurable_log.comp (measurable_id.add_const a)).aestronglyMeasurable
    · filter_upwards [beta_support (α := α) (β := β)] with x hx
      rw [Real.norm_eq_abs, abs_le]
      have h₁ := Real.log_le_log ha (by linarith [hx.1] : a ≤ x+a)
      have h₂ := Real.log_le_log (by linarith [hx.1] : 0 < x+a)
        (by linarith [hx.2] : x+a ≤ a+1)
      constructor <;> linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log a),
        le_abs_self (Real.log (a+1)), abs_nonneg (Real.log (a+1))]
  have hseries : Integrable (fun x => ∑' n, term n x) μ := by
    apply ((integrable_const (Real.log (a+1))).sub logInt).congr
    filter_upwards [he] with x hx
    change Real.log (a+1) - Real.log (x+a) = _
    change Real.log (x+a) = Real.log (a+1) - ∑' n, term n x at hx
    linarith
  rw [integral_congr_ae he, integral_sub (integrable_const _) hseries,
    ← integral_tsum_of_summable_integral_norm term_int sm]
  simp only [integral_const, probReal_univ, one_smul]
  congr 1
  apply tsum_congr
  intro n
  have hterm : term n = fun x => (z^(n+1) / ((n : ℝ) + 1)) * (1-x)^(n+1) := by
    funext x
    dsimp [term]
    rw [mul_pow]
    ring
  rw [hterm, integral_const_mul, beta_moment hα hβ (n+1)]
  push_cast
  dsimp [z]
  ring
