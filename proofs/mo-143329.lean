import OMAStatements.S_mo_143329

-- Problem: mo-143329 (statement written in this run, statements/mo-143329.lean)
-- Credit: @julianibarz

open MeasureTheory OMA.S_mo_143329

private lemma summable_exp_int_sq {c : ℝ} (hc : c < 0) :
    Summable (fun n : ℤ => Real.exp (c * (n : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (c * (n : ℝ) ^ 2)) := by
    apply Real.summable_exp_nat_mul_of_ge hc
    intro n
    cases n with
    | zero => simp
    | succ n =>
      have hn : (1 : ℝ) ≤ (n.succ : ℝ) := by exact_mod_cast Nat.succ_pos n
      simpa only [mul_one, ← pow_two] using
        mul_le_mul_of_nonneg_left hn (show (0 : ℝ) ≤ (n.succ : ℝ) by positivity)
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨by simpa only [Int.cast_natCast] using hnat,
     by simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat⟩

private lemma lintegral_discreteGaussian_sq_lt_top
    {s c : ℝ} (hc : c < (s ^ 2)⁻¹) :
    (∫⁻ x : ℤ, ENNReal.ofReal (Real.exp (c * (x : ℝ) ^ 2)) ∂discreteGaussian s) < ⊤ := by
  have hnorm : 0 ≤ discreteGaussianNorm s :=
    tsum_nonneg fun _ => Real.exp_nonneg _
  simp only [discreteGaussian, lintegral_sum_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul, discreteGaussianWeight]
  have hterm (x : ℤ) :
      ENNReal.ofReal (Real.exp (-(x : ℝ) ^ 2 / s ^ 2) / discreteGaussianNorm s) *
        ENNReal.ofReal (Real.exp (c * (x : ℝ) ^ 2)) =
      ENNReal.ofReal (Real.exp ((c - (s ^ 2)⁻¹) * (x : ℝ) ^ 2) / discreteGaussianNorm s) := by
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_nonneg _) hnorm)]
    congr 1
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    rw [div_eq_mul_inv]
    ring
  simp_rw [hterm]
  rw [lt_top_iff_ne_top]
  change (∑' x : ℤ, ((Real.exp ((c - (s ^ 2)⁻¹) * (x : ℝ) ^ 2) /
    discreteGaussianNorm s).toNNReal : ENNReal)) ≠ ⊤
  apply ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr
  have hsum := (summable_exp_int_sq (sub_neg.mpr hc)).div_const (discreteGaussianNorm s)
  refine hsum.congr fun x => ?_
  exact (Real.coe_toNNReal _ (div_nonneg (Real.exp_nonneg _) hnorm)).symm

theorem OMA.solution : type_of% @OMA.S_mo_143329.main := by
  intro s₁ s₂ hs₁ hs₂
  have h₁ : 0 < (s₁ ^ 2)⁻¹ := by positivity
  have h₂ : 0 < (s₂ ^ 2)⁻¹ := by positivity
  let t : ℝ := min (s₁ ^ 2)⁻¹ (s₂ ^ 2)⁻¹
  have ht : 0 < t := lt_min h₁ h₂
  refine ⟨t, ht, ?_⟩
  have hhalf : t / 2 < t := by linarith
  have hc₁ : t / 2 < (s₁ ^ 2)⁻¹ := hhalf.trans_le (min_le_left _ _)
  have hc₂ : t / 2 < (s₂ ^ 2)⁻¹ := hhalf.trans_le (min_le_right _ _)
  have : IsFiniteMeasure (discreteGaussian s₂) := by
    constructor
    simpa using (lintegral_discreteGaussian_sq_lt_top (s := s₂) h₂)
  let f : ℤ → ENNReal := fun x => ENNReal.ofReal (Real.exp (t / 2 * (x : ℝ) ^ 2))
  have hbound (p : ℤ × ℤ) :
      ENNReal.ofReal (Real.exp (t * |(p.1 : ℝ) * (p.2 : ℝ)|)) ≤ f p.1 * f p.2 := by
    dsimp only [f]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have habs : |(p.1 : ℝ) * (p.2 : ℝ)| ≤ ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / 2 := by
      apply abs_le.mpr
      constructor
      · nlinarith [sq_nonneg ((p.1 : ℝ) + (p.2 : ℝ))]
      · nlinarith [sq_nonneg ((p.1 : ℝ) - (p.2 : ℝ))]
    calc
      _ ≤ t * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left habs ht.le
      _ = _ := by ring
  have hf : Measurable f := Measurable.of_discrete
  refine (lintegral_mono hbound).trans_lt ?_
  rw [lintegral_prod_mul hf.aemeasurable hf.aemeasurable]
  exact ENNReal.mul_lt_top (lintegral_discreteGaussian_sq_lt_top hc₁)
    (lintegral_discreteGaussian_sq_lt_top hc₂)
