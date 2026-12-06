import OMAStatements.S_mo_433348

open MeasureTheory Filter Topology Complex ProbabilityTheory
open scoped NNReal ENNReal

open OMA.S_mo_433348

/-- scaled symmetric Poisson difference -/
private noncomputable def P (n : ℕ) : Measure ℝ :=
  ((poissonMeasure (((n : ℝ≥0) + 1) / 2)).map (Nat.cast : ℕ → ℝ)).map
      (fun x => (1 / Real.sqrt ((n : ℝ) + 1)) * x) ∗
  ((poissonMeasure (((n : ℝ≥0) + 1) / 2)).map (Nat.cast : ℕ → ℝ)).map
      (fun x => (-(1 / Real.sqrt ((n : ℝ) + 1))) * x)

private instance (n : ℕ) : IsProbabilityMeasure (P n) := by
  unfold P
  have : IsProbabilityMeasure (poissonMeasure (((n : ℝ≥0) + 1) / 2)) := inferInstance
  have h1 : IsProbabilityMeasure ((poissonMeasure (((n : ℝ≥0) + 1) / 2)).map (Nat.cast : ℕ → ℝ)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have h2 : ∀ c : ℝ, IsProbabilityMeasure
      (((poissonMeasure (((n : ℝ≥0) + 1) / 2)).map (Nat.cast : ℕ → ℝ)).map (fun x => c * x)) :=
    fun c => Measure.isProbabilityMeasure_map (by fun_prop)
  have := h2 (1 / Real.sqrt ((n : ℝ) + 1))
  have := h2 (-(1 / Real.sqrt ((n : ℝ) + 1)))
  infer_instance

private lemma charFun_P (n : ℕ) (z : ℝ) :
    charFun (P n) z = cexp (((n : ℝ) + 1) * (Real.cos (z / Real.sqrt ((n : ℝ) + 1)) - 1) : ℝ) := by
  unfold P
  rw [charFun_conv, charFun_map_mul, charFun_map_mul,
    charFun_map_cast_poissonMeasure, charFun_map_cast_poissonMeasure, ← Complex.exp_add]
  congr 1
  have hc : Complex.cos ((z / Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) =
      (cexp (((z / Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * I) +
        cexp (-(((z / Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * I))) / 2 := by
    rw [Complex.cos]; ring_nf
  have h1 : (1 / Real.sqrt ((n : ℝ) + 1)) * z = z / Real.sqrt ((n : ℝ) + 1) := by ring
  have h2 : (-(1 / Real.sqrt ((n : ℝ) + 1))) * z = -(z / Real.sqrt ((n : ℝ) + 1)) := by ring
  rw [h1, h2]
  push_cast
  have hc' := hc
  push_cast at hc'
  have : (((n : ℂ) + 1) / 2 * (cexp (↑z / ↑√((n:ℝ) + 1) * I) - 1) +
      ((n : ℂ) + 1) / 2 * (cexp (↑(-(z / √((n:ℝ) + 1))) * I) - 1)) =
      ((n : ℂ) + 1) * (Complex.cos (↑z / ↑√((n:ℝ) + 1)) - 1) := by
    rw [hc']
    push_cast
    rw [neg_mul]
    ring
  convert this using 2 <;> simp

private lemma isCP_P (n : ℕ) : IsCompoundPoisson (P n) := by
  set s : ℝ := 1 / Real.sqrt ((n : ℝ) + 1) with hs
  refine ⟨(n : ℝ≥0) + 1, (2⁻¹ : ℝ≥0∞) • (Measure.dirac s + Measure.dirac (-s)), ?_, ?_⟩
  · constructor
    simp [Measure.smul_apply]
    exact ENNReal.inv_two_add_inv_two
  · intro z
    rw [charFun_P]
    have hint : ∀ a : ℝ, Integrable (fun x : ℝ => cexp (z * x * I) - 1) (Measure.dirac a) :=
      fun a => integrable_dirac (by simp)
    rw [integral_smul_measure, integral_add_measure (hint s) (hint (-s)), integral_dirac,
      integral_dirac]
    congr 1
    have hc : Complex.cos ((z * s : ℝ) : ℂ) =
        (cexp (((z * s : ℝ) : ℂ) * I) + cexp (-(((z * s : ℝ) : ℂ) * I))) / 2 := by
      rw [Complex.cos]; ring_nf
    have hzs : z / Real.sqrt ((n : ℝ) + 1) = z * s := by rw [hs]; ring
    rw [hzs]
    push_cast at hc ⊢
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    rw [hc]
    ring_nf
    simp only [Complex.real_smul]
    push_cast
    ring

private lemma tendsto_real (z : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (Real.cos (z / Real.sqrt ((n : ℝ) + 1)) - 1)) atTop
      (𝓝 (-(z ^ 2 / 2))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => 5 / 96 * z ^ 4 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (5 / 96 * z ^ 4)
    simpa [div_eq_mul_inv] using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop ⌈z ^ 2⌉₊] with n hn
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt hN.le
  have hz2 : z ^ 2 ≤ (n : ℝ) + 1 := by
    have := Nat.le_ceil (z ^ 2)
    have h2 : ((⌈z ^ 2⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set x := z / Real.sqrt ((n : ℝ) + 1) with hx
  have hx2 : x ^ 2 = z ^ 2 / ((n : ℝ) + 1) := by rw [hx, div_pow, hsq]
  have hxle : |x| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one, hx2, div_le_one hN]; exact hz2
  have hb := Real.cos_bound hxle
  have h4 : |x| ^ 4 = z ^ 4 / ((n : ℝ) + 1) ^ 2 := by
    have : |x| ^ 4 = (x ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]
    rw [this, hx2, div_pow]; ring
  rw [h4] at hb
  have key : ((n : ℝ) + 1) * (Real.cos x - 1) - -(z ^ 2 / 2) =
      ((n : ℝ) + 1) * (Real.cos x - (1 - x ^ 2 / 2)) := by
    rw [hx2]; field_simp; ring
  rw [Real.norm_eq_abs, key, abs_mul, abs_of_pos hN]
  calc ((n : ℝ) + 1) * |Real.cos x - (1 - x ^ 2 / 2)|
      ≤ ((n : ℝ) + 1) * (z ^ 4 / ((n : ℝ) + 1) ^ 2 * (5 / 96)) :=
        mul_le_mul_of_nonneg_left hb hN.le
    _ = 5 / 96 * z ^ 4 / ((n : ℝ) + 1) := by field_simp

private lemma not_cp_gaussian : ¬ IsCompoundPoisson (gaussianReal 0 1) := by
  rintro ⟨lam, η, hη, h⟩
  set z : ℝ := 2 * ((lam : ℝ) + 1) with hz
  have h1 := h z
  rw [charFun_gaussianReal] at h1
  have hbound : ‖∫ x, (cexp (z * x * I) - 1) ∂η‖ ≤ 2 := by
    have := norm_integral_le_of_norm_le_const (μ := η) (C := 2)
      (f := fun x : ℝ => cexp (z * x * I) - 1)
      (Eventually.of_forall fun x => by
        calc ‖cexp (z * x * I) - 1‖ ≤ ‖cexp (z * x * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by
            rw [show (z : ℂ) * x * I = ((z * x : ℝ) : ℂ) * I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]; norm_num)
    simpa using this
  have hre : -2 ≤ (∫ x, (cexp (z * x * I) - 1) ∂η).re := by
    have := Complex.abs_re_le_norm (∫ x, (cexp (z * x * I) - 1) ∂η)
    have h2 := neg_abs_le (∫ x, (cexp (z * x * I) - 1) ∂η).re
    linarith
  have e : ((z : ℂ) * ((0 : ℝ) : ℂ) * I - (((1 : ℝ≥0) : ℝ) : ℂ) * (z : ℂ) ^ 2 / 2) =
      ((-(z ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [e] at h1
  have h3 := congrArg (fun w => ‖w‖) h1
  simp only [Complex.norm_exp, Complex.ofReal_re, Complex.re_ofReal_mul] at h3
  have h4 := Real.exp_injective h3
  have h5 : (lam : ℝ) * (∫ x, (cexp (z * x * I) - 1) ∂η).re ≥ (lam : ℝ) * (-2) := mul_le_mul_of_nonneg_left hre lam.2
  have h6 : (0 : ℝ) ≤ lam := lam.2
  rw [hz] at h4
  nlinarith [sq_nonneg ((lam : ℝ))]

private noncomputable def PM (n : ℕ) : ProbabilityMeasure ℝ := ⟨P n, inferInstance⟩

private noncomputable def GM : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩

theorem OMA.solution : type_of% @OMA.S_mo_433348.main := by
  refine ⟨PM, GM, fun n => isCP_P n, ?_, not_cp_gaussian⟩
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro z
  have h1 : ∀ n, ((PM n : ProbabilityMeasure ℝ) : Measure ℝ) = P n := fun n => rfl
  have h2 : ((GM : ProbabilityMeasure ℝ) : Measure ℝ) = gaussianReal 0 1 := rfl
  simp_rw [h1, h2, charFun_P, charFun_gaussianReal]
  have e : ((z : ℂ) * ((0 : ℝ) : ℂ) * I - (((1 : ℝ≥0) : ℝ) : ℂ) * (z : ℂ) ^ 2 / 2) =
      ((-(z ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  exact (Complex.continuous_exp.tendsto _).comp (Complex.continuous_ofReal.tendsto _
    |>.comp (tendsto_real z))
