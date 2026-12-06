import OMAStatements.S_mo_272122

/-!
# Disproof of boundedness for the logarithmic potential fractional integral

For `1 < p < q` and `μ = 1 + 1 / q - 1 / p`, testing the logarithmic potential against
`f = Set.indicator (Set.Icc 0 R) (fun _ => 1)` on `x ∈ Set.Icc (2 * R) (3 * R)` yields
`‖logPotential μ f‖_{L^q} / ‖f‖_{L^p} ≥ 3^(-μ) * Real.log R`, which diverges as `R → ∞`.
-/

namespace OMA.P_mo_272122

open MeasureTheory
open scoped NNReal ENNReal

private lemma eLpNorm_Icc_const {a b c r : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (hr : 0 < r) :
    eLpNorm (Set.indicator (Set.Icc a b) (fun _ => c)) (ENNReal.ofReal r) volume =
      ENNReal.ofReal (c * (b - a) ^ (1 / r)) := by
  have hr0 : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hr
  have hr_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr_top, ENNReal.toReal_ofReal hr.le]
  have hfun : (fun x => ‖Set.indicator (Set.Icc a b) (fun _ => c) x‖ₑ ^ r) =
      Set.indicator (Set.Icc a b) (fun _ => ENNReal.ofReal (c ^ r)) := by
    ext x
    by_cases hx : x ∈ Set.Icc a b
    · simp [hx, Real.enorm_eq_ofReal hc, ENNReal.ofReal_rpow_of_nonneg hc hr.le]
    · simp [hx, ENNReal.zero_rpow_of_pos hr]
  rw [hfun, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc r)]
  rw [ENNReal.ofReal_rpow_of_nonneg
    (mul_nonneg (Real.rpow_nonneg hc r) (sub_nonneg.mpr hab)) (by positivity)]
  congr 1
  rw [Real.mul_rpow (Real.rpow_nonneg hc r) (sub_nonneg.mpr hab), ← Real.rpow_mul hc]
  have hrr : r * (1 / r) = 1 := mul_one_div_cancel hr.ne'
  rw [hrr, Real.rpow_one]

end OMA.P_mo_272122

open MeasureTheory
open scoped NNReal ENNReal
open OMA.S_mo_272122 OMA.P_mo_272122

/-- For every `1 < p < q`, the logarithmic potential of order `1 + 1 / q - 1 / p`
fails to map `L^p(ℝ)` boundedly into `L^q(ℝ)`. -/
theorem OMA.solution : type_of% @OMA.S_mo_272122.main := by
  intro p q hp hpq ⟨C, hC⟩
  let μ : ℝ := 1 + 1 / q - 1 / p
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hμ_pos : 0 < μ := by
    dsimp [μ]
    have hp_inv : 1 / p < 1 := (div_lt_one hp0).mpr hp
    have hq_inv : 0 < 1 / q := div_pos one_pos hq0
    linarith
  let R : ℝ := max 2 (Real.exp ((C : ℝ) * (3 : ℝ) ^ μ + 1))
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hR_log_big : (C : ℝ) * (3 : ℝ) ^ μ + 1 ≤ Real.log R := by
    have hle : Real.exp ((C : ℝ) * (3 : ℝ) ^ μ + 1) ≤ R := le_max_right _ _
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hle
  have hlogR_pos : 0 < Real.log R := by
    have h2 : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR2
    exact lt_of_lt_of_le (Real.log_pos (by norm_num)) h2
  let f : ℝ → ℝ := Set.indicator (Set.Icc 0 R) (fun _ => 1)
  have hf_meas : AEStronglyMeasurable f volume :=
    (stronglyMeasurable_const.indicator measurableSet_Icc).aestronglyMeasurable
  have hf_norm : eLpNorm f (ENNReal.ofReal p) volume = ENNReal.ofReal (R ^ (1 / p)) := by
    simpa [f] using eLpNorm_Icc_const hR_pos.le zero_le_one hp0
  have hf_mem : MemLp f (ENNReal.ofReal p) volume :=
    ⟨hf_meas, by rw [hf_norm]; exact ENNReal.ofReal_lt_top⟩
  let c_lo : ℝ := Real.log R / (3 * R) ^ μ
  have h3R_pos : 0 < (3 * R) ^ μ := Real.rpow_pos_of_pos (by linarith) μ
  have hc_lo_pos : 0 < c_lo := div_pos hlogR_pos h3R_pos
  have hpt : ∀ x ∈ Set.Icc (2 * R) (3 * R), c_lo * R ≤ logPotential μ f x := by
    intro x hx
    have hIcc_meas : MeasurableSet (Set.Icc (0 : ℝ) R) := measurableSet_Icc
    have hint_lo : Integrable (Set.indicator (Set.Icc 0 R) (fun _ => c_lo)) volume :=
      (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator hIcc_meas
    have hcont : ContinuousOn (fun y : ℝ => Real.log |y - x| / |y - x| ^ μ) (Set.Icc 0 R) := by
      have hne : ∀ y ∈ Set.Icc (0 : ℝ) R, |y - x| ≠ 0 := by
        intro y hy
        have hyx : R ≤ x - y := by linarith [hy.2, hx.1]
        have hpos : 0 < |y - x| := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        exact hpos.ne'
      have hsub : ContinuousOn (fun y : ℝ => |y - x|) (Set.Icc 0 R) :=
        ((continuous_id.sub continuous_const).abs).continuousOn
      refine ContinuousOn.div (hsub.log hne) ?_ ?_
      · exact hsub.rpow_const (fun y hy => Or.inl (hne y hy))
      · intro y hy
        have hyx : R ≤ x - y := by linarith [hy.2, hx.1]
        have hpos : 0 < |y - x| := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        exact (Real.rpow_pos_of_pos hpos μ).ne'
    have hint_pot : Integrable (fun y => f y * Real.log |y - x| / |y - x| ^ μ) volume := by
      have heq : (fun y => f y * Real.log |y - x| / |y - x| ^ μ) =
          Set.indicator (Set.Icc 0 R) (fun y => Real.log |y - x| / |y - x| ^ μ) := by
        ext y
        by_cases hy : y ∈ Set.Icc (0 : ℝ) R <;> simp [f, hy]
      rw [heq, integrable_indicator_iff hIcc_meas]
      exact hcont.integrableOn_Icc
    have hle_pt : ∀ y : ℝ, Set.indicator (Set.Icc 0 R) (fun _ => c_lo) y ≤
        f y * Real.log |y - x| / |y - x| ^ μ := by
      intro y
      by_cases hy : y ∈ Set.Icc (0 : ℝ) R
      · simp only [Set.indicator_of_mem hy, f, one_mul]
        have hlo : R ≤ |y - x| := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith [hy.2, hx.1])]
          linarith [hy.2, hx.1]
        have hhi : |y - x| ≤ 3 * R := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith [hy.2, hx.1])]
          linarith [hy.1, hx.2]
        have hlog : Real.log R ≤ Real.log |y - x| := Real.log_le_log hR_pos hlo
        have hpow_le : |y - x| ^ μ ≤ (3 * R) ^ μ := Real.rpow_le_rpow (abs_nonneg _) hhi hμ_pos.le
        have hpow_pos : 0 < |y - x| ^ μ := Real.rpow_pos_of_pos (by linarith) μ
        exact div_le_div₀ (le_trans hlogR_pos.le hlog) hlog hpow_pos hpow_le
      · simp [f, hy]
    have hmono := integral_mono hint_lo hint_pot hle_pt
    have hval : ∫ y, Set.indicator (Set.Icc 0 R) (fun _ => c_lo) y ∂volume = c_lo * R := by
      rw [integral_indicator hIcc_meas, setIntegral_const, Measure.real_def, Real.volume_Icc,
        sub_zero, ENNReal.toReal_ofReal hR_pos.le, smul_eq_mul, mul_comm]
    have hlog_eq : logPotential μ f x = ∫ y, f y * Real.log |y - x| / |y - x| ^ μ := rfl
    linarith [hmono, hval, hlog_eq]
  let L : ℝ := c_lo * R
  have hL_pos : 0 < L := mul_pos hc_lo_pos hR_pos
  have hq0' : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq0
  have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hset_le : ∫⁻ _x in Set.Icc (2 * R) (3 * R), (ENNReal.ofReal L) ^ q ∂volume ≤
      ∫⁻ x, ‖logPotential μ f x‖ₑ ^ q ∂volume := by
    refine le_trans (setLIntegral_mono' measurableSet_Icc fun x hx => ?_)
      (MeasureTheory.setLIntegral_le_lintegral _ _)
    have hxL : L ≤ logPotential μ f x := hpt x hx
    have hx_nonneg : 0 ≤ logPotential μ f x := le_trans hL_pos.le hxL
    have hen : ENNReal.ofReal L ≤ ‖logPotential μ f x‖ₑ := by
      rw [Real.enorm_eq_ofReal hx_nonneg]
      exact ENNReal.ofReal_le_ofReal hxL
    exact ENNReal.rpow_le_rpow hen hq0.le
  rw [setLIntegral_const, Real.volume_Icc, show 3 * R - 2 * R = R by ring] at hset_le
  have hlow_q : ENNReal.ofReal (L * R ^ (1 / q)) ≤
      eLpNorm (logPotential μ f) (ENNReal.ofReal q) volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0' hq_top, ENNReal.toReal_ofReal hq0.le]
    have hrpow := ENNReal.rpow_le_rpow hset_le (by positivity : (0 : ℝ) ≤ 1 / q)
    refine le_trans (le_of_eq ?_) hrpow
    rw [ENNReal.ofReal_rpow_of_nonneg hL_pos.le hq0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hL_pos.le q),
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hL_pos.le q) hR_pos.le) (by positivity)]
    congr 1
    rw [Real.mul_rpow (Real.rpow_nonneg hL_pos.le q) hR_pos.le, ← Real.rpow_mul hL_pos.le]
    have hqq : q * (1 / q) = 1 := mul_one_div_cancel hq0.ne'
    rw [hqq, Real.rpow_one]
  have hbound := hlow_q.trans (hC f hf_mem)
  rw [hf_norm] at hbound
  have hC_rhs : (C : ℝ≥0∞) * ENNReal.ofReal (R ^ (1 / p)) =
      ENNReal.ofReal ((C : ℝ) * R ^ (1 / p)) := by
    rw [ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul (C.coe_nonneg)]
  rw [hC_rhs] at hbound
  have hreal : L * R ^ (1 / q) ≤ (C : ℝ) * R ^ (1 / p) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg (Real.rpow_nonneg hR_pos.le _))).mp hbound
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ μ := Real.rpow_pos_of_pos (by norm_num) μ
  have hR_pow_p : 0 < R ^ (1 / p) := Real.rpow_pos_of_pos hR_pos _
  have hsimp : L * R ^ (1 / q) = (Real.log R / (3 : ℝ) ^ μ) * R ^ (1 / p) := by
    dsimp [L, c_lo]
    rw [Real.mul_rpow (by norm_num) hR_pos.le]
    have hexp : R * R ^ (1 / q) / R ^ μ = R ^ (1 / p) := by
      have h1 : R ^ (1 : ℝ) * R ^ (1 / q) = R ^ (1 + 1 / q) := (Real.rpow_add hR_pos 1 (1 / q)).symm
      rw [Real.rpow_one] at h1
      rw [h1, div_eq_mul_inv, ← Real.rpow_neg hR_pos.le, ← Real.rpow_add hR_pos (1 + 1 / q) (-μ)]
      congr 1
      dsimp [μ]
      ring
    calc
      Real.log R / ((3 : ℝ) ^ μ * R ^ μ) * R * R ^ (1 / q)
          = (Real.log R / (3 : ℝ) ^ μ) * (R * R ^ (1 / q) / R ^ μ) := by ring
      _ = (Real.log R / (3 : ℝ) ^ μ) * R ^ (1 / p) := by rw [hexp]
  rw [hsimp] at hreal
  have hdiv : Real.log R / (3 : ℝ) ^ μ ≤ (C : ℝ) := le_of_mul_le_mul_right hreal hR_pow_p
  have hmul : Real.log R ≤ (C : ℝ) * (3 : ℝ) ^ μ := (div_le_iff₀ h3_pos).mp hdiv
  linarith
