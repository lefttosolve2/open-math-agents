import OMAStatements.S_mo_272122

open MeasureTheory Set OMA.S_mo_272122
open scoped NNReal ENNReal

namespace OMA.S_mo_272122_Proof

private lemma eLpNorm_indicator_Icc {R p : ℝ} (hR : 0 < R) (hp : 0 < p) :
    eLpNorm (Set.indicator (Icc (0 : ℝ) R) (fun _ => (1 : ℝ))) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (R ^ (1 / p)) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hp)
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_indicator_const measurableSet_Icc hp0 hptop]
  simp only [enorm_one, one_mul, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (le_of_lt hp)]
  rw [← ENNReal.ofReal_rpow_of_pos hR]

private lemma memLp_indicator_Icc {R p : ℝ} (hR : 0 < R) (hp : 0 < p) :
    MemLp (Set.indicator (Icc (0 : ℝ) R) (fun _ => (1 : ℝ))) (ENNReal.ofReal p) volume := by
  refine ⟨(aestronglyMeasurable_const.indicator measurableSet_Icc), ?_⟩
  rw [eLpNorm_indicator_Icc hR hp]
  exact ENNReal.ofReal_lt_top

private lemma logPotential_lower_bound {μ R x : ℝ} (hμ0 : 0 < μ) (hR : 2 ≤ R)
    (hx : x ∈ Icc (2 * R) (3 * R)) :
    (3 : ℝ) ^ (-μ) * R ^ (1 - μ) * Real.log R ≤
      logPotential μ (Set.indicator (Icc (0 : ℝ) R) (fun _ => (1 : ℝ))) x := by
  have hR_pos : 0 < R := by linarith
  have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith)
  unfold logPotential
  have hind : (fun y : ℝ => Set.indicator (Icc (0 : ℝ) R) (fun _ => (1 : ℝ)) y *
      Real.log |y - x| / |y - x| ^ μ) =
      Set.indicator (Icc (0 : ℝ) R) (fun y : ℝ => Real.log |y - x| / |y - x| ^ μ) := by
    ext y
    by_cases hy : y ∈ Icc (0 : ℝ) R <;> simp [hy]
  rw [hind, integral_indicator measurableSet_Icc]
  set c : ℝ := Real.log R / (3 * R) ^ μ
  have hcont : ContinuousOn (fun y : ℝ => Real.log |y - x| / |y - x| ^ μ) (Icc (0 : ℝ) R) := by
    have hne : ∀ y ∈ Icc (0 : ℝ) R, |y - x| ≠ 0 := by
      intro y hy
      have : x - y ≥ R := by linarith [hy.2, hx.1]
      exact ne_of_gt (lt_of_lt_of_le hR_pos (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact this))
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ContinuousOn.log (continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn hne
    · exact ContinuousOn.rpow_const
        (continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn
        (fun y hy => Or.inl (hne y hy))
    · intro y hy
      exact ne_of_gt (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm (hne y hy))) μ)
  have hint : IntegrableOn (fun y : ℝ => Real.log |y - x| / |y - x| ^ μ) (Icc (0 : ℝ) R) volume :=
    hcont.integrableOn_Icc
  have hpt : ∀ y ∈ Icc (0 : ℝ) R, c ≤ Real.log |y - x| / |y - x| ^ μ := by
    intro y hy
    have hxy_lo : R ≤ |y - x| := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hy.2, hx.1])]
      linarith [hy.2, hx.1]
    have hxy_hi : |y - x| ≤ 3 * R := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hy.2, hx.1])]
      linarith [hy.1, hx.2]
    have hxy_pos : 0 < |y - x| := lt_of_lt_of_le hR_pos hxy_lo
    have hlog_le : Real.log R ≤ Real.log |y - x| := Real.log_le_log hR_pos hxy_lo
    have hrpow_le : |y - x| ^ μ ≤ (3 * R) ^ μ :=
      Real.rpow_le_rpow (le_of_lt hxy_pos) hxy_hi (le_of_lt hμ0)
    have hrpow_pos : 0 < |y - x| ^ μ := Real.rpow_pos_of_pos hxy_pos μ
    have h3rpow_pos : 0 < (3 * R) ^ μ := Real.rpow_pos_of_pos (by positivity) μ
    calc c = Real.log R / (3 * R) ^ μ := rfl
      _ ≤ Real.log |y - x| / (3 * R) ^ μ :=
          div_le_div_of_nonneg_right hlog_le (le_of_lt h3rpow_pos)
      _ ≤ Real.log |y - x| / |y - x| ^ μ :=
          div_le_div_of_nonneg_left (le_trans (le_of_lt hlogR_pos) hlog_le) hrpow_pos hrpow_le
  have hmono : (∫ _ in Icc (0 : ℝ) R, c) ≤
      ∫ y in Icc (0 : ℝ) R, Real.log |y - x| / |y - x| ^ μ :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) hint measurableSet_Icc hpt
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (le_of_lt hR_pos)] at hmono
  have hsimp : R * c = (3 : ℝ) ^ (-μ) * R ^ (1 - μ) * Real.log R := by
    unfold c
    rw [Real.mul_rpow (by norm_num) (le_of_lt hR_pos), Real.rpow_neg (by norm_num),
        Real.rpow_sub hR_pos, Real.rpow_one]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) μ),
      ne_of_gt (Real.rpow_pos_of_pos hR_pos μ)]
  linarith

private lemma main_proof : ∀ p q : ℝ, 1 < p → p < q →
    ¬ ∃ C : ℝ≥0, ∀ f : ℝ → ℝ, MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (logPotential (1 + 1 / q - 1 / p) f) (ENNReal.ofReal q) volume ≤
        (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := by
  intro p q hp hpq ⟨C, hC⟩
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  set μ : ℝ := 1 + 1 / q - 1 / p
  have hμ0 : 0 < μ := by
    have h1 : 1 / p < 1 := (div_lt_one hp0).mpr hp
    have h2 : 0 < 1 / q := div_pos one_pos hq0
    linarith
  set R : ℝ := max 2 (Real.exp ((3 : ℝ) ^ μ * ((C : ℝ) + 1)))
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hlogR : (3 : ℝ) ^ μ * ((C : ℝ) + 1) ≤ Real.log R := by
    rw [← Real.log_exp ((3 : ℝ) ^ μ * ((C : ℝ) + 1))]
    exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  let f : ℝ → ℝ := Set.indicator (Icc (0 : ℝ) R) (fun _ => (1 : ℝ))
  have hf_mem : MemLp f (ENNReal.ofReal p) volume := memLp_indicator_Icc hR_pos hp0
  have hbound := hC f hf_mem
  rw [eLpNorm_indicator_Icc hR_pos hp0] at hbound
  set M : ℝ := (3 : ℝ) ^ (-μ) * R ^ (1 - μ) * Real.log R
  have hM_pos : 0 < M := by
    have h1 : 0 < (3 : ℝ) ^ (-μ) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : 0 < R ^ (1 - μ) := Real.rpow_pos_of_pos hR_pos _
    have h3 : 0 < Real.log R := Real.log_pos (by linarith)
    exact mul_pos (mul_pos h1 h2) h3
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hq0)
  have hq_netop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlower : ENNReal.ofReal (M * R ^ (1 / q)) ≤
      eLpNorm (logPotential μ f) (ENNReal.ofReal q) volume := by
    have hind_le : eLpNorm (Set.indicator (Icc (2 * R) (3 * R)) (fun _ => M)) (ENNReal.ofReal q) volume ≤
        eLpNorm (logPotential μ f) (ENNReal.ofReal q) volume := by
      refine eLpNorm_mono_enorm fun x => ?_
      by_cases hx : x ∈ Icc (2 * R) (3 * R)
      · rw [Set.indicator_of_mem hx]
        have hle := logPotential_lower_bound hμ0 hR2 hx
        rw [Real.enorm_eq_ofReal (le_of_lt hM_pos),
            Real.enorm_eq_ofReal (le_trans (le_of_lt hM_pos) hle)]
        exact ENNReal.ofReal_le_ofReal hle
      · rw [Set.indicator_of_notMem hx, enorm_zero]
        exact bot_le
    have hind_val : eLpNorm (Set.indicator (Icc (2 * R) (3 * R)) (fun _ => M)) (ENNReal.ofReal q) volume =
        ENNReal.ofReal (M * R ^ (1 / q)) := by
      rw [eLpNorm_indicator_const measurableSet_Icc hq_ne0 hq_netop,
          Real.enorm_eq_ofReal (le_of_lt hM_pos), Real.volume_Icc,
          show 3 * R - 2 * R = R by ring,
          ENNReal.toReal_ofReal (le_of_lt hq0),
          ENNReal.ofReal_rpow_of_pos hR_pos,
          ← ENNReal.ofReal_mul (le_of_lt hM_pos)]
    rwa [← hind_val]
  have htot : ENNReal.ofReal (M * R ^ (1 / q)) ≤ ENNReal.ofReal ((C : ℝ) * R ^ (1 / p)) := by
    have hcr : (C : ℝ≥0∞) * ENNReal.ofReal (R ^ (1 / p)) = ENNReal.ofReal ((C : ℝ) * R ^ (1 / p)) := by
      rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    rw [← hcr]
    exact le_trans hlower hbound
  have hreal : M * R ^ (1 / q) ≤ (C : ℝ) * R ^ (1 / p) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg (le_of_lt (Real.rpow_pos_of_pos hR_pos _)))).mp htot
  have hexp_eq : R ^ (1 - μ) * R ^ (1 / q) = R ^ (1 / p) := by
    rw [← Real.rpow_add hR_pos]
    congr 1
    unfold μ
    ring
  have hMR : M * R ^ (1 / q) = ((3 : ℝ) ^ (-μ) * Real.log R) * R ^ (1 / p) := by
    unfold M
    rw [← hexp_eq]
    ring
  rw [hMR] at hreal
  have hRp_pos : 0 < R ^ (1 / p) := Real.rpow_pos_of_pos hR_pos _
  have hcancel : (3 : ℝ) ^ (-μ) * Real.log R ≤ (C : ℝ) :=
    le_of_mul_le_mul_right hreal hRp_pos
  have h3pos : 0 < (3 : ℝ) ^ μ := Real.rpow_pos_of_pos (by norm_num) μ
  have hmul3 := mul_le_mul_of_nonneg_left hcancel (le_of_lt h3pos)
  rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_neg_cancel,
      Real.rpow_zero, one_mul] at hmul3
  have hstrict : (3 : ℝ) ^ μ * (C : ℝ) < (3 : ℝ) ^ μ * ((C : ℝ) + 1) := by nlinarith
  linarith

end OMA.S_mo_272122_Proof

theorem OMA.solution : type_of% @OMA.S_mo_272122.main :=
  OMA.S_mo_272122_Proof.main_proof
