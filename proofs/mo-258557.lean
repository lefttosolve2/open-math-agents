import OMAStatements.S_mo_258557
import Mathlib

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.P_mo_258557

open MeasureTheory
open scoped Pointwise

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def fFun (ω : OMA.S_mo_258557.Sph 2) : ℝ :=
  max (1 / 20000 : ℝ) (1 - 20000 * |ω.1 1|)

private noncomputable def gFun (ω : OMA.S_mo_258557.Sph 2) : ℝ :=
  max (1 / 20000 : ℝ) (1 - 20000 * |ω.1 0|)

private lemma fFun_pos (ω : OMA.S_mo_258557.Sph 2) : 0 < fFun ω :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

private lemma gFun_pos (ω : OMA.S_mo_258557.Sph 2) : 0 < gFun ω :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

private lemma fFun_continuous : Continuous fFun := by
  unfold fFun
  refine continuous_const.max (continuous_const.sub (continuous_const.mul ?_))
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_subtype_val).abs

private lemma gFun_continuous : Continuous gFun := by
  unfold gFun
  refine continuous_const.max (continuous_const.sub (continuous_const.mul ?_))
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_subtype_val).abs

private lemma abs_apply_le_norm (x : E2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h0 : 0 ≤ ‖x‖ := norm_nonneg x
  fin_cases i
  · change |x 0| ≤ ‖x‖
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x 1)]
  · change |x 1| ≤ ‖x‖
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x 0)]

private lemma volume_rect (I J : Set ℝ) (hI : MeasurableSet I) (hJ : MeasurableSet J) :
    volume {x : E2 | x 0 ∈ I ∧ x 1 ∈ J} = volume I * volume J := by
  have hset : {x : E2 | x 0 ∈ I ∧ x 1 ∈ J} =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' (Set.univ.pi ![I, J]) := by
    ext x
    simp [Fin.forall_fin_two]
  have hm : MeasurableSet (Set.univ.pi ![I, J]) := by
    refine MeasurableSet.univ_pi fun i => ?_
    fin_cases i
    · exact hI
    · exact hJ
  rw [hset, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hm.nullMeasurableSet,
    volume_pi, Measure.pi_pi, Fin.prod_univ_two]
  simp

private lemma volume_box_Icc (a b c d : ℝ) (hab : a ≤ b) :
    volume {x : E2 | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc c d} =
      ENNReal.ofReal ((b - a) * (d - c)) := by
  rw [volume_rect _ _ measurableSet_Icc measurableSet_Icc,
    Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

private lemma volume_box_Ioo (a b c d : ℝ) (hab : a ≤ b) :
    volume {x : E2 | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo c d} =
      ENNReal.ofReal ((b - a) * (d - c)) := by
  rw [volume_rect _ _ measurableSet_Ioo measurableSet_Ioo,
    Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

private lemma vol_starDomain_f_le :
    volume (OMA.S_mo_258557.starDomain fFun) ≤ ENNReal.ofReal (1 / 5000 : ℝ) := by
  have hsub : OMA.S_mo_258557.starDomain fFun ⊆
      {x : E2 | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 / 20000 : ℝ) (1 / 20000 : ℝ)} := by
    rintro x ⟨ω, r, hr0, hrf, rfl⟩
    have hωn : ‖(ω : E2)‖ = 1 := by
      have hmem := ω.2
      simp only [OMA.S_mo_258557.Sph, Metric.mem_sphere, dist_zero_right] at hmem
      exact hmem
    have hω0 : |(ω : E2) 0| ≤ 1 := by
      simpa [hωn] using abs_apply_le_norm (ω : E2) 0
    have hω1 : |(ω : E2) 1| ≤ 1 := by
      simpa [hωn] using abs_apply_le_norm (ω : E2) 1
    have hf1 : fFun ω ≤ 1 := by
      unfold fFun
      apply max_le (by norm_num)
      have : 0 ≤ |(ω : E2) 1| := abs_nonneg _
      linarith
    have hr1 : r < 1 := lt_of_lt_of_le hrf hf1
    have hx0 : |(r • (ω : E2)) 0| ≤ 1 := by
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr0]
      nlinarith [abs_nonneg ((ω : E2) 0)]
    have hx1 : |(r • (ω : E2)) 1| ≤ 1 / 20000 := by
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr0]
      unfold fFun at hrf
      rcases le_or_gt (1 - 20000 * |(ω : E2) 1|) (1 / 20000 : ℝ) with hcase | hcase
      · rw [max_eq_left hcase] at hrf
        nlinarith [abs_nonneg ((ω : E2) 1)]
      · have hω1' : |(ω : E2) 1| < 1 / 20000 := by linarith
        nlinarith [abs_nonneg ((ω : E2) 1)]
    refine ⟨?_, ?_⟩
    · exact abs_le.mp hx0
    · simpa [neg_div] using abs_le.mp hx1
  calc volume (OMA.S_mo_258557.starDomain fFun)
      ≤ volume {x : E2 | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧
          x 1 ∈ Set.Icc (-1 / 20000 : ℝ) (1 / 20000 : ℝ)} := measure_mono hsub
    _ = ENNReal.ofReal ((1 - (-1 : ℝ)) * ((1 / 20000 : ℝ) - (-1 / 20000 : ℝ))) :=
        volume_box_Icc _ _ _ _ (by norm_num)
    _ = ENNReal.ofReal (1 / 5000 : ℝ) := by norm_num

private lemma vol_starDomain_g_le :
    volume (OMA.S_mo_258557.starDomain gFun) ≤ ENNReal.ofReal (1 / 5000 : ℝ) := by
  have hsub : OMA.S_mo_258557.starDomain gFun ⊆
      {x : E2 | x 0 ∈ Set.Icc (-1 / 20000 : ℝ) (1 / 20000 : ℝ) ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1} := by
    rintro x ⟨ω, r, hr0, hrg, rfl⟩
    have hωn : ‖(ω : E2)‖ = 1 := by
      have hmem := ω.2
      simp only [OMA.S_mo_258557.Sph, Metric.mem_sphere, dist_zero_right] at hmem
      exact hmem
    have hω0 : |(ω : E2) 0| ≤ 1 := by
      simpa [hωn] using abs_apply_le_norm (ω : E2) 0
    have hω1 : |(ω : E2) 1| ≤ 1 := by
      simpa [hωn] using abs_apply_le_norm (ω : E2) 1
    have hg1 : gFun ω ≤ 1 := by
      unfold gFun
      apply max_le (by norm_num)
      have : 0 ≤ |(ω : E2) 0| := abs_nonneg _
      linarith
    have hr1 : r < 1 := lt_of_lt_of_le hrg hg1
    have hx1 : |(r • (ω : E2)) 1| ≤ 1 := by
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr0]
      nlinarith [abs_nonneg ((ω : E2) 1)]
    have hx0 : |(r • (ω : E2)) 0| ≤ 1 / 20000 := by
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr0]
      unfold gFun at hrg
      rcases le_or_gt (1 - 20000 * |(ω : E2) 0|) (1 / 20000 : ℝ) with hcase | hcase
      · rw [max_eq_left hcase] at hrg
        nlinarith [abs_nonneg ((ω : E2) 0)]
      · have hω0' : |(ω : E2) 0| < 1 / 20000 := by linarith
        nlinarith [abs_nonneg ((ω : E2) 0)]
    refine ⟨?_, ?_⟩
    · simpa [neg_div] using abs_le.mp hx0
    · exact abs_le.mp hx1
  calc volume (OMA.S_mo_258557.starDomain gFun)
      ≤ volume {x : E2 | x 0 ∈ Set.Icc (-1 / 20000 : ℝ) (1 / 20000 : ℝ) ∧
          x 1 ∈ Set.Icc (-1 : ℝ) 1} := measure_mono hsub
    _ = ENNReal.ofReal (((1 / 20000 : ℝ) - (-1 / 20000 : ℝ)) * (1 - (-1 : ℝ))) :=
        volume_box_Icc _ _ _ _ (by norm_num)
    _ = ENNReal.ofReal (1 / 5000 : ℝ) := by norm_num

private lemma mem_sph_toLp (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    (WithLp.toLp 2 ![a, b] : E2) ∈ OMA.S_mo_258557.Sph 2 := by
  rw [OMA.S_mo_258557.Sph, Metric.mem_sphere, dist_zero_right]
  have hsq : ‖(WithLp.toLp 2 ![a, b] : E2)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simpa using h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b] : E2)]

private lemma vol_sum_ge :
    ENNReal.ofReal (4 : ℝ) ≤
      volume (OMA.S_mo_258557.starDomain fFun + OMA.S_mo_258557.starDomain gFun) := by
  have hsub : {x : E2 | x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1} ⊆
      OMA.S_mo_258557.starDomain fFun + OMA.S_mo_258557.starDomain gFun := by
    rintro x ⟨⟨hx0l, hx0u⟩, ⟨hx1l, hx1u⟩⟩
    let u : E2 := WithLp.toLp 2 ![x 0, 0]
    let v : E2 := WithLp.toLp 2 ![0, x 1]
    have huv : u + v = x := by
      ext i
      fin_cases i <;> simp [u, v]
    have hu : u ∈ OMA.S_mo_258557.starDomain fFun := by
      rcases le_or_gt 0 (x 0) with h0 | h0
      · refine ⟨⟨WithLp.toLp 2 ![1, 0], mem_sph_toLp 1 0 (by norm_num)⟩, x 0, h0, ?_, ?_⟩
        · unfold fFun
          exact lt_of_lt_of_le (by simp; linarith) (le_max_right _ _)
        · ext i; fin_cases i <;> simp [u]
      · refine ⟨⟨WithLp.toLp 2 ![-1, 0], mem_sph_toLp (-1) 0 (by norm_num)⟩, -x 0, by linarith, ?_, ?_⟩
        · unfold fFun
          exact lt_of_lt_of_le (by simp; linarith) (le_max_right _ _)
        · ext i; fin_cases i <;> simp [u]
    have hv : v ∈ OMA.S_mo_258557.starDomain gFun := by
      rcases le_or_gt 0 (x 1) with h1 | h1
      · refine ⟨⟨WithLp.toLp 2 ![0, 1], mem_sph_toLp 0 1 (by norm_num)⟩, x 1, h1, ?_, ?_⟩
        · unfold gFun
          exact lt_of_lt_of_le (by simp; linarith) (le_max_right _ _)
        · ext i; fin_cases i <;> simp [v]
      · refine ⟨⟨WithLp.toLp 2 ![0, -1], mem_sph_toLp 0 (-1) (by norm_num)⟩, -x 1, by linarith, ?_, ?_⟩
        · unfold gFun
          exact lt_of_lt_of_le (by simp; linarith) (le_max_right _ _)
        · ext i; fin_cases i <;> simp [v]
    exact ⟨u, hu, v, hv, huv⟩
  calc ENNReal.ofReal (4 : ℝ)
      = ENNReal.ofReal ((1 - (-1 : ℝ)) * (1 - (-1 : ℝ))) := by norm_num
    _ = volume {x : E2 | x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1} :=
        (volume_box_Ioo _ _ _ _ (by norm_num)).symm
    _ ≤ volume (OMA.S_mo_258557.starDomain fFun + OMA.S_mo_258557.starDomain gFun) :=
        measure_mono hsub

private lemma vol_oplus_ge :
    ENNReal.ofReal (1 / 1280000 : ℝ) ≤
      volume (OMA.S_mo_258557.starDomain (fFun + gFun)) := by
  have hsub : {x : E2 | x 0 ∈ Set.Icc (1 / 4 : ℝ) (3 / 8 : ℝ) ∧
        x 1 ∈ Set.Icc (0 : ℝ) (1 / 160000 : ℝ)} ⊆
      OMA.S_mo_258557.starDomain (fFun + gFun) := by
    rintro x ⟨⟨hx0l, hx0u⟩, ⟨hx1l, hx1u⟩⟩
    set r : ℝ := ‖x‖
    have hr_lo : (1 / 4 : ℝ) ≤ r := by
      have h := abs_apply_le_norm x 0
      rw [abs_of_nonneg (by linarith)] at h
      linarith
    have hr_pos : 0 < r := by linarith
    have hr_hi : r < (1 / 2 : ℝ) := by
      have hsq : r ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      nlinarith
    have hω_mem : r⁻¹ • x ∈ OMA.S_mo_258557.Sph 2 := by
      rw [OMA.S_mo_258557.Sph, Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
      exact inv_mul_cancel₀ hr_pos.ne'
    let ω : OMA.S_mo_258557.Sph 2 := ⟨r⁻¹ • x, hω_mem⟩
    refine ⟨ω, r, hr_pos.le, ?_, ?_⟩
    · have hω1 : |(ω : E2) 1| ≤ 1 / 40000 := by
        change |(r⁻¹ • x) 1| ≤ 1 / 40000
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hr_pos),
          abs_of_nonneg hx1l]
        rw [inv_mul_le_iff₀ hr_pos]
        linarith
      have hf_lo : (1 / 2 : ℝ) ≤ fFun ω := by
        unfold fFun
        exact le_trans (by linarith) (le_max_right _ _)
      have hg_pos : 0 < gFun ω := gFun_pos ω
      change r < fFun ω + gFun ω
      linarith
    · change x = r • (r⁻¹ • x)
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  calc ENNReal.ofReal (1 / 1280000 : ℝ)
      = ENNReal.ofReal (((3 / 8 : ℝ) - (1 / 4 : ℝ)) * ((1 / 160000 : ℝ) - 0)) := by norm_num
    _ = volume {x : E2 | x 0 ∈ Set.Icc (1 / 4 : ℝ) (3 / 8 : ℝ) ∧
          x 1 ∈ Set.Icc (0 : ℝ) (1 / 160000 : ℝ)} :=
        (volume_box_Icc _ _ _ _ (by norm_num)).symm
    _ ≤ volume (OMA.S_mo_258557.starDomain (fFun + gFun)) := measure_mono hsub

end OMA.P_mo_258557

open scoped Pointwise in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258557.main) := by
  intro h
  have hineq := h 2 (by norm_num) OMA.P_mo_258557.fFun OMA.P_mo_258557.gFun
    OMA.P_mo_258557.fFun_pos OMA.P_mo_258557.gFun_pos
    OMA.P_mo_258557.fFun_continuous OMA.P_mo_258557.gFun_continuous
  norm_num only at hineq
  have hL :
      (ENNReal.ofReal (4 : ℝ) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (1 / 1280000 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      (MeasureTheory.volume
          (OMA.S_mo_258557.starDomain OMA.P_mo_258557.fFun +
            OMA.S_mo_258557.starDomain OMA.P_mo_258557.gFun) ^ (1 / 2 : ℝ) *
        MeasureTheory.volume
          (OMA.S_mo_258557.starDomain (OMA.P_mo_258557.fFun + OMA.P_mo_258557.gFun)) ^
            (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
    have h1 := OMA.P_mo_258557.vol_sum_ge
    have h2 := OMA.P_mo_258557.vol_oplus_ge
    gcongr
  have hR :
      MeasureTheory.volume (OMA.S_mo_258557.starDomain OMA.P_mo_258557.fFun) ^ (1 / 2 : ℝ) +
        MeasureTheory.volume (OMA.S_mo_258557.starDomain OMA.P_mo_258557.gFun) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (1 / 5000 : ℝ) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (1 / 5000 : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := OMA.P_mo_258557.vol_starDomain_f_le
    have h2 := OMA.P_mo_258557.vol_starDomain_g_le
    gcongr
  have hcomb := hL.trans (hineq.trans hR)
  rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hcomb
  have hreal :
      ((4 : ℝ) ^ (1 / 2 : ℝ) * (1 / 1280000 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        (1 / 5000 : ℝ) ^ (1 / 2 : ℝ) + (1 / 5000 : ℝ) ^ (1 / 2 : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
  simp only [← Real.sqrt_eq_rpow] at hreal
  have hsq1 : √(4 : ℝ) * √(1 / 1280000 : ℝ) ≤ (√(1 / 5000 : ℝ) + √(1 / 5000 : ℝ)) ^ 2 := by
    have ha : 0 ≤ √(√(4 : ℝ) * √(1 / 1280000 : ℝ)) := Real.sqrt_nonneg _
    have hpow := sq_le_sq' (by linarith) hreal
    rwa [Real.sq_sqrt (by positivity)] at hpow
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4] at hsq1
  have hrhs : (√(1 / 5000 : ℝ) + √(1 / 5000 : ℝ)) ^ 2 = 1 / 1250 := by
    have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 5000 by norm_num)
    nlinarith
  rw [hrhs] at hsq1
  have hsq2 : (2 * √(1 / 1280000 : ℝ)) ^ 2 ≤ (1 / 1250 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith [Real.sqrt_nonneg (1 / 1280000 : ℝ)]) hsq1
  have hlhs : (2 * √(1 / 1280000 : ℝ)) ^ 2 = 4 * (1 / 1280000 : ℝ) := by
    have h12 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 1280000 by norm_num)
    nlinarith
  rw [hlhs] at hsq2
  norm_num at hsq2
