import OMAStatements.S_mo_167633
import Mathlib

namespace W164

open MeasureTheory Set

abbrev E3 := EuclideanSpace ℝ (Fin 3)

def Rset (B : ℝ) : Set ℝ := {r | 1/4 < r ∧ r ≤ 1/2 ∧ 1/2 ≤ Real.sin (B * r) ^ 2}

def Sset (B : ℝ) : Set E3 := (fun y : E3 => ‖y‖) ⁻¹' Rset B

lemma Rset_meas (B : ℝ) : MeasurableSet (Rset B) := by
  unfold Rset
  refine (measurableSet_lt measurable_const measurable_id).inter
    ((measurableSet_le measurable_id measurable_const).inter
      (measurableSet_le measurable_const
        (by fun_prop : Continuous fun r : ℝ => Real.sin (B * r) ^ 2).measurable))

lemma Sset_meas (B : ℝ) : MeasurableSet (Sset B) :=
  measurable_norm (Rset_meas B)

lemma trig_int (N : ℕ) (hN : 1 ≤ N) :
    ∫ r in (1/4:ℝ)..(1/2), (2 * Real.sin (4 * Real.pi * N * r) ^ 4
      - Real.sin (4 * Real.pi * N * r) ^ 2) / 16 = 1 / 256 := by
  set B : ℝ := 4 * Real.pi * N with hB
  have hBpos : 0 < B := by
    have : (1:ℝ) ≤ N := by exact_mod_cast hN
    positivity
  have key : ∀ r ∈ uIcc (1/4:ℝ) (1/2), HasDerivAt
      (fun r => r / 64 - Real.sin (2 * B * r) / (64 * B) + Real.sin (4 * B * r) / (256 * B))
      ((2 * Real.sin (B * r) ^ 4 - Real.sin (B * r) ^ 2) / 16) r := by
    intro r _
    have h1 : HasDerivAt (fun r => Real.sin (2 * B * r)) (Real.cos (2 * B * r) * (2 * B)) r := by
      have := ((hasDerivAt_id r).const_mul (2 * B)).sin
      simpa using this
    have h2 : HasDerivAt (fun r => Real.sin (4 * B * r)) (Real.cos (4 * B * r) * (4 * B)) r := by
      have := ((hasDerivAt_id r).const_mul (4 * B)).sin
      simpa using this
    have h3 := (((hasDerivAt_id r).div_const 64).sub (h1.div_const (64 * B))).add
      (h2.div_const (256 * B))
    refine h3.congr_deriv ?_
    have e1 : 2 * B * r = 2 * (B * r) := by ring
    have e2 : 4 * B * r = 2 * (2 * (B * r)) := by ring
    rw [e1, e2, Real.cos_two_mul (2 * (B * r)), Real.cos_two_mul (B * r), Real.cos_sq']
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt key (by
    apply Continuous.intervalIntegrable; fun_prop)]
  have s1 : Real.sin (2 * B * (1/2)) = 0 := by
    have : 2 * B * (1/2) = ((4 * N : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  have s2 : Real.sin (2 * B * (1/4)) = 0 := by
    have : 2 * B * (1/4) = ((2 * N : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  have s3 : Real.sin (4 * B * (1/2)) = 0 := by
    have : 4 * B * (1/2) = ((8 * N : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  have s4 : Real.sin (4 * B * (1/4)) = 0 := by
    have : 4 * B * (1/4) = ((4 * N : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  simp only [s1, s2, s3, s4]
  ring

lemma vol_lower (N : ℕ) (hN : 1 ≤ N) :
    3 * (volume (Metric.ball (0:E3) 1)).toReal / 256 ≤
      (volume (Sset (4 * Real.pi * N))).toReal := by
  set B : ℝ := 4 * Real.pi * N with hB
  have h1 : (volume (Sset B)).toReal = ∫ y : E3, (Rset B).indicator (1 : ℝ → ℝ) ‖y‖ := by
    rw [← measureReal_def, ← integral_indicator_one (Sset_meas B)]
    rfl
  rw [h1, integral_fun_norm_addHaar volume (fun r => (Rset B).indicator (1 : ℝ → ℝ) r)]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, Measure.real]
  have hU : 0 ≤ (volume (Metric.ball (0:E3) 1)).toReal := ENNReal.toReal_nonneg
  suffices h : 1 / 256 ≤ ∫ y in Ioi (0:ℝ), y ^ (3 - 1) * (Rset B).indicator 1 y by
    push_cast
    nlinarith
  have hI : ∫ y in Ioi (0:ℝ), (Ioc (1/4:ℝ) (1/2)).indicator
      (fun r => (2 * Real.sin (B * r) ^ 4 - Real.sin (B * r) ^ 2) / 16) y = 1 / 256 := by
    rw [setIntegral_indicator measurableSet_Ioc]
    have : Ioi (0:ℝ) ∩ Ioc (1/4) (1/2) = Ioc (1/4) (1/2) := by
      ext r; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]; constructor
      · intro h; exact h.2
      · intro h; exact ⟨by linarith [h.1], h⟩
    rw [this, ← intervalIntegral.integral_of_le (by norm_num)]
    exact trig_int N hN
  rw [← hI]
  apply setIntegral_mono
  · apply Integrable.integrableOn
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (Continuous.integrableOn_Ioc (by fun_prop))
  · apply Integrable.integrableOn
    have : (fun y : ℝ => y ^ (3 - 1) * (Rset B).indicator 1 y) =
        (Rset B).indicator (fun y => y ^ 2) := by
      ext y; by_cases hy : y ∈ Rset B <;> simp [hy]
    rw [this, integrable_indicator_iff (Rset_meas B)]
    have hsub : Rset B ⊆ Icc (1/4) (1/2) := fun r hr => ⟨hr.1.le, hr.2.1⟩
    exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set hsub
  · intro y
    show _ ≤ y ^ (3 - 1) * (Rset B).indicator 1 y
    by_cases hy : y ∈ Ioc (1/4:ℝ) (1/2)
    · rw [indicator_of_mem hy]
      have hs0 : 0 ≤ Real.sin (B * y) ^ 2 := sq_nonneg _
      have hs1 : Real.sin (B * y) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      by_cases hR : y ∈ Rset B
      · rw [indicator_of_mem hR]
        simp only [Pi.one_apply, mul_one]
        have : (1/4:ℝ) ≤ y := hy.1.le
        have hy2 : (1/16:ℝ) ≤ y ^ (3-1) := by norm_num; nlinarith
        nlinarith
      · rw [indicator_of_notMem hR]
        have : Real.sin (B * y) ^ 2 < 1/2 := by
          by_contra hc; exact hR ⟨hy.1, hy.2, not_lt.mp hc⟩
        simp only [mul_zero]
        nlinarith
    · rw [indicator_of_notMem hy]
      have : y ∉ Rset B := fun h => hy ⟨h.1, h.2.1⟩
      rw [indicator_of_notMem this]; simp


lemma pt (B : ℝ) (hB : 1 ≤ B) (x y : E3) (hx : ‖x‖ < 1 / (4 * B)) (hy : y ∈ Sset B) :
    ‖x - y‖ < 1 ∧ 1 / 4 ≤ Real.sin (B * ‖x - y‖) / ‖x - y‖ * Real.sin (B * ‖y‖) := by
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have hy2' : ‖y‖ ≤ 1 / 2 := hy2
  have hB0 : 0 < B := by linarith
  have hx4 : ‖x‖ < 1 / 4 := by
    calc ‖x‖ < 1 / (4 * B) := hx
      _ ≤ 1 / 4 := by gcongr; linarith
  have hBx : B * ‖x‖ < 1 / 4 := by
    have := (lt_div_iff₀ (by positivity : (0:ℝ) < 4 * B)).mp hx
    linarith
  have n1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  have n2 : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
    have := norm_sub_le x (x - y)
    simpa using this
  set d := ‖x - y‖ with hd
  set s := Real.sin (B * ‖y‖) with hs
  set t := Real.sin (B * d) with ht
  have hts : |t - s| ≤ B * ‖x‖ := by
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos hB0]
    gcongr
    rw [abs_le]; constructor <;> linarith
  have hs1 : |s| ≤ 1 := Real.abs_sin_le_one _
  have hprod : 1 / 4 ≤ t * s := by
    have h1 : -(|t - s| * |s|) ≤ (t - s) * s := by
      rw [← abs_mul]; exact neg_abs_le _
    have h2 : |t - s| * |s| ≤ 1 / 4 := by
      calc |t - s| * |s| ≤ (1/4) * 1 := by
            apply mul_le_mul (by linarith) hs1 (abs_nonneg _) (by norm_num)
        _ = 1/4 := by ring
    have h3 : (t - s) * s = t * s - s ^ 2 := by ring
    linarith
  have hd1 : d < 1 := by linarith
  have hd0 : 0 < d := by
    rcases (norm_nonneg (x - y)).lt_or_eq with h | h
    · exact h
    · exfalso
      have : t = 0 := by rw [ht, hd, ← h]; simp
      rw [this] at hprod; linarith
  refine ⟨hd1, ?_⟩
  rw [div_mul_eq_mul_div]
  exact hprod.trans (le_div_self (by linarith) hd0 hd1.le)

lemma kbound (B : ℝ) (hB : 0 ≤ B) (d : ℝ) (hd : 0 ≤ d) :
    |Real.sin (B * d) / d| ≤ B := by
  rcases hd.lt_or_eq with h | h
  · rw [abs_div, abs_of_pos h, div_le_iff₀ h]
    refine (Real.abs_sin_le_abs).trans ?_
    rw [abs_mul, abs_of_nonneg hB, abs_of_pos h]
  · rw [← h]; simp [hB]

end W164

open MeasureTheory Set W164 in
theorem OMA.solution : type_of% @OMA.S_mo_167633.main := by
  intro h
  let bump : ContDiffBump (0 : E3) := ⟨1, 2, by norm_num, by norm_num⟩
  let φ0 : E3 → ℂ := fun x => ((bump x : ℝ) : ℂ)
  have hφs : ∀ n : ℕ, ContDiff ℝ n φ0 := fun n =>
    (Complex.ofRealCLM.contDiff).comp bump.contDiff
  have hφc : HasCompactSupport φ0 := bump.hasCompactSupport.comp_left Complex.ofReal_zero
  have hφ1 : ∀ x : E3, ‖x‖ < 1 → φ0 x = 1 := by
    intro x hx
    have : bump x = 1 := bump.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hx.le)
    simp [φ0, this]
  obtain ⟨C, hC, hb⟩ := h φ0 hφs hφc hφ1
  set U : ℝ := (volume (Metric.ball (0:E3) 1)).toReal with hUdef
  have hU : 0 < U := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne'
    measure_ball_lt_top.ne
  set sU := Real.sqrt U with hsU
  have hsU0 : 0 < sU := Real.sqrt_pos.mpr hU
  set K : ℝ := 128 * 256 * C / (3 * U * sU) with hK
  have hK0 : 0 ≤ K := by positivity
  set N : ℕ := ⌈K ^ 2⌉₊ + 1 with hN
  have hN1 : 1 ≤ N := by omega
  set B : ℝ := 4 * Real.pi * N with hBdef
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hBN : (N:ℝ) ≤ B := by
    have := Real.pi_gt_three
    rw [hBdef]; nlinarith
  have hB1 : 1 ≤ B := hNr.trans hBN
  have hB0 : 0 < B := by linarith
  set sB := Real.sqrt B with hsB
  have hsB0 : 0 < sB := Real.sqrt_pos.mpr hB0
  have hsBsq : sB ^ 2 = B := Real.sq_sqrt hB0.le
  have hKs : K < sB := by
    rw [hsB, Real.lt_sqrt hK0]
    have : K ^ 2 ≤ (⌈K ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have : (N:ℝ) = (⌈K ^ 2⌉₊ : ℝ) + 1 := by rw [hN]; push_cast; ring
    linarith
  -- the set S and the function G
  set S := Sset B with hSdef
  have hS : MeasurableSet S := Sset_meas B
  have hSsub : S ⊆ Metric.ball (0:E3) 1 := by
    intro y hy
    have : ‖y‖ ≤ 1 / 2 := hy.2.1
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hSfin : volume S < ⊤ := (measure_mono hSsub).trans_lt measure_ball_lt_top
  set Vr := (volume S).toReal with hVr
  have hVlow : 3 * U / 256 ≤ Vr := vol_lower N hN1
  have hV0 : 0 < Vr := by linarith [show 0 < 3 * U / 256 by positivity]
  let G : E3 → ℂ := S.indicator (fun y => ((Real.sin (B * ‖y‖) : ℝ) : ℂ))
  have hGm : AEStronglyMeasurable G volume :=
    ((by fun_prop : Continuous fun y : E3 => ((Real.sin (B * ‖y‖) : ℝ) : ℂ)).measurable.indicator
      hS).aestronglyMeasurable
  have hGle : ∀ y, ‖G y‖ ≤ ‖S.indicator (fun _ => (1:ℝ)) y‖ := by
    intro y
    by_cases hy : y ∈ S
    · simp only [G, indicator_of_mem hy, Complex.norm_real, Real.norm_eq_abs, abs_one]
      exact Real.abs_sin_le_one _
    · simp [G, hy]
  have hGL : MemLp G 2 volume :=
    MemLp.of_le (memLp_indicator_const 2 hS (1:ℝ) (Or.inr hSfin.ne)) hGm (ae_of_all _ hGle)
  have hGn : eLpNorm G 2 volume ≤ volume S ^ (1 / (2:ℝ)) := by
    refine (eLpNorm_mono hGle).trans ?_
    rw [eLpNorm_indicator_const hS (by norm_num) (by norm_num)]
    simp
  -- lower bound on T at points of a small ball
  set ρ : ℝ := 1 / (4 * B) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hT : ∀ x ∈ Metric.ball (0:E3) ρ, Vr / 4 ≤ ‖OMA.S_mo_167633.T φ0 B G x‖ := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    set F : E3 → ℝ := S.indicator
      (fun y => Real.sin (B * ‖x - y‖) / ‖x - y‖ * Real.sin (B * ‖y‖)) with hF
    have heq : OMA.S_mo_167633.T φ0 B G x = ((∫ y, F y : ℝ) : ℂ) := by
      unfold OMA.S_mo_167633.T
      rw [← integral_complex_ofReal]
      congr 1
      funext y
      by_cases hy : y ∈ S
      · have h1 := (pt B hB1 x y hx hy).1
        rw [hφ1 _ h1]
        simp only [G, F, indicator_of_mem hy]
        push_cast; ring
      · simp [G, F, hy]
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    have hlow : ∫ y, S.indicator (fun _ => (1/4:ℝ)) y = Vr / 4 := by
      rw [integral_indicator_const _ hS, measureReal_def, smul_eq_mul]; ring
    rw [← hlow]
    apply integral_mono
    · exact (integrable_indicator_iff hS).2 (integrableOn_const hSfin.ne)
    · refine Integrable.mono' ((integrable_indicator_iff hS).2
        (integrableOn_const (C := B) hSfin.ne)) ?_ (ae_of_all _ ?_)
      · exact (Measurable.indicator (by fun_prop) hS).aestronglyMeasurable
      · intro y
        by_cases hy : y ∈ S
        · simp only [F, indicator_of_mem hy, Real.norm_eq_abs, abs_mul]
          have := kbound B hB0.le ‖x - y‖ (norm_nonneg _)
          have h2 := Real.abs_sin_le_one (B * ‖y‖)
          nlinarith [abs_nonneg (Real.sin (B * ‖x - y‖) / ‖x - y‖)]
        · simp [F, hy]
    · intro y
      by_cases hy : y ∈ S
      · simp only [F, indicator_of_mem hy]
        exact (pt B hB1 x y hx hy).2
      · simp [F, hy]
  -- the L2 norm of the product
  set c : ℝ := (Vr / 4) ^ 2 with hc
  have hlhs : eLpNorm ((Metric.ball (0:E3) ρ).indicator fun _ => c) 2 volume ≤
      eLpNorm (fun x => OMA.S_mo_167633.T φ0 B G x * OMA.S_mo_167633.T φ0 B G x) 2 volume := by
    apply eLpNorm_mono
    intro x
    by_cases hx : x ∈ Metric.ball (0:E3) ρ
    · rw [indicator_of_mem hx, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have := hT x hx
      rw [hc]; nlinarith
    · simp only [indicator_of_notMem hx, norm_zero]; positivity
  rw [eLpNorm_indicator_const Metric.isOpen_ball.measurableSet (by norm_num) (by norm_num),
    Measure.addHaar_ball_of_pos _ _ hρ0, finrank_euclideanSpace_fin] at hlhs
  have hmain := hlhs.trans (hb B B hB1 le_rfl G G hGL hGL)
  have hrhs := mul_le_mul' (mul_le_mul' (le_refl (ENNReal.ofReal
    (C / (B ^ (1 / 2 : ℝ) * B ^ (3 / 2 : ℝ))))) hGn) hGn
  have hall := hmain.trans hrhs
  rw [← ENNReal.ofReal_toReal hSfin.ne, ← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
    Real.enorm_eq_ofReal (by positivity), ← hVr, ← hUdef, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hall
  have e2 : ENNReal.toReal 2 = 2 := by norm_num
  have eV : Vr ^ (1 / 2 : ℝ) * Vr ^ (1 / 2 : ℝ) = Vr := by
    rw [← Real.rpow_add hV0]; norm_num
  have eB : B ^ (1 / 2 : ℝ) * B ^ (3 / 2 : ℝ) = sB ^ 4 := by
    rw [← Real.rpow_add hB0]
    have : (1 / 2 : ℝ) + 3 / 2 = ((2 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast, ← hsBsq]; ring
  have eD : (ρ ^ 3 * U) ^ (1 / 2 : ℝ) = sU / (8 * sB ^ 3) := by
    rw [← Real.sqrt_eq_rpow]
    have : ρ ^ 3 * U = (sU / (8 * sB ^ 3)) ^ 2 := by
      have hsU2 : sU ^ 2 = U := Real.sq_sqrt hU.le
      rw [hρ, ← hsBsq, div_pow sU, hsU2]; field_simp; ring
    rw [this, Real.sqrt_sq (by positivity)]
  rw [e2, mul_assoc _ (Vr ^ (1 / 2 : ℝ)), eV, eB, eD, hc] at hall
  have h1 : (Vr * sU * sB) * (Vr * sB ^ 3) ≤ (128 * C) * (Vr * sB ^ 3) := by
    have h2 : (Vr / 4) ^ 2 * (sU / (8 * sB ^ 3)) * (128 * sB ^ 4) ≤
        C / sB ^ 4 * Vr * (128 * sB ^ 4) := by
      have := mul_le_mul_of_nonneg_right hall (by positivity : (0:ℝ) ≤ 128 * sB ^ 4)
      linarith
    have e3 : (Vr / 4) ^ 2 * (sU / (8 * sB ^ 3)) * (128 * sB ^ 4) = Vr * sU * sB * (Vr) := by
      field_simp; ring
    have e4 : C / sB ^ 4 * Vr * (128 * sB ^ 4) = 128 * C * Vr := by
      field_simp
    rw [e3, e4] at h2
    nlinarith [pow_pos hsB0 3]
  have h3 : Vr * sU * sB ≤ 128 * C := le_of_mul_le_mul_right h1 (by positivity)
  have h4 : 128 * C < Vr * sU * sB := by
    have hK' : 128 * C = (3 * U / 256) * sU * K := by
      rw [hK]; field_simp
    rw [hK']
    have : (3 * U / 256) * sU * K < (3 * U / 256) * sU * sB :=
      mul_lt_mul_of_pos_left hKs (by positivity)
    have : (3 * U / 256) * sU * sB ≤ Vr * sU * sB := by gcongr
    linarith
  linarith
