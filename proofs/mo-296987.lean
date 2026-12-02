import OMAStatements.S_mo_296987
import Mathlib

namespace OMA.P_mo_296987

open MeasureTheory Filter OMA.S_mo_296987

private noncomputable def anti (z : ℝ) : ℝ :=
  -(Real.exp 1 ^ 2 / 2) * ((1 + 2 * Real.log z) / (z * Real.log z ^ 2))

private lemma log_ge_one {z : ℝ} (hz : Real.exp 1 ≤ z) : 1 ≤ Real.log z := by
  have h1 : Real.log (Real.exp 1) ≤ Real.log z :=
    Real.log_le_log (Real.exp_pos 1) hz
  simpa using h1

private lemma log_gt_one {z : ℝ} (hz : Real.exp 1 < z) : 1 < Real.log z := by
  have h1 : Real.log (Real.exp 1) < Real.log z :=
    Real.log_lt_log (Real.exp_pos 1) hz
  simpa using h1

private lemma anti_continuousOn : ContinuousOn anti (Set.Ici (Real.exp 1)) := by
  unfold anti
  refine ContinuousOn.mul continuousOn_const ?_
  refine ContinuousOn.div ?_ ?_ ?_
  · refine continuousOn_const.add (continuousOn_const.mul ?_)
    exact Real.continuousOn_log.mono fun z hz => ne_of_gt (lt_of_lt_of_le (Real.exp_pos 1) hz)
  · refine continuousOn_id.mul (ContinuousOn.pow ?_ 2)
    exact Real.continuousOn_log.mono fun z hz => ne_of_gt (lt_of_lt_of_le (Real.exp_pos 1) hz)
  · intro z hz
    have hzpos : 0 < z := lt_of_lt_of_le (Real.exp_pos 1) hz
    have hlog : 0 < Real.log z := lt_of_lt_of_le zero_lt_one (log_ge_one hz)
    positivity

private lemma anti_hasDerivAt {z : ℝ} (hz : Real.exp 1 < z) :
    HasDerivAt anti (z * ρ z) z := by
  have hzpos : 0 < z := lt_trans (Real.exp_pos 1) hz
  have hz0 : z ≠ 0 := ne_of_gt hzpos
  have hlog : 0 < Real.log z := lt_trans zero_lt_one (log_gt_one hz)
  have hlog0 : Real.log z ≠ 0 := ne_of_gt hlog
  have hL : HasDerivAt Real.log z⁻¹ z := Real.hasDerivAt_log hz0
  have hnum : HasDerivAt (fun t => 1 + 2 * Real.log t) (2 * z⁻¹) z := by
    simpa using (hL.const_mul 2).const_add 1
  have hden : HasDerivAt (fun t => t * Real.log t ^ 2)
      (1 * Real.log z ^ 2 + z * (2 * Real.log z ^ (2 - 1) * z⁻¹)) z :=
    (hasDerivAt_id z).mul (hL.pow 2)
  have hq := (hnum.div hden (by positivity)).const_mul (-(Real.exp 1 ^ 2 / 2))
  have heq : -(Real.exp 1 ^ 2 / 2) *
      ((2 * z⁻¹ * (z * Real.log z ^ 2) -
        (1 + 2 * Real.log z) * (1 * Real.log z ^ 2 + z * (2 * Real.log z ^ (2 - 1) * z⁻¹))) /
        (z * Real.log z ^ 2) ^ 2) = z * ρ z := by
    unfold ρ
    field_simp
    ring
  rwa [heq] at hq

private lemma anti_tendsto_zero : Tendsto anti atTop (nhds 0) := by
  have h0 : Tendsto (fun z : ℝ => -(Real.exp 1 ^ 2 / 2) * (3 / z)) atTop (nhds 0) := by
    have hz : Tendsto (fun z : ℝ => (3 : ℝ) / z) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hmul := hz.const_mul (-(Real.exp 1 ^ 2 / 2))
    rwa [mul_zero] at hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (Real.exp 1)] with z hz
    unfold anti
    have hzpos : 0 < z := lt_trans (Real.exp_pos 1) hz
    have hlog1 : 1 < Real.log z := log_gt_one hz
    have hlog : 0 < Real.log z := lt_trans zero_lt_one hlog1
    have hfrac : (1 + 2 * Real.log z) / (z * Real.log z ^ 2) ≤ 3 / z := by
      rw [div_le_div_iff₀ (by positivity) hzpos]
      have hpoly : 1 + 2 * Real.log z ≤ 3 * Real.log z ^ 2 := by nlinarith
      nlinarith
    have he : 0 ≤ Real.exp 1 ^ 2 / 2 := by positivity
    nlinarith
  · filter_upwards [eventually_gt_atTop (Real.exp 1)] with z hz
    unfold anti
    have hzpos : 0 < z := lt_trans (Real.exp_pos 1) hz
    have hlog : 0 < Real.log z := lt_trans zero_lt_one (log_gt_one hz)
    have h1 : 0 ≤ (1 + 2 * Real.log z) / (z * Real.log z ^ 2) := by positivity
    have h2 : 0 ≤ Real.exp 1 ^ 2 / 2 := by positivity
    nlinarith

private lemma first_moment :
    (∫ z in Set.Ioi (Real.exp 1), z * ρ z) = 3 / 2 * Real.exp 1 := by
  have hnonneg : ∀ z ∈ Set.Ioi (Real.exp 1), 0 ≤ z * ρ z := by
    intro z hz
    have hzpos : 0 < z := lt_trans (Real.exp_pos 1) hz
    have hlog : 0 < Real.log z := lt_trans zero_lt_one (log_gt_one hz)
    unfold ρ
    positivity
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg
    (anti_continuousOn (Real.exp 1) (Set.mem_Ici.mpr (le_refl _)))
    (fun z hz => anti_hasDerivAt hz) hnonneg anti_tendsto_zero
  rw [h]
  unfold anti
  have he : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
  simp only [Real.log_exp]
  field_simp
  ring

private lemma second_moment_not_integrable :
    ¬ MeasureTheory.IntegrableOn (fun z => z ^ 2 * ρ z) (Set.Ioi (Real.exp 1)) := by
  intro hint
  set I : ℝ := ∫ z in Set.Ioi (Real.exp 1), z ^ 2 * ρ z
  set M : ℝ := Real.exp (Real.exp (|I| + 2))
  have h1lt : 1 < Real.exp (|I| + 2) := by
    have : (0 : ℝ) < |I| + 2 := by linarith [abs_nonneg I]
    simpa using Real.exp_lt_exp.mpr this
  have heM : Real.exp 1 < M := Real.exp_lt_exp.mpr h1lt
  have hnonneg : ∀ z ∈ Set.Ioi (Real.exp 1), 0 ≤ z ^ 2 * ρ z := by
    intro z hz
    have hzpos : 0 < z := lt_trans (Real.exp_pos 1) hz
    have hlog : 0 < Real.log z := lt_trans zero_lt_one (log_gt_one hz)
    unfold ρ
    positivity
  have hmono_set :
      (∫ z in Set.Ioc (Real.exp 1) M, z ^ 2 * ρ z) ≤ I := by
    refine MeasureTheory.setIntegral_mono_set hint ?_ ?_
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hnonneg)
    · exact Eventually.of_forall Set.Ioc_subset_Ioi_self
  have hlb_pt : ∀ z ∈ Set.Ioc (Real.exp 1) M,
      (z * Real.log z)⁻¹ ≤ z ^ 2 * ρ z := by
    intro z hz
    have hzgt : Real.exp 1 < z := hz.1
    have hzpos : 0 < z := lt_trans (Real.exp_pos 1) hzgt
    have hlog : 0 < Real.log z := lt_trans zero_lt_one (log_gt_one hzgt)
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    unfold ρ
    have hge : Real.exp 1 ^ 2 / 2 * ((2 * Real.log z ^ 2) / (z ^ 3 * Real.log z ^ 3)) ≤
        Real.exp 1 ^ 2 / 2 * ((2 + 3 * Real.log z + 2 * Real.log z ^ 2) / (z ^ 3 * Real.log z ^ 3)) := by
      gcongr
      linarith
    have hsimp : z ^ 2 * (Real.exp 1 ^ 2 / 2 * ((2 * Real.log z ^ 2) / (z ^ 3 * Real.log z ^ 3))) =
        Real.exp 1 ^ 2 * (z * Real.log z)⁻¹ := by
      have hz0 : z ≠ 0 := ne_of_gt hzpos
      have hl0 : Real.log z ≠ 0 := ne_of_gt hlog
      field_simp
    have h1 : (z * Real.log z)⁻¹ ≤ Real.exp 1 ^ 2 * (z * Real.log z)⁻¹ := by
      have hsq : 1 ≤ Real.exp 1 ^ 2 := by nlinarith
      have hinv : 0 ≤ (z * Real.log z)⁻¹ := by positivity
      nlinarith
    have h2 : z ^ 2 * (Real.exp 1 ^ 2 / 2 * ((2 * Real.log z ^ 2) / (z ^ 3 * Real.log z ^ 3))) ≤
        z ^ 2 * (Real.exp 1 ^ 2 / 2 * ((2 + 3 * Real.log z + 2 * Real.log z ^ 2) /
          (z ^ 3 * Real.log z ^ 3))) :=
      mul_le_mul_of_nonneg_left hge (sq_nonneg z)
    linarith
  have hcont_inv : ContinuousOn (fun z : ℝ => (z * Real.log z)⁻¹) (Set.Icc (Real.exp 1) M) := by
    refine ContinuousOn.inv₀ ?_ ?_
    · refine continuousOn_id.mul ?_
      exact Real.continuousOn_log.mono fun z hz => ne_of_gt (lt_of_lt_of_le (Real.exp_pos 1) hz.1)
    · intro z hz
      have hzpos : 0 < z := lt_of_lt_of_le (Real.exp_pos 1) hz.1
      have hlog : 0 < Real.log z := lt_of_lt_of_le zero_lt_one (log_ge_one hz.1)
      positivity
  have hint_inv : MeasureTheory.IntegrableOn (fun z : ℝ => (z * Real.log z)⁻¹)
      (Set.Ioc (Real.exp 1) M) :=
    (hcont_inv.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint_sub : MeasureTheory.IntegrableOn (fun z => z ^ 2 * ρ z)
      (Set.Ioc (Real.exp 1) M) :=
    hint.mono_set Set.Ioc_subset_Ioi_self
  have hle_int : (∫ z in Set.Ioc (Real.exp 1) M, (z * Real.log z)⁻¹) ≤
      ∫ z in Set.Ioc (Real.exp 1) M, z ^ 2 * ρ z :=
    MeasureTheory.setIntegral_mono_on hint_inv hint_sub measurableSet_Ioc hlb_pt
  have hftc : (∫ z in Set.Ioc (Real.exp 1) M, (z * Real.log z)⁻¹) = |I| + 2 := by
    rw [← intervalIntegral.integral_of_le (le_of_lt heM)]
    have hderiv : ∀ z ∈ Set.uIcc (Real.exp 1) M,
        HasDerivAt (fun t => Real.log (Real.log t)) (z * Real.log z)⁻¹ z := by
      intro z hz
      rw [Set.uIcc_of_le (le_of_lt heM)] at hz
      have hzpos : 0 < z := lt_of_lt_of_le (Real.exp_pos 1) hz.1
      have hlog : 0 < Real.log z := lt_of_lt_of_le zero_lt_one (log_ge_one hz.1)
      have h1 := Real.hasDerivAt_log (ne_of_gt hzpos)
      have h2 := (Real.hasDerivAt_log (ne_of_gt hlog)).comp z h1
      have heq : (Real.log z)⁻¹ * z⁻¹ = (z * Real.log z)⁻¹ := by
        rw [mul_inv, mul_comm]
      rwa [heq] at h2
    have hi : IntervalIntegrable (fun z : ℝ => (z * Real.log z)⁻¹) volume (Real.exp 1) M :=
      hcont_inv.intervalIntegrable_of_Icc (le_of_lt heM)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
    simp [M]
  linarith [le_abs_self I]

end OMA.P_mo_296987

theorem OMA.solution : type_of% @OMA.S_mo_296987.main :=
  ⟨OMA.P_mo_296987.first_moment, OMA.P_mo_296987.second_moment_not_integrable⟩
