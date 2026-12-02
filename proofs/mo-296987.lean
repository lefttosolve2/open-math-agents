import OMAStatements.S_mo_296987
import Mathlib

open OMA.S_mo_296987 MeasureTheory Set Filter Topology

/-- The antiderivative of `z * ρ z`. -/
noncomputable def OMA.G296987 (z : ℝ) : ℝ :=
  -(Real.exp 1 ^ 2 / 2) * ((2 * Real.log z + 1) / (z * Real.log z ^ 2))

theorem OMA.deriv296987 (z : ℝ) (hz : 1 < z) : HasDerivAt OMA.G296987 (z * ρ z) z := by
  have hz0 : z ≠ 0 := by linarith
  have hL0 : Real.log z ≠ 0 := (Real.log_pos hz).ne'
  have hL : HasDerivAt Real.log z⁻¹ z := Real.hasDerivAt_log hz0
  have hu : HasDerivAt (fun z => 2 * Real.log z + 1) (2 * z⁻¹) z := (hL.const_mul 2).add_const 1
  have hv : HasDerivAt (fun z => z * Real.log z ^ 2)
      (1 * Real.log z ^ 2 + z * (((2 : ℕ) : ℝ) * Real.log z ^ (2 - 1) * z⁻¹)) z :=
    (hasDerivAt_id' z).mul (hL.pow 2)
  have hvne : z * Real.log z ^ 2 ≠ 0 := mul_ne_zero hz0 (pow_ne_zero 2 hL0)
  have hG := (hu.div hv hvne).const_mul (-(Real.exp 1 ^ 2 / 2))
  have hval : -(Real.exp 1 ^ 2 / 2) * ((2 * z⁻¹ * (z * Real.log z ^ 2)
      - (2 * Real.log z + 1) * (1 * Real.log z ^ 2 + z * (((2 : ℕ) : ℝ) * Real.log z ^ (2 - 1) * z⁻¹)))
        / (z * Real.log z ^ 2) ^ 2) = z * ρ z := by
    unfold ρ
    simp only [Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    field_simp
    ring
  rw [← hval]
  exact hG

theorem OMA.solution : type_of% @OMA.S_mo_296987.main := by
  have he : (1 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  constructor
  · have hcont : ContinuousWithinAt OMA.G296987 (Ici (Real.exp 1)) (Real.exp 1) :=
      (OMA.deriv296987 _ he).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Ioi (Real.exp 1), HasDerivAt OMA.G296987 (x * ρ x) x :=
      fun x hx => OMA.deriv296987 x (he.trans hx)
    have hpos : ∀ x ∈ Ioi (Real.exp 1), 0 ≤ x * ρ x := by
      intro x hx
      have hx1 : 1 < x := he.trans hx
      have hx0 : 0 < x := by linarith
      have hLpos : 0 < Real.log x := Real.log_pos hx1
      unfold ρ
      generalize Real.log x = L at hLpos ⊢
      positivity
    have hq : Tendsto (fun z : ℝ => (2 * Real.log z + 1) / (z * Real.log z ^ 2)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun z : ℝ => 3 / z) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
      · filter_upwards [eventually_ge_atTop (Real.exp 1)] with z hz
        have hz1 : 1 < z := lt_of_lt_of_le he hz
        have hz0 : 0 < z := by linarith
        have hLpos : 0 < Real.log z := Real.log_pos hz1
        generalize Real.log z = L at hLpos ⊢
        positivity
      · filter_upwards [eventually_ge_atTop (Real.exp 1)] with z hz
        have hz1 : 1 < z := lt_of_lt_of_le he hz
        have hz0 : 0 < z := by linarith
        have hL1 : 1 ≤ Real.log z := by
          have := Real.log_le_log (Real.exp_pos 1) hz
          rwa [Real.log_exp] at this
        generalize Real.log z = L at hL1 ⊢
        rw [div_le_div_iff₀ (by positivity) hz0]
        nlinarith [mul_pos hz0 (show (0 : ℝ) < L by linarith), mul_nonneg hz0.le (sub_nonneg.2 hL1),
          mul_nonneg (mul_nonneg hz0.le (sub_nonneg.2 hL1)) (show (0 : ℝ) ≤ L by linarith)]
    have hG : Tendsto OMA.G296987 atTop (𝓝 0) := by
      have h := hq.const_mul (-(Real.exp 1 ^ 2 / 2))
      rw [mul_zero] at h
      exact h
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hpos hG]
    unfold OMA.G296987
    rw [Real.log_exp]
    have hne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp
    ring
  · intro hint
    have hh : IntegrableOn (fun z : ℝ => (Real.log z)⁻¹ * z⁻¹) (Ioi (Real.exp 1)) := by
      refine Integrable.mono' (hint.const_mul (1 / Real.exp 1 ^ 2)) ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro z hz
        have hz1 : 1 < z := he.trans hz
        have hz0 : z ≠ 0 := by linarith
        exact (((Real.continuousAt_log hz0).inv₀ (Real.log_pos hz1).ne').mul
          (continuousAt_inv₀ hz0)).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        have hz1 : 1 < z := he.trans hz
        have hz0 : 0 < z := by linarith
        have hLpos : 0 < Real.log z := Real.log_pos hz1
        have hepos : 0 < Real.exp 1 := Real.exp_pos 1
        unfold ρ
        generalize Real.log z = L at hLpos ⊢
        rw [Real.norm_of_nonneg (by positivity)]
        have key : 1 / Real.exp 1 ^ 2 * (z ^ 2 * (Real.exp 1 ^ 2 / 2
            * ((2 + 3 * L + 2 * L ^ 2) / (z ^ 3 * L ^ 3)))) - L⁻¹ * z⁻¹
              = (2 + 3 * L) / (2 * z * L ^ 3) := by
          field_simp
          ring
        have hnn : 0 ≤ (2 + 3 * L) / (2 * z * L ^ 3) := by positivity
        linarith
    have hder : ∀ z ∈ Ioi (Real.exp 1),
        HasDerivAt (fun z => Real.log (Real.log z)) ((Real.log z)⁻¹ * z⁻¹) z := by
      intro z hz
      have hz1 : 1 < z := he.trans hz
      have hz0 : z ≠ 0 := by linarith
      exact (Real.hasDerivAt_log (Real.log_pos hz1).ne').comp z (Real.hasDerivAt_log hz0)
    have hlim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hder hh
    have htop : Tendsto (fun z => Real.log (Real.log z)) atTop atTop :=
      Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    exact not_tendsto_nhds_of_tendsto_atTop htop _ hlim
