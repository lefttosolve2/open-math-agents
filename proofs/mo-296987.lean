import OMAStatements.S_mo_296987
import Mathlib

open Filter Topology MeasureTheory

namespace OMA.P296987

theorem dF (z : ℝ) (hz : 1 < z) :
    HasDerivAt (fun y : ℝ => -(Real.exp 1 ^ 2 / 2) *
      ((y * (Real.log y * Real.log y))⁻¹ + 2 * (y * Real.log y)⁻¹))
      (z * OMA.S_mo_296987.ρ z) z := by
  have hz0 : 0 < z := by linarith
  have hL : 0 < Real.log z := Real.log_pos hz
  have hl := Real.hasDerivAt_log hz0.ne'
  have h1 := (hasDerivAt_id z).mul (hl.mul hl)
  have h2 := (hasDerivAt_id z).mul hl
  have n1 : id z * (Real.log z * Real.log z) ≠ 0 := by simp only [id]; positivity
  have n2 : id z * Real.log z ≠ 0 := by simp only [id]; positivity
  have := ((h1.inv n1).add ((h2.inv n2).const_mul 2)).const_mul (-(Real.exp 1 ^ 2 / 2))
  refine this.congr_deriv ?_
  unfold OMA.S_mo_296987.ρ
  simp only [Pi.mul_apply, id]
  field_simp
  ring

theorem dG (z : ℝ) (hz : 1 < z) :
    HasDerivAt (fun y : ℝ => Real.exp 1 ^ 2 / 2 *
      (-(Real.log y * Real.log y)⁻¹ - 3 * (Real.log y)⁻¹ + 2 * Real.log (Real.log y)))
      (z ^ 2 * OMA.S_mo_296987.ρ z) z := by
  have hz0 : 0 < z := by linarith
  have hL : 0 < Real.log z := Real.log_pos hz
  have hl := Real.hasDerivAt_log hz0.ne'
  have n1 : Real.log z * Real.log z ≠ 0 := by positivity
  have h3 := hl.log hL.ne'
  have := ((((hl.mul hl).inv n1).neg.sub ((hl.inv hL.ne').const_mul 3)).add
    (h3.const_mul 2)).const_mul (Real.exp 1 ^ 2 / 2)
  refine this.congr_deriv ?_
  unfold OMA.S_mo_296987.ρ
  simp only [Pi.mul_apply]
  field_simp
  ring

theorem nonneg2 (z : ℝ) (hz : 1 < z) : 0 ≤ z ^ 2 * OMA.S_mo_296987.ρ z := by
  have hz0 : 0 < z := by linarith
  have hL : 0 < Real.log z := Real.log_pos hz
  unfold OMA.S_mo_296987.ρ
  have : 0 ≤ (2 + 3 * Real.log z + 2 * Real.log z ^ 2) / (z ^ 3 * Real.log z ^ 3) :=
    div_nonneg (by nlinarith) (by positivity)
  positivity

theorem nonneg1 (z : ℝ) (hz : 1 < z) : 0 ≤ z * OMA.S_mo_296987.ρ z := by
  have hz0 : 0 < z := by linarith
  have hL : 0 < Real.log z := Real.log_pos hz
  unfold OMA.S_mo_296987.ρ
  have : 0 ≤ (2 + 3 * Real.log z + 2 * Real.log z ^ 2) / (z ^ 3 * Real.log z ^ 3) :=
    div_nonneg (by nlinarith) (by positivity)
  positivity

end OMA.P296987

open OMA.S_mo_296987 in
theorem OMA.solution : type_of% @OMA.S_mo_296987.main := by
  have he : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
    linarith
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨?_, ?_⟩
  · have hlog := Real.tendsto_log_atTop
    have t1 : Tendsto (fun z : ℝ => (z * (Real.log z * Real.log z))⁻¹) atTop (𝓝 0) :=
      (tendsto_id.atTop_mul_atTop₀ (hlog.atTop_mul_atTop₀ hlog)).inv_tendsto_atTop
    have t2 : Tendsto (fun z : ℝ => (z * Real.log z)⁻¹) atTop (𝓝 0) :=
      (tendsto_id.atTop_mul_atTop₀ hlog).inv_tendsto_atTop
    have hg := (t1.add (t2.const_mul 2)).const_mul (-(Real.exp 1 ^ 2 / 2))
    rw [show -(Real.exp 1 ^ 2 / 2) * (0 + 2 * 0) = (0 : ℝ) by ring] at hg
    have key := integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun x hx => OMA.P296987.dF x (lt_of_lt_of_le he hx))
      (fun x hx => OMA.P296987.nonneg1 x (lt_trans he hx)) hg
    rw [key, Real.log_exp]
    field_simp
    ring
  · intro hint
    set C := ∫ z in Set.Ioi (Real.exp 1), z ^ 2 * ρ z with hC
    set G := fun y : ℝ => Real.exp 1 ^ 2 / 2 *
      (-(Real.log y * Real.log y)⁻¹ - 3 * (Real.log y)⁻¹ + 2 * Real.log (Real.log y)) with hG
    have bound : ∀ b : ℝ, Real.exp 1 < b → G b - G (Real.exp 1) ≤ C := by
      intro b hb
      have hii : IntervalIntegrable (fun z => z ^ 2 * ρ z) volume (Real.exp 1) b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
          (hint.mono_set Set.Ioc_subset_Ioi_self)
      have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G)
        (fun x hx => OMA.P296987.dG x (by
          rw [Set.uIcc_of_le hb.le] at hx
          exact lt_of_lt_of_le he hx.1)) hii
      rw [← eq, intervalIntegral.integral_of_le hb.le]
      refine setIntegral_mono_set hint ?_ Set.Ioc_subset_Ioi_self.eventuallyLE
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
      exact OMA.P296987.nonneg2 x (lt_trans he hx)
    set K := |C + G (Real.exp 1)| / Real.exp 1 ^ 2 + 3 with hK
    have hK0 : 3 ≤ K := by
      have : 0 ≤ |C + G (Real.exp 1)| / Real.exp 1 ^ 2 := by positivity
      linarith
    have hEK : 1 ≤ Real.exp K := Real.one_le_exp (by linarith)
    have hb : Real.exp 1 < Real.exp (Real.exp K) := by
      rw [Real.exp_lt_exp]
      have := Real.add_one_le_exp K
      linarith
    have hB := bound _ hb
    have hGb : G (Real.exp (Real.exp K)) =
        Real.exp 1 ^ 2 / 2 * (-(Real.exp K * Real.exp K)⁻¹ - 3 * (Real.exp K)⁻¹ + 2 * K) := by
      simp only [hG, Real.log_exp]
    have i1 : (Real.exp K * Real.exp K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have i2 : (Real.exp K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hEK
    have hlow : Real.exp 1 ^ 2 / 2 * (2 * K - 4) ≤ G (Real.exp (Real.exp K)) := by
      rw [hGb]
      have : 0 < Real.exp 1 ^ 2 / 2 := by positivity
      nlinarith
    have habs : C + G (Real.exp 1) ≤ |C + G (Real.exp 1)| := le_abs_self _
    have hdiv : |C + G (Real.exp 1)| = (K - 3) * Real.exp 1 ^ 2 := by
      rw [hK]
      field_simp
      ring
    have he2 : 1 < Real.exp 1 ^ 2 := by nlinarith
    nlinarith
