import OMAStatements.S_mo_457020
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_457020.main := by
  intro k h
  have hc : ContinuousOn (fun r : ℝ => (1+r)/r^(2*k+1)) (uIcc (1/2) 1) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro r hr
    rw [uIcc_of_le (show (1/2:ℝ) ≤ 1 by norm_num)] at hr
    have hrlo : (1/2 : ℝ) ≤ r := hr.1
    exact pow_ne_zero _ (ne_of_gt (by linarith))
  have hprod := h.mul_continuousOn hc
  have heq : EqOn (fun r : ℝ => (r^(2*k+1)/(1-r^2))*((1+r)/r^(2*k+1)))
      (fun r => -(r-1)⁻¹) (uIcc (1/2) 1) := by
    intro r hr
    rw [uIcc_of_le (show (1/2:ℝ) ≤ 1 by norm_num)] at hr
    have hrlo : (1/2 : ℝ) ≤ r := hr.1
    have hp : r^(2*k+1) ≠ 0 := pow_ne_zero _ (ne_of_gt (by linarith))
    by_cases h1 : r = 1
    · simp [h1]
    · have hrplus : 1+r ≠ 0 := by linarith
      have hd : 1-r^2 ≠ 0 := by
        intro hh
        have hz : (r-1)*(r+1) = 0 := by nlinarith
        rcases mul_eq_zero.mp hz with h | h
        · apply h1; linarith
        · linarith
      field_simp
      <;> ring
  have hneg := (intervalIntegrable_congr (heq.mono uIoc_subset_uIcc)).mp hprod
  have hinv : IntervalIntegrable (fun r : ℝ => (r-1)⁻¹) volume (1/2) 1 := by
    have hh := hneg.neg
    have hf : -(fun r : ℝ => -(r-1)⁻¹) = (fun r => (r-1)⁻¹) := by funext r; simp
    rw [hf] at hh
    exact hh
  have hn := intervalIntegrable_sub_inv_iff.mp hinv
  norm_num [uIcc_of_le (show (1/2:ℝ) ≤ 1 by norm_num)] at hn