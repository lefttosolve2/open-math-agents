import OMAStatements.S_mo_121134

open MeasureTheory Set
namespace D7Interval

theorem whole : type_of% @OMA.S_mo_121134.main := by
  intro h
  have hm : IntervalIntegrable (fun k : ℝ => -(k+1) * (1/(1-k^2)))
      volume (1/2) (3/2) := h.continuousOn_mul (by fun_prop)
  have hi : IntervalIntegrable (fun k : ℝ => (k-1)⁻¹) volume (1/2) (3/2) := by
    apply hm.congr
    intro k hk
    rw [uIoc_of_le (by norm_num : (1/2 : ℝ) ≤ 3/2)] at hk
    change -(k+1) * (1/(1-k^2)) = (k-1)⁻¹
    by_cases hk1 : k = 1
    · simp [hk1]
    · have hp : k+1 ≠ 0 := by linarith [hk.1]
      have hn : k-1 ≠ 0 := sub_ne_zero.mpr hk1
      have hd : 1-k^2 ≠ 0 := by
        rw [show (1 : ℝ)-k^2 = -(k+1)*(k-1) by ring]
        exact mul_ne_zero (neg_ne_zero.mpr hp) hn
      field_simp
      <;> ring
  rcases (intervalIntegrable_sub_inv_iff (a := (1/2 : ℝ)) (b := 3/2) (c := 1)).mp hi with heq | hnot
  · norm_num at heq
  · apply hnot
    rw [uIcc_of_le (by norm_num : (1/2 : ℝ) ≤ 3/2)]
    constructor <;> norm_num

end D7Interval

theorem OMA.solution : type_of% @OMA.S_mo_121134.main := D7Interval.whole
