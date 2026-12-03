import OMAStatements.S_mo_121134
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_121134.main := by
  intro h
  have h2 : IntervalIntegrable (fun k : ℝ => (-(1 + k)) * (1 / (1 - k ^ 2)))
      MeasureTheory.volume (1 / 2) (3 / 2) :=
    h.continuousOn_mul (by fun_prop)
  have h3 : IntervalIntegrable (fun k : ℝ => (k - 1)⁻¹) MeasureTheory.volume (1 / 2) (3 / 2) := by
    refine h2.congr ?_
    intro k hk
    have hk1 : 0 < k := by
      rw [Set.uIoc_of_le (by norm_num)] at hk
      linarith [hk.1]
    by_cases hk2 : k = 1
    · subst hk2; norm_num
    · have : k - 1 ≠ 0 := sub_ne_zero.mpr hk2
      have : 1 - k ^ 2 ≠ 0 := by
        intro h0
        have : (1 - k) * (1 + k) = 0 := by ring_nf; linarith
        rcases mul_eq_zero.mp this with h | h
        · exact hk2 (by linarith)
        · linarith
      field_simp
      ring
  rw [intervalIntegrable_sub_inv_iff] at h3
  rcases h3 with h3 | h3
  · norm_num at h3
  · apply h3
    rw [Set.uIcc_of_le (by norm_num)]
    constructor <;> norm_num

