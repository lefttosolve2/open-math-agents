import OMAStatements.S_mo_129138
import Mathlib

/-!
The series is z times the geometric series, whose sum is (1-z)⁻¹. For injectivity, clearing
denominators (1-z and 1-w are nonzero since the norms are below 1) gives z(1-w) = w(1-z), i.e. z = w.
-/

theorem OMA.solution : type_of% @OMA.S_mo_129138.main := by
  constructor
  · intro z hz
    have h := (hasSum_geometric_of_norm_lt_one hz).mul_left z
    rw [div_eq_mul_inv, ← h.tsum_eq]
    exact tsum_congr (fun n => pow_succ' z n)
  · intro z w hz hw h
    have hz1 : 1 - z ≠ 0 := by
      intro h0
      have e : z = 1 := by linear_combination -h0
      rw [e, norm_one] at hz
      exact lt_irrefl _ hz
    have hw1 : 1 - w ≠ 0 := by
      intro h0
      have e : w = 1 := by linear_combination -h0
      rw [e, norm_one] at hw
      exact lt_irrefl _ hw
    rw [div_eq_div_iff hz1 hw1] at h
    linear_combination h
