import OMAStatements.S_mo_345052
import Mathlib

/-!
(1) Taking s = -1 gives p = exp L, hence L = log p; conversely p ^ x = exp (log p * x).
(2) Cast the bounds 10 ^ (n - 1) ≤ p < 10 ^ n to the reals and take logarithms.
(3) From 2 ^ 93 < 10 ^ 28 and 10 ^ 3 < 2 ^ 10 together with the bounds on log 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_345052.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp L
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    constructor
    · intro h
      have h1 := h (-1)
      simp only [neg_neg, one_mul, Real.rpow_one] at h1
      rw [h1, Real.log_exp]
    · rintro rfl s
      rw [Real.rpow_def_of_pos hp0]
      congr 1
      ring
  · intro n p hp hn h1 h2
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h1
    have h1' : (10 : ℝ) ^ m ≤ p := by exact_mod_cast h1
    have h2' : (p : ℝ) < 10 ^ (m + 1) := by exact_mod_cast h2
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    constructor
    · have := Real.log_le_log (by positivity) h1'
      rw [Real.log_pow] at this
      push_cast
      linarith
    · have := Real.log_lt_log hp0 h2'
      rw [Real.log_pow] at this
      push_cast at this ⊢
      linarith
  · have a := Real.log_two_gt_d9
    have b := Real.log_two_lt_d9
    have c := Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) ^ 93 < 10 ^ 28)
    have d := Real.log_lt_log (by norm_num) (by norm_num : (10 : ℝ) ^ 3 < 2 ^ 10)
    rw [Real.log_pow, Real.log_pow] at c d
    push_cast at c d
    constructor
    · linarith
    · linarith
