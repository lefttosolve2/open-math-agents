import OMAStatements.S_mo_376909
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_376909.main := by
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have h0 := hasSum_geometric_two
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have hc2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 hr
  have hc1 := hasSum_choose_mul_geometric_of_norm_lt_one 1 hr
  have hsq : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) 6 := by
    have := ((hc2.mul_left 2).sub (hc1.mul_left 3)).add h0
    have e : (fun n : ℕ => (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) = fun n : ℕ =>
        2 * (((n + 2).choose 2 : ℕ) * (1 / 2 : ℝ) ^ n) -
          3 * (((n + 1).choose 1 : ℕ) * (1 / 2 : ℝ) ^ n) + (1 / 2 : ℝ) ^ n := by
      funext n
      rw [Nat.cast_choose_two, Nat.choose_one_right]
      push_cast
      ring
    have hv : (6 : ℝ) = 2 * (1 / (1 - 1 / 2) ^ (2 + 1)) - 3 * (1 / (1 - 1 / 2) ^ (1 + 1)) + 2 := by
      norm_num
    rw [e, hv]
    exact this
  refine ⟨fun n => (if n = 1 then 3 / 4 else 0) + 1 / 8 * (1 / 2 : ℝ) ^ n, 1, 3 / 2,
    ?_, ?_, ?_, ?_, by norm_num⟩
  · intro n
    dsimp only
    have : 0 < 1 / 8 * (1 / 2 : ℝ) ^ n := by positivity
    split_ifs <;> linarith
  · have := (hasSum_ite_eq 1 (3 / 4 : ℝ)).add (h0.mul_left (1 / 8))
    have hv : (3 / 4 : ℝ) + 1 / 8 * 2 = 1 := by norm_num
    rw [hv] at this
    exact this
  · have := (hasSum_ite_eq 1 (3 / 4 : ℝ)).add (h1.mul_left (1 / 8))
    have e : (fun n : ℕ => (n : ℝ) * ((if n = 1 then 3 / 4 else 0) + 1 / 8 * (1 / 2 : ℝ) ^ n)) =
        fun n : ℕ => (if n = 1 then (3 / 4 : ℝ) else 0) + 1 / 8 * ((n : ℝ) * (1 / 2 : ℝ) ^ n) := by
      funext n
      split_ifs with h
      · subst h; norm_num
      · ring
    have hv : (3 / 4 : ℝ) + 1 / 8 * (1 / 2 / (1 - 1 / 2) ^ 2) = 1 := by norm_num
    rw [hv] at this
    rw [e]
    exact this
  · have := (hasSum_ite_eq 1 (3 / 4 : ℝ)).add (hsq.mul_left (1 / 8))
    have e : (fun n : ℕ => (n : ℝ) ^ 2 * ((if n = 1 then 3 / 4 else 0) + 1 / 8 * (1 / 2 : ℝ) ^ n)) =
        fun n : ℕ => (if n = 1 then (3 / 4 : ℝ) else 0) + 1 / 8 * ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) := by
      funext n
      split_ifs with h
      · subst h; norm_num
      · ring
    have hv : (3 / 2 : ℝ) = 3 / 4 + 1 / 8 * 6 := by norm_num
    rw [e, hv]
    exact this
