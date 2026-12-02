import OMAStatements.S_mo_376909
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_376909.main := by
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hg : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := hasSum_geometric_two
  have hg1 : HasSum (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) 2 := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one hr
    have e : (1 / 2 : ℝ) / (1 - 1 / 2) ^ 2 = 2 := by norm_num
    rw [e] at h
    exact h
  have hg2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) 6 := by
    have hc := hasSum_choose_mul_geometric_of_norm_lt_one 2 hr
    have h := ((hc.mul_left 2).sub (hg1.mul_left 3)).sub (hg.mul_left 2)
    have e : 2 * (1 / (1 - 1 / 2 : ℝ) ^ (2 + 1)) - 3 * 2 - 2 * 2 = 6 := by norm_num
    rw [e] at h
    have hf : (fun n : ℕ => (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) = fun b : ℕ =>
        2 * (((b + 2).choose 2 : ℝ) * (1 / 2) ^ b) - 3 * ((b : ℝ) * (1 / 2) ^ b)
          - 2 * (1 / 2) ^ b := by
      funext n
      rw [Nat.cast_choose_two]
      push_cast
      ring
    rw [hf]
    exact h
  have hp0 : HasSum (fun n : ℕ => (if n = 1 then (3 / 4 : ℝ) else 0) + 1 / 8 * (1 / 2 : ℝ) ^ n)
      1 := by
    have h := (hasSum_ite_eq 1 (3 / 4 : ℝ)).add (hg.mul_left (1 / 8))
    have e : (3 / 4 : ℝ) + 1 / 8 * 2 = 1 := by norm_num
    rw [e] at h
    exact h
  have hp1 : HasSum (fun n : ℕ => (n : ℝ)
      * ((if n = 1 then (3 / 4 : ℝ) else 0) + 1 / 8 * (1 / 2 : ℝ) ^ n)) 1 := by
    have h := (hasSum_ite_eq 1 (3 / 4 : ℝ)).add (hg1.mul_left (1 / 8))
    have e : (3 / 4 : ℝ) + 1 / 8 * 2 = 1 := by norm_num
    rw [e] at h
    have hf : (fun n : ℕ => (n : ℝ)
        * ((if n = 1 then (3 / 4 : ℝ) else 0) + 1 / 8 * (1 / 2 : ℝ) ^ n))
        = fun n : ℕ => (if n = 1 then (3 / 4 : ℝ) else 0) + 1 / 8 * ((n : ℝ) * (1 / 2) ^ n) := by
      funext n
      by_cases hn : n = 1
      · simp only [hn, if_true]
        push_cast
        ring
      · simp only [hn, if_false]
        ring
    rw [hf]
    exact h
  have hp2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2
      * ((if n = 1 then (3 / 4 : ℝ) else 0) + 1 / 8 * (1 / 2 : ℝ) ^ n)) (3 / 2) := by
    have h := (hasSum_ite_eq 1 (3 / 4 : ℝ)).add (hg2.mul_left (1 / 8))
    have e : (3 / 4 : ℝ) + 1 / 8 * 6 = 3 / 2 := by norm_num
    rw [e] at h
    have hf : (fun n : ℕ => (n : ℝ) ^ 2
        * ((if n = 1 then (3 / 4 : ℝ) else 0) + 1 / 8 * (1 / 2 : ℝ) ^ n))
        = fun n : ℕ => (if n = 1 then (3 / 4 : ℝ) else 0)
          + 1 / 8 * ((n : ℝ) ^ 2 * (1 / 2) ^ n) := by
      funext n
      by_cases hn : n = 1
      · simp only [hn, if_true]
        push_cast
        ring
      · simp only [hn, if_false]
        ring
    rw [hf]
    exact h
  refine ⟨fun n => (if n = 1 then (3 / 4 : ℝ) else 0) + 1 / 8 * (1 / 2 : ℝ) ^ n, 1, 3 / 2,
    fun n => ?_, hp0, hp1, hp2, by norm_num⟩
  refine add_pos_of_nonneg_of_pos ?_ (by positivity)
  split_ifs <;> norm_num
