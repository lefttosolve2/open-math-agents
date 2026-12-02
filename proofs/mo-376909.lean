import OMAStatements.S_mo_376909
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_376909.main := by
  have hr : ‖(1/2 : ℝ)‖ < 1 := by norm_num
  have G : HasSum (fun n : ℕ => (1/2 : ℝ) ^ n) 2 := by
    have := hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
    have e : (1 - 1/2 : ℝ)⁻¹ = 2 := by norm_num
    rw [e] at this; exact this
  have N : HasSum (fun n : ℕ => (n : ℝ) * (1/2 : ℝ) ^ n) 2 := by
    have := hasSum_coe_mul_geometric_of_norm_lt_one hr
    have e : (1/2 : ℝ) / (1 - 1/2) ^ 2 = 2 := by norm_num
    rw [e] at this; exact this
  have C : HasSum (fun n : ℕ => (((n + 2).choose 2 : ℕ) : ℝ) * (1/2 : ℝ) ^ n) 8 := by
    have := hasSum_choose_mul_geometric_of_norm_lt_one 2 hr
    have e : (1 : ℝ) / (1 - 1/2) ^ (2 + 1) = 8 := by norm_num
    rw [e] at this; exact this
  have S : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * (1/2 : ℝ) ^ n) 6 := by
    have := ((C.mul_left 2).sub (N.mul_left 3)).sub (G.mul_left 2)
    have e : (2 * 8 - 3 * 2 - 2 * 2 : ℝ) = 6 := by norm_num
    rw [e] at this
    have ef : (fun b : ℕ => 2 * ((((b + 2).choose 2 : ℕ) : ℝ) * (1 / 2) ^ b) - 3 * ((b : ℝ) * (1 / 2) ^ b)
        - 2 * (1 / 2 : ℝ) ^ b) = (fun n : ℕ => (n : ℝ) ^ 2 * (1/2 : ℝ) ^ n) := by
      funext n
      rw [Nat.cast_choose_two]
      push_cast
      ring
    rw [ef] at this; exact this
  have D : HasSum (fun n : ℕ => if n = 1 then (3/4 : ℝ) else 0) (3/4) := hasSum_ite_eq 1 _
  have D1 : HasSum (fun n : ℕ => (n : ℝ) * (if n = 1 then (3/4 : ℝ) else 0)) (3/4) := by
    have ef : (fun n : ℕ => (n : ℝ) * (if n = 1 then (3/4 : ℝ) else 0))
        = (fun n : ℕ => if n = 1 then (3/4 : ℝ) else 0) := by
      funext n; split_ifs with h <;> simp [h]
    rw [ef]; exact D
  have D2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * (if n = 1 then (3/4 : ℝ) else 0)) (3/4) := by
    have ef : (fun n : ℕ => (n : ℝ) ^ 2 * (if n = 1 then (3/4 : ℝ) else 0))
        = (fun n : ℕ => if n = 1 then (3/4 : ℝ) else 0) := by
      funext n; split_ifs with h <;> simp [h]
    rw [ef]; exact D
  refine ⟨fun n => (1/2 : ℝ) ^ n / 8 + (if n = 1 then 3/4 else 0), 1, 3/2, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have : (0 : ℝ) < (1/2) ^ n / 8 := by positivity
    have : (0 : ℝ) ≤ (if n = 1 then 3/4 else 0) := by split_ifs <;> norm_num
    linarith
  · have := (G.div_const 8).add D
    have e : (2 / 8 + 3 / 4 : ℝ) = 1 := by norm_num
    rw [e] at this; exact this
  · have := (N.div_const 8).add D1
    have e : (2 / 8 + 3 / 4 : ℝ) = 1 := by norm_num
    rw [e] at this
    have ef : (fun n : ℕ => (n : ℝ) * (1/2 : ℝ) ^ n / 8 + (n : ℝ) * (if n = 1 then (3/4 : ℝ) else 0))
        = (fun n : ℕ => (n : ℝ) * ((1/2 : ℝ) ^ n / 8 + (if n = 1 then 3/4 else 0))) := by
      funext n; ring
    rw [ef] at this; exact this
  · have := (S.div_const 8).add D2
    have e : (6 / 8 + 3 / 4 : ℝ) = 3/2 := by norm_num
    rw [e] at this
    have ef : (fun n : ℕ => (n : ℝ) ^ 2 * (1/2 : ℝ) ^ n / 8 + (n : ℝ) ^ 2 * (if n = 1 then (3/4 : ℝ) else 0))
        = (fun n : ℕ => (n : ℝ) ^ 2 * ((1/2 : ℝ) ^ n / 8 + (if n = 1 then 3/4 else 0))) := by
      funext n; ring
    rw [ef] at this; exact this
  · norm_num
