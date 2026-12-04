import OMAStatements.S_mo_376909
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_376909.main := by
  have hr : ‖(1 / 4 : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos] <;> norm_num
  have h0 : HasSum (fun n : ℕ => ((n + 0).choose 0 : ℝ) * (1 / 4 : ℝ) ^ n)
      (1 / (1 - 1 / 4) ^ (0 + 1)) :=
    hasSum_choose_mul_geometric_of_norm_lt_one 0 hr
  have h1 : HasSum (fun n : ℕ => ((n + 1).choose 1 : ℝ) * (1 / 4 : ℝ) ^ n)
      (1 / (1 - 1 / 4) ^ (1 + 1)) :=
    hasSum_choose_mul_geometric_of_norm_lt_one 1 hr
  have h2 : HasSum (fun n : ℕ => ((n + 2).choose 2 : ℝ) * (1 / 4 : ℝ) ^ n)
      (1 / (1 - 1 / 4) ^ (2 + 1)) :=
    hasSum_choose_mul_geometric_of_norm_lt_one 2 hr
  have c2 : ∀ n : ℕ, ((n + 2).choose 2 : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
    intro n
    rw [Nat.cast_choose_two]
    push_cast
    ring
  refine ⟨fun n => if n = 0 then 1 / 4 else (9 / 16) * (1 / 4 : ℝ) ^ (n - 1), 1, 5 / 3,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp only
    split_ifs <;> positivity
  · apply (hasSum_nat_add_iff' 1).mp
    have key := h0.mul_left (9 / 16 : ℝ)
    convert! key using 1
    · funext n
      simp
    · norm_num
  · apply (hasSum_nat_add_iff' 1).mp
    have key := h1.mul_left (9 / 16 : ℝ)
    convert! key using 1
    · funext n
      simp
      ring
    · norm_num
  · apply (hasSum_nat_add_iff' 1).mp
    have key := ((h2.mul_left (2 : ℝ)).sub h1).mul_left (9 / 16 : ℝ)
    convert! key using 1
    · funext n
      simp [c2]
      ring
    · norm_num
  · norm_num
