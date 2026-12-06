import OMAStatements.S_mse_2355413
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2355413.main := by
  intro x h0 hrec
  have hpos : ∀ n, 0 < x n := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [hrec]
      have := one_div_pos.mpr ih
      linarith
  have hmono : Monotone x := by
    refine monotone_nat_of_le_succ (fun n => ?_)
    rw [hrec]
    have := one_div_pos.mpr (hpos n)
    linarith
  have hsq : ∀ n : ℕ, 2 * (n : ℝ) ≤ x n ^ 2 := by
    intro n
    induction n with
    | zero => simpa using sq_nonneg (x 0)
    | succ n ih =>
      rw [hrec]
      have e : x n * (1 / x n) = 1 := mul_one_div_cancel (hpos n).ne'
      push_cast
      nlinarith [sq_nonneg (1 / x n)]
  refine Filter.tendsto_atTop_atTop_of_monotone hmono (fun b => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge (b ^ 2)
  refine ⟨n, ?_⟩
  have h1 := hsq n
  have h2 := hpos n
  have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [sq_nonneg b]
