import OMAStatements.S_mse_2067233
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2067233.main := by
  have main : ∀ r : ℝ, ∃ x y z : ℝ, x + y + z = r ∧ x * y * z = r := by
    intro r
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = |r| + 1 := ⟨_, rfl⟩
    have hr1 : r ≤ |r| := le_abs_self r
    have hr2 : -r ≤ |r| := neg_le_abs r
    have ha1 : 1 ≤ a := by have := abs_nonneg r; linarith
    have hc : ContinuousOn (fun t : ℝ => t ^ 2 * (r - 2 * t) - r) (Set.Icc (-a) a) := by fun_prop
    have h1 : a ^ 2 * (r - 2 * a) - r ≤ 0 := by
      have : a ^ 2 * (r - 2 * a) ≤ a ^ 2 * (-1) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg a)
      nlinarith
    have h2 : 0 ≤ (-a) ^ 2 * (r - 2 * -a) - r := by
      have : a ^ 2 * 1 ≤ a ^ 2 * (r + 2 * a) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg a)
      nlinarith
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (show -a ≤ a by linarith) hc ⟨h1, h2⟩
    have ht' : t ^ 2 * (r - 2 * t) - r = 0 := ht
    exact ⟨t, t, r - 2 * t, by ring, by linear_combination ht'⟩
  exact ⟨main 1, main⟩
