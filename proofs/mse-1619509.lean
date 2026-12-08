import OMAStatements.S_mse_1619509
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1619509.main := by
  have hb : ∀ k : ℕ, 1 ≤ k → 2 * (k : ℝ) ^ k ≤ ((k : ℝ) + 1) ^ k := by
    intro k hk
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have h0 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (k : ℝ) by linarith) k
    rw [mul_one_div_cancel hk'.ne'] at h1
    have h3 : ((k : ℝ) + 1) ^ k = (k : ℝ) ^ k * (1 + 1 / (k : ℝ)) ^ k := by
      rw [← mul_pow, mul_add, mul_one, mul_one_div_cancel hk'.ne']
    rw [h3]
    have h4 : (0 : ℝ) ≤ (k : ℝ) ^ k := by positivity
    nlinarith
  have hmain : ∀ k : ℕ, 1 ≤ k → (k.factorial : ℝ) / (k : ℝ) ^ k ≤ 2 * (1 / 2) ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have e : ((m + 1).factorial : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1) = (m.factorial : ℝ) / ((m : ℝ) + 1) ^ m := by
        rw [Nat.factorial_succ]
        push_cast
        rw [pow_succ]
        have : (m : ℝ) + 1 ≠ 0 := by positivity
        first
        | (field_simp; done)
        | (field_simp; ring)
      rw [e]
      have h2 : (m.factorial : ℝ) / ((m : ℝ) + 1) ^ m ≤ (m.factorial : ℝ) / (2 * (m : ℝ) ^ m) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos two_pos (pow_pos hm' m)) (hb m hm)
      have h3 : (m.factorial : ℝ) / (2 * (m : ℝ) ^ m) = ((m.factorial : ℝ) / (m : ℝ) ^ m) / 2 := by ring
      rw [h3] at h2
      have h4 : (2 : ℝ) * (1 / 2) ^ (m + 1) = (2 * (1 / 2) ^ m) / 2 := by ring
      rw [h4]
      linarith
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 2)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  · exact hmain k (by omega)
