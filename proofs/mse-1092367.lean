import OMAStatements.S_mse_1092367
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1092367.main := by
  have key : ∀ n : ℕ, 1 + (n : ℝ) / 2 ≤ ∑ i ∈ Finset.Ioc (0 : ℕ) (2 ^ n), (1 : ℝ) / (i : ℝ) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, show Finset.Ioc (0 : ℕ) 1 = {1} by decide]
      norm_num
    | succ n ih =>
      rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le (2 ^ n)) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))]
      have hc : 2 ^ (n + 1) - 2 ^ n = 2 ^ n := by
        rw [pow_succ]
        omega
      have hterm : ∀ i ∈ Finset.Ioc (2 ^ n : ℕ) (2 ^ (n + 1)), (1 : ℝ) / 2 ^ (n + 1) ≤ 1 / (i : ℝ) := by
        intro i hi
        have h := Finset.mem_Ioc.mp hi
        have hi0 : (0 : ℝ) < i := by
          have : 0 < i := lt_of_le_of_lt (Nat.zero_le _) h.1
          exact_mod_cast this
        apply one_div_le_one_div_of_le hi0
        exact_mod_cast h.2
      have hb : (1 : ℝ) / 2 ≤ ∑ i ∈ Finset.Ioc (2 ^ n : ℕ) (2 ^ (n + 1)), (1 : ℝ) / (i : ℝ) := by
        refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hterm)
        rw [Finset.sum_const, Nat.card_Ioc, hc, nsmul_eq_mul]
        push_cast
        rw [pow_succ]
        field_simp
      push_cast
      linarith
  intro n
  have e : Finset.Icc (1 : ℕ) (2 ^ n) = Finset.Ioc (0 : ℕ) (2 ^ n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  rw [ge_iff_le, e]
  exact key n
