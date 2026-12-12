import OMAStatements.S_mse_814005
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_814005.main := by
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ, ∀ n : ℕ, P n = ∏ k ∈ Finset.Icc (1 : ℕ) n, ((2 * (k : ℝ) - 1) / (2 * (k : ℝ))) := ⟨_, fun n => rfl⟩
  rw [← hP 999]
  have step : ∀ n : ℕ, P (n + 1) = P n * ((2 * (n : ℝ) + 1) / (2 * n + 2)) := by
    intro n
    rw [hP, hP, Finset.prod_Icc_succ_top (by omega)]
    congr 1
    push_cast
    ring
  have h0 : P 0 = 1 := by rw [hP]; simp
  have key : ∀ n : ℕ, 0 < P n ∧ 1 ≤ P n * ((n : ℝ) + 1) ∧ P n ^ 2 * (2 * (n : ℝ) + 1) ≤ 1 := by
    intro n
    induction n with
    | zero => rw [h0]; norm_num
    | succ m ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [step]
      simp only [Nat.cast_add, Nat.cast_one]
      have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
      have hd : (0:ℝ) < 2 * m + 2 := by linarith
      have hP1 : P m ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg (P m)) hm]
      rw [show P m * ((2 * (m : ℝ) + 1) / (2 * m + 2)) = P m * (2 * m + 1) / (2 * m + 2) by ring]
      refine ⟨by positivity, ?_, ?_⟩
      · rw [div_mul_eq_mul_div, le_div_iff₀ hd]
        nlinarith [mul_nonneg (sub_nonneg.2 h2) (by linarith : (0:ℝ) ≤ 2 * m + 3)]
      · rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ (2 * m + 1) * (2 * m + 3))]
  obtain ⟨h1, h2, h3⟩ := key 999
  norm_num at h2 h3
  constructor
  · nlinarith
  · by_contra hc
    push_neg at hc
    nlinarith [mul_le_mul hc hc (by norm_num) h1.le]
