import OMAStatements.S_mse_78689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_78689.main := by
  set P : ℕ → ℝ := fun n => ∏ k ∈ Finset.range n, (1 - 1 / (2 : ℝ) ^ (k + 1)) with hP
  have hfac : ∀ k : ℕ, 0 ≤ 1 - 1 / (2 : ℝ) ^ (k + 1) ∧ 1 - 1 / (2 : ℝ) ^ (k + 1) ≤ 1 := by
    intro k
    have h2 : (2 : ℝ) ≤ 2 ^ (k + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    constructor
    · rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    · have : 0 ≤ 1 / (2 : ℝ) ^ (k + 1) := by positivity
      linarith
  have hanti : Antitone P := by
    apply antitone_nat_of_succ_le
    intro n
    simp only [hP, Finset.prod_range_succ]
    have hnn : 0 ≤ ∏ k ∈ Finset.range n, (1 - 1 / (2 : ℝ) ^ (k + 1)) :=
      Finset.prod_nonneg (fun k _ => (hfac k).1)
    exact mul_le_of_le_one_right hnn (hfac n).2
  have hlow : ∀ n : ℕ, 1 / 4 + 1 / (2 : ℝ) ^ (n + 1 + 1) ≤ P (n + 1) := by
    intro n
    induction n with
    | zero => norm_num [hP, Finset.prod_range_succ]
    | succ m ih =>
      have e : P (m + 1 + 1) = P (m + 1) * (1 - 1 / (2 : ℝ) ^ (m + 1 + 1)) := by
        simp only [hP]
        rw [Finset.prod_range_succ]
      rw [e]
      have hy : 1 / (2 : ℝ) ^ (m + 1 + 1) ≤ 1 / 4 := by
        have h4 : (4 : ℝ) ≤ 2 ^ (m + 1 + 1) := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (m + 1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        exact one_div_le_one_div_of_le (by norm_num) h4
      have hy0 : 0 < 1 / (2 : ℝ) ^ (m + 1 + 1) := by positivity
      have e2 : 1 / (2 : ℝ) ^ (m + 1 + 1 + 1) = (1 / (2 : ℝ) ^ (m + 1 + 1)) / 2 := by
        rw [pow_succ (2 : ℝ) (m + 1 + 1)]
        ring
      rw [e2]
      generalize 1 / (2 : ℝ) ^ (m + 1 + 1) = y at hy hy0 ih ⊢
      nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ 1 - y),
        mul_nonneg hy0.le (by linarith : (0 : ℝ) ≤ 1 / 4 - y)]
  have hbdd : BddBelow (Set.range P) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact Finset.prod_nonneg (fun k _ => (hfac k).1)
  have hall : ∀ n, (1 : ℝ) / 4 ≤ P n := by
    intro n
    rcases n with _ | n
    · norm_num [hP]
    · have h1 := hlow n
      have h2 : (0 : ℝ) < 1 / (2 : ℝ) ^ (n + 1 + 1) := by positivity
      linarith
  exact ⟨⨅ i, P i, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (le_ciInf hall),
    tendsto_atTop_ciInf hanti hbdd⟩
