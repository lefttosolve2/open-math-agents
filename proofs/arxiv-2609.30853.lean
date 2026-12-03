import OMAStatements.S_arxiv_2609_30853

namespace OMA.P_arxiv_2609_30853

open OMA.S_arxiv_2609_30853

theorem solution : ∀ (e : ℕ → ℝ),
    (∀ n, 0 ≤ e n) → e 0 ≤ (2 : ℝ)^(-20 : ℤ) →
    (∀ n, e (n + 1) ≤ 4 * (e n)^2) →
    ∀ n, e n ≤ (1 / 2 : ℝ)^n * e 0 := by
  intro e hnn h0 hrec n
  have h0_le : e 0 ≤ 1 / 8 := le_trans h0 (by norm_num)
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hen_le : e n ≤ 1 / 8 := by
      calc e n ≤ (1 / 2 : ℝ) ^ n * e 0 := ih
        _ ≤ 1 * (1 / 8) := mul_le_mul hpow h0_le (hnn 0) zero_le_one
        _ = 1 / 8 := one_mul _
    calc e (n + 1) ≤ 4 * (e n) ^ 2 := hrec n
      _ = (4 * e n) * e n := by ring
      _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ n * e 0) :=
          mul_le_mul (by linarith) ih (hnn n) (by norm_num)
      _ = (1 / 2 : ℝ) ^ (n + 1) * e 0 := by rw [pow_succ']; ring

end OMA.P_arxiv_2609_30853

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30853.main := OMA.P_arxiv_2609_30853.solution
