import OMAStatements.S_oeis_a283431

-- Problem: A283431, the conjecture a(n) = A257564(n+2) fails at n = 5.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! H(5,x) = 32x^5 - 160x^3 + 120x = 8x(4x^4 - 20x^2 + 15), whose zeros in (-1, 1) are 0 and
±r with r = sqrt((5 - sqrt 10)/2) (the other root of 4y^2 - 20y + 15 in y = x^2 is
(5 + sqrt 10)/2 > 1). So a(5) = 3, while A257564(7) = r(3) + r(1) = 1. -/

namespace OMA_A283431_Proof

open OMA.S_oeis_a283431 Polynomial

theorem H5 (x : ℝ) : (H 5).eval x = 32 * x ^ 5 - 160 * x ^ 3 + 120 * x := by
  first
    | (simp only [H, eval_mul, eval_sub, eval_add, eval_X, eval_one, eval_ofNat, eval_natCast]
       push_cast
       ring)
    | (simp [H]
       ring)

theorem a5 : a 5 = 3 := by
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = Real.sqrt 10 := ⟨_, rfl⟩
  have hs2 : s ^ 2 = 10 := by rw [hs_def]; exact Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := by rw [hs_def]; exact Real.sqrt_nonneg _
  have hs3 : 3 < s := by nlinarith
  have hs4 : s < 4 := by nlinarith
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = Real.sqrt ((5 - s) / 2) := ⟨_, rfl⟩
  have hq2 : q ^ 2 = (5 - s) / 2 := by rw [hq_def]; exact Real.sq_sqrt (by linarith)
  have hq0 : 0 ≤ q := by rw [hq_def]; exact Real.sqrt_nonneg _
  have hqpos : 0 < q := by
    rcases hq0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hq2
      linarith
  have hq1 : q < 1 := by nlinarith
  unfold a
  rw [Set.ncard_eq_three]
  refine ⟨0, q, -q, by linarith, by linarith, by linarith, ?_⟩
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, H5]
  constructor
  · rintro ⟨hx1, hx2, hx⟩
    by_cases hx0 : x = 0
    · left
      exact hx0
    · right
      have hfac : 8 * x * ((x ^ 2 - q ^ 2) * (x ^ 2 - (5 + s) / 2)) = 0 := by
        linear_combination (1 / 4 : ℝ) * hx + (-8 * x ^ 3 + 4 * x * (5 + s)) * hq2 - 2 * x * hs2
      have hx2' : x ^ 2 < 1 := by nlinarith
      have hne : x ^ 2 - (5 + s) / 2 ≠ 0 := by
        intro h
        linarith
      have h8 : (8 : ℝ) * x ≠ 0 := by
        intro h
        apply hx0
        linarith
      have hsq : x ^ 2 - q ^ 2 = 0 := by
        rcases mul_eq_zero.1 hfac with h | h
        · exact absurd h h8
        · rcases mul_eq_zero.1 h with h' | h'
          · exact h'
          · exact absurd h' hne
      have hsq' : x ^ 2 = q ^ 2 := by linarith
      exact sq_eq_sq_iff_eq_or_eq_neg.1 hsq'
  · rintro (h | h | h) <;> rw [h]
    · norm_num
    · refine ⟨by linarith, hq1, ?_⟩
      linear_combination (8 * q * (4 * (q ^ 2 + (5 - s) / 2) - 20)) * hq2 + 8 * q * hs2
    · refine ⟨by linarith, by linarith, ?_⟩
      linear_combination (-(8 * q * (4 * (q ^ 2 + (5 - s) / 2) - 20))) * hq2 - 8 * q * hs2

theorem A7 : A257564 7 = 1 := by
  have h : Nat.sqrt 7 = 2 := by
    rw [show (7 : ℕ) = 2 * 2 + 3 by norm_num]
    exact Nat.sqrt_add_eq 2 (by norm_num)
  rw [A257564, h]
  decide

end OMA_A283431_Proof

open OMA.S_oeis_a283431 OMA_A283431_Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283431.main) := by
  intro h
  have h5 := h 5
  rw [a5, show (5 : ℕ) + 2 = 7 by norm_num, A7] at h5
  omega
