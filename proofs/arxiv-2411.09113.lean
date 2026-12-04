import OMAStatements.S_arxiv_2411_09113
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_09113.main := by
  intro a b c ha hb hc hmono hrec k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hsum : ∑ j ∈ Finset.range k, a j ≤ k * (b k + c * k) := by
      have : ∑ j ∈ Finset.range k, a j ≤ ∑ j ∈ Finset.range k, (b k + c * k) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_range] at hj
        have h1 := ih j hj
        have h2 : b j ≤ b k := hmono hj.le
        have h3 : c * (j : ℝ) ≤ c * k := mul_le_mul_of_nonneg_left (by exact_mod_cast hj.le) hc
        linarith
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this; exact this
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hsq : a k ^ 2 ≤ (b k + c * k) ^ 2 := by
      have := hrec k
      have hck : 0 ≤ c * k := mul_nonneg hc hk0
      nlinarith [mul_le_mul_of_nonneg_left hsum hc, hb k, mul_nonneg hck (hb k)]
    have hs : 0 ≤ b k + c * k := by have := hb k; have := mul_nonneg hc hk0; linarith
    nlinarith [ha k]
