import OMAStatements.S_arxiv_2207_08423
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08423.main := by
  intro n m h a b hn hm hh ha hb
  have hh' : (2 * h) ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt hh)
  have key : ∀ k : ℕ, OMA.S_arxiv_2207_08423.legendre k ((h - a) / (2 * h)) *
      OMA.S_arxiv_2207_08423.legendre k ((h + b) / (2 * h)) =
      OMA.S_arxiv_2207_08423.legendre k ((h - b) / (2 * h)) *
      OMA.S_arxiv_2207_08423.legendre k ((h + a) / (2 * h)) := by
    intro k
    unfold OMA.S_arxiv_2207_08423.legendre
    have e1 : 1 - (h - b) / (2 * h) = (h + b) / (2 * h) := by
      rw [eq_div_iff hh', sub_mul, div_mul_cancel₀ _ hh']; ring
    have e2 : 1 - (h + a) / (2 * h) = (h - a) / (2 * h) := by
      rw [eq_div_iff hh', sub_mul, div_mul_cancel₀ _ hh']; ring
    rw [e1, e2]
    rw [Polynomial.shiftedLegendre_eval_symm k ((h + b) / (2 * h)),
      Polynomial.shiftedLegendre_eval_symm k ((h - a) / (2 * h))]
    have hs : ((-1 : ℝ) ^ k) * ((-1) ^ k) = 1 := by
      rw [← mul_pow]; simp
    linear_combination (-(Polynomial.aeval (1 - (h - a) / (2 * h)) (Polynomial.shiftedLegendre k)) * (Polynomial.aeval (1 - (h + b) / (2 * h)) (Polynomial.shiftedLegendre k))) * hs
  unfold OMA.S_arxiv_2207_08423.kernel
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc, mul_assoc, key k]
