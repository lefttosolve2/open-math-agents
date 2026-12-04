import OMAStatements.S_mo_173195
import Mathlib

-- Every factor 1 + 1^(i+1) equals 2, so the n-th term is (2u)^n: a geometric series.

theorem OMA.solution : type_of% @OMA.S_mo_173195.main := by
  intro u hu
  have h : (fun n : ℕ => (1:ℝ)^(n*(n+1)/2) *
      (∏ i ∈ Finset.range n, (1+(1:ℝ)^(i+1))) * u^n) = fun n : ℕ => (2 * u) ^ n := by
    funext n
    simp only [one_pow, one_mul, Finset.prod_const, Finset.card_range]
    rw [mul_pow]
    norm_num
  rw [h]
  exact hasSum_geometric_of_norm_lt_one hu
