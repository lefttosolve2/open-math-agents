import OMAStatements.S_arxiv_2609_08431

open OMA.S_arxiv_2609_08431

namespace OMA.P_arxiv_2609_08431
end OMA.P_arxiv_2609_08431

/-- c_2(AB) = c_0(A) c_2(B) + c_1(A) c_1(B) + c_2(A) c_0(B), and the last two terms vanish. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_08431.main := by
  intro R _ A B h0 h1
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, h0, h1]
