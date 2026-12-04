import OMAStatements.S_arxiv_2207_08423

namespace OMA.P_arxiv_2207_08423

open OMA.S_arxiv_2207_08423 Polynomial

theorem solution : type_of% @OMA.S_arxiv_2207_08423.main := by
  intro n m h a b _ _ hh _ _
  have hsym : ∀ k : ℕ, ∀ x : ℝ, legendre k (1 - x) = (-1 : ℝ) ^ k * legendre k x := by
    intro k x
    dsimp only [legendre]
    rw [sub_sub_cancel]
    exact Polynomial.shiftedLegendre_eval_symm k x
  have ha_eq : (h - a) / (2 * h) = 1 - (h + a) / (2 * h) := by
    field_simp [hh.ne']; ring
  have hb_eq : (h + b) / (2 * h) = 1 - (h - b) / (2 * h) := by
    field_simp [hh.ne']; ring
  dsimp only [kernel]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ha_eq, hb_eq, hsym k ((h + a) / (2 * h)), hsym k ((h - b) / (2 * h))]
  have hsq : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination (2 * (k : ℝ) + 1) * legendre k ((h + a) / (2 * h)) *
    legendre k ((h - b) / (2 * h)) * hsq

end OMA.P_arxiv_2207_08423

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08423.main :=
  OMA.P_arxiv_2207_08423.solution
