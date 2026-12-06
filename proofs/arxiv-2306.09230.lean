import OMAStatements.S_arxiv_2306_09230
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_09230.main := by
  have key : ∀ (h : ℚ) (i k : ℕ), 1 ≤ i → i ≤ k →
      (((i : ℚ) - 1) * (1 - (-6 / h)) - 4) * (((i : ℚ) - 2) * (1 - (-6 / h)) - 5) *
        (((i : ℚ) - 2) * (1 - (-6 / h)) - 6) = 0 →
      OMA.S_arxiv_2306_09230.dimYstar h k = 0 := by
    intro h i k h1 h2 h0
    unfold OMA.S_arxiv_2306_09230.dimYstar OMA.S_arxiv_2306_09230.dimY
    rw [Finset.prod_eq_zero (i := i) (Finset.mem_Icc.2 ⟨h1, h2⟩) (by beta_reduce; rw [h0, zero_div]),
      mul_zero]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, fun k hk =>
    ⟨key 9 5 k (by norm_num) (by omega) (by norm_num),
     key 12 6 k (by norm_num) (by omega) (by norm_num),
     key 18 4 k (by norm_num) (by omega) (by norm_num),
     key 24 6 k (by norm_num) (by omega) (by norm_num),
     key 30 7 k (by norm_num) (by omega) (by norm_num)⟩, ?_, ?_⟩
  all_goals first
    | decide +kernel
    | (simp only [OMA.S_arxiv_2306_09230.dimYstar, OMA.S_arxiv_2306_09230.dimY,
        Finset.prod_Icc_succ_top, Nat.factorial]; norm_num [Finset.prod_Icc_succ_top])
