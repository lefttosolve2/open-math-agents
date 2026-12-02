import OMAStatements.S_arxiv_2306_09230
import Mathlib

/-!
The finitely many listed values are evaluated in `ℚ` by `decide`. For `k ≥ 7` the product
contains a vanishing factor: at `i = 5, 6, 4, 6, 7` for `h = 9, 12, 18, 24, 30` respectively.
-/

open OMA.S_arxiv_2306_09230

theorem arxiv230609230_vanish (h : ℚ) (i₀ k : ℕ) (hi : 1 ≤ i₀) (hk : i₀ ≤ k)
    (h0 : (((i₀ : ℚ) - 1) * (1 - (-6 / h)) - 4) * (((i₀ : ℚ) - 2) * (1 - (-6 / h)) - 5) *
        (((i₀ : ℚ) - 2) * (1 - (-6 / h)) - 6) = 0) : dimYstar h k = 0 := by
  unfold dimYstar dimY
  rw [Finset.prod_eq_zero (i := i₀) (Finset.mem_Icc.mpr ⟨hi, hk⟩) (by rw [h0, zero_div]),
    mul_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_09230.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals try (unfold dimYstar dimY; decide +kernel)
  intro k hk
  refine ⟨arxiv230609230_vanish 9 5 k (by norm_num) (by omega) (by norm_num),
    arxiv230609230_vanish 12 6 k (by norm_num) (by omega) (by norm_num),
    arxiv230609230_vanish 18 4 k (by norm_num) (by omega) (by norm_num),
    arxiv230609230_vanish 24 6 k (by norm_num) (by omega) (by norm_num),
    arxiv230609230_vanish 30 7 k (by norm_num) (by omega) (by norm_num)⟩
