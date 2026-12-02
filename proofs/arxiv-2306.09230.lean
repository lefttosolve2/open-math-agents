import OMAStatements.S_arxiv_2306_09230
import Mathlib

open OMA.S_arxiv_2306_09230 Finset

private lemma dimYstar_eq_zero_of_factor {h : ℚ} {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hzero : ((((i : ℚ) - 1) * (1 - (-6 / h)) - 4) *
      (((i : ℚ) - 2) * (1 - (-6 / h)) - 5) *
      (((i : ℚ) - 2) * (1 - (-6 / h)) - 6)) = 0) :
    dimYstar h k = 0 := by
  unfold dimYstar dimY
  have hprod : ∏ j ∈ Icc 1 k,
      (((j : ℚ) - 1) * (1 - (-6 / h)) - 4) * (((j : ℚ) - 2) * (1 - (-6 / h)) - 5) *
        (((j : ℚ) - 2) * (1 - (-6 / h)) - 6) /
        (((j : ℚ) * (1 - (-6 / h)) - 1) * (((j : ℚ) - 1) * (1 - (-6 / h)) - 2)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hi1, hik⟩) ?_
    rw [hzero, zero_div]
  rw [hprod, mul_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_09230.main := by
  refine ⟨⟨dimYstar_eq_zero_of_factor (i := 5) (by omega) (by omega) (by norm_num),
           by unfold dimYstar dimY; simp [Finset.prod_Icc_succ_top, Nat.factorial]; norm_num,
           dimYstar_eq_zero_of_factor (i := 4) (by omega) (by omega) (by norm_num),
           by unfold dimYstar dimY; simp [Finset.prod_Icc_succ_top, Nat.factorial]; norm_num,
           by unfold dimYstar dimY; simp [Finset.prod_Icc_succ_top, Nat.factorial]; norm_num⟩,
          ⟨dimYstar_eq_zero_of_factor (i := 5) (by omega) (by omega) (by norm_num),
           dimYstar_eq_zero_of_factor (i := 6) (by omega) (by omega) (by norm_num),
           dimYstar_eq_zero_of_factor (i := 4) (by omega) (by omega) (by norm_num),
           dimYstar_eq_zero_of_factor (i := 6) (by omega) (by omega) (by norm_num),
           by unfold dimYstar dimY; simp [Finset.prod_Icc_succ_top, Nat.factorial]; norm_num⟩,
          ?_,
          by unfold dimYstar dimY; simp [Finset.prod_Icc_succ_top, Nat.factorial]; norm_num,
          by unfold dimYstar dimY; simp [Finset.prod_Icc_succ_top, Nat.factorial]; norm_num⟩
  intro k hk
  refine ⟨dimYstar_eq_zero_of_factor (i := 5) (by omega) (by omega) (by norm_num),
          dimYstar_eq_zero_of_factor (i := 6) (by omega) (by omega) (by norm_num),
          dimYstar_eq_zero_of_factor (i := 4) (by omega) (by omega) (by norm_num),
          dimYstar_eq_zero_of_factor (i := 6) (by omega) (by omega) (by norm_num),
          dimYstar_eq_zero_of_factor (i := 7) (by omega) (by omega) (by norm_num)⟩
