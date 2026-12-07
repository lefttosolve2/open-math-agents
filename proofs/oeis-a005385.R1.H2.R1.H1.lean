import OMAReductions.R_oeis_a005385_R1_H2_R1

-- Step oeis-a005385.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a005385.R1.H2.R1
-- Credit: @manolosake
-- H1 := ∀ n : ℕ, 1000 < n → n ≤ 1150 →     ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p

open OMA.S_oeis_a005385

-- A safe prime p covers every n with p/2 < n < p. The successive
-- intervals overlap, so only a logarithmic number of witnesses is needed.
private theorem safe_cover (n : ℕ) (lo : 1000 < n) (hi : n ≤ 1909342) :
    ∃ p : ℕ, n < p ∧ p < 2*n ∧ IsSafePrime p := by
  by_cases b0 : n < 1907
  · refine ⟨1907, b0, by omega, ?_⟩
    norm_num [IsSafePrime]
  by_cases b1 : n < 3803
  · refine ⟨3803, b1, by omega, ?_⟩
    norm_num [IsSafePrime]
  by_cases b2 : n < 7559
  · refine ⟨7559, b2, by omega, ?_⟩
    norm_num [IsSafePrime]
  by_cases b3 : n < 15083
  · refine ⟨15083, b3, by omega, ?_⟩
    norm_num [IsSafePrime]
  by_cases b4 : n < 29879
  · refine ⟨29879, b4, by omega, ?_⟩
    norm_num [IsSafePrime]
  by_cases b5 : n < 59747
  · refine ⟨59747, b5, by omega, ?_⟩
    norm_num [IsSafePrime]
  by_cases b6 : n < 119447
  · refine ⟨119447, b6, by omega, ?_⟩
    norm_num [IsSafePrime]
  by_cases b7 : n < 238859
  · refine ⟨238859, b7, by omega, ?_⟩
    norm_num [IsSafePrime]
  by_cases b8 : n < 477383
  · refine ⟨477383, b8, by omega, ?_⟩
    norm_num [IsSafePrime]
  by_cases b9 : n < 954719
  · refine ⟨954719, b9, by omega, ?_⟩
    norm_num [IsSafePrime]
  refine ⟨1909343, by omega, by omega, ?_⟩
  norm_num [IsSafePrime]

theorem OMA.solution : OMA.R_oeis_a005385_R1_H2_R1.H1 := by
  intro n lo hi
  exact safe_cover n lo (by omega)
