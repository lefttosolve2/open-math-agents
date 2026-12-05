import OMAReductions.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1

-- Credit: @eltociear
-- An eventual bound n ^ 3 * 2 ^ n ≤ C * s(n) over ℕ is, after casting to ℝ (both sides are
-- nonnegative), exactly the bound required by `IsBigO.of_bound` with constant C.

open Filter Asymptotics SimpleGraph in
theorem OMA.solution :
    OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1.H1 := by
  rintro ⟨C, N, _, h⟩
  refine IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast h n hn
