import OMAReductions.R_oeis_a339929_R1_H2_R1

-- Credit: @eltociear
-- Given ε > 0 pick k with k ε > 1 and the threshold B for k (raised to at least 1 so a n > 0).
-- Then k/(k+1) ≤ a (n+1) / a n ≤ (k+1)/k, and both ends are within ε of 1.

open OMA.S_oeis_a339929 in
theorem OMA.solution : OMA.R_oeis_a339929_R1_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkε : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
  have hk1 : 1 ≤ k := by
    by_contra hc
    have : k = 0 := by omega
    subst this
    simp at hkε
    linarith
  obtain ⟨B, hB⟩ := h k hk1
  refine ⟨max B 1, fun n h1 h2 => ?_⟩
  obtain ⟨u, v⟩ := hB n (le_trans (le_max_left _ _) h1) (le_trans (le_max_left _ _) h2)
  have hpos : (0 : ℝ) < a n := by
    exact_mod_cast lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) h1)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have u' : (k : ℝ) * a (n + 1) ≤ (k + 1) * a n := by exact_mod_cast u
  have v' : (k : ℝ) * a n ≤ (k + 1) * a (n + 1) := by exact_mod_cast v
  have hp1 := mul_pos hpos hε
  have hp2 := mul_pos hpos (sub_pos.mpr hkε)
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hpos]
    have : ((k : ℝ) + 1) * ((-ε + 1) * a n) ≤ ((k : ℝ) + 1) * a (n + 1) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  · rw [sub_le_iff_le_add, div_le_iff₀ hpos]
    have : (k : ℝ) * a (n + 1) ≤ (k : ℝ) * ((ε + 1) * a n) := by nlinarith
    exact le_of_mul_le_mul_left this hkpos
