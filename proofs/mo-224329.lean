import OMAStatements.S_mo_224329

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_224329.main := by
  intro n hn ζ hζ
  have g (d) (h : d ∣ n ∧ 1 < n / d) := (hζ.pow_of_dvd (by rintro rfl; simp_all) h.1).geom_sum_eq_zero h.2
  have := hζ.ne_zero (by omega)
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · have := g 1 (by norm_num)
    exact ⟨-1, by simp [Finset.sum_range_succ, map_ofNat] at *; grind⟩
  · have := g 2 (by norm_num)
    exact ⟨1, by simp [Finset.sum_range_succ, map_ofNat] at *; grind⟩
  · have := g 1 (by norm_num)
    exact ⟨3 - 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 - 2 * X ^ 5, by simp [Finset.sum_range_succ, map_ofNat] at *; grind⟩
  · have := g 5 (by norm_num)
    have := g 2 (by norm_num)
    exact ⟨-1 + 2 * X ^ 2 - 2 * X ^ 3, by simp [Finset.sum_range_succ, map_ofNat] at *; grind⟩
  · have := g 12 (by norm_num)
    have := g 8 (by norm_num)
    exact ⟨-7 - 2 * X + 8 * X ^ 2 - 2 * X ^ 3 + 8 * X ^ 5 - 4 * X ^ 6 - 6 * X ^ 7, by simp [Finset.sum_range_succ, map_ofNat] at *; grind⟩
