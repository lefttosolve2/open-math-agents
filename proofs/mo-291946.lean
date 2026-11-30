import OMAStatements.S_mo_291946

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_291946.main := by
  intro z
  let f : ℕ → ℚ := fun k => ((2 * z).choose k : ℚ)
  have hlow : (∑ k ∈ Icc 1 z, f (z - k)) = ∑ k ∈ range z, f k := by
    rw [show Icc 1 z = Ico 1 (z + 1) by
      ext k
      simp only [mem_Icc, mem_Ico]
      omega]
    rw [sum_Ico_reflect f 1 (n := z) (by omega)]
    simp [Nat.Ico_zero_eq_range]
  have hhigh : (∑ k ∈ Ico (z + 1) (2 * z + 1), f k) = ∑ k ∈ range z, f k := by
    have hreflect := sum_Ico_reflect f 0 (m := z) (n := 2 * z) (by omega)
    rw [show 2 * z + 1 - z = z + 1 by omega, Nat.sub_zero,
      Nat.Ico_zero_eq_range] at hreflect
    rw [← hreflect]
    apply sum_congr rfl
    intro k hk
    dsimp only [f]
    exact_mod_cast Nat.choose_symm (show k ≤ 2 * z by
      have := mem_range.mp hk
      omega)
  have hfull : (∑ k ∈ range (2 * z + 1), f k) = 4 ^ z := by
    have h : (∑ k ∈ range (2 * z + 1), f k) = (2 : ℚ) ^ (2 * z) := by
      dsimp only [f]
      exact_mod_cast Nat.sum_range_choose (2 * z)
    rw [h, pow_mul]
    norm_num
  change (∑ k ∈ Icc 1 z, f (z - k)) = (4 ^ z - f z) / 2
  have hsplit := sum_range_add_sum_Ico f (show z + 1 ≤ 2 * z + 1 by omega)
  rw [sum_range_succ, hhigh, hfull] at hsplit
  rw [hlow]
  linarith
