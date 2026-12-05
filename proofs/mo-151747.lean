import OMAStatements.S_mo_151747
open OMA.S_mo_151747

theorem OMA.solution : type_of% @OMA.S_mo_151747.main := by
  intro b x c h0 h1 h2 h3
  simp only [trunc, rising, Finset.sum_range_succ, Finset.prod_range_succ, Finset.sum_range_zero, Finset.prod_range_zero, Nat.factorial, Nat.cast_ofNat]
  norm_num1
  field_simp [h0, h1, h2, h3]
  dsimp [c]
  <;> ring