import OMAStatements.S_mo_151747

open OMA.S_mo_151747

theorem OMA.solution : type_of% @OMA.S_mo_151747.main := by
  intro b x
  let c : ℂ := b - 3/2
  change c ≠ 0 → c+1 ≠ 0 → c+2 ≠ 0 → c+3 ≠ 0 →
    trunc (-2) b c (4*x*(1-x)) 3 = trunc (-4) (2*b) c x 5
  intro hc h₁ h₂ h₃
  norm_num [trunc, rising, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]
  field_simp [hc, h₁, h₂, h₃]
  dsimp [c]
  ring
