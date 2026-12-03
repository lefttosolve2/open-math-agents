import OMAStatements.S_mo_151747

namespace OMA.P_mo_151747

open OMA.S_mo_151747

theorem solution : ∀ (b x : ℂ), let c := b - 3/2
  c ≠ 0 → c+1 ≠ 0 → c+2 ≠ 0 → c+3 ≠ 0 →
  trunc (-2) b c (4*x*(1-x)) 3 = trunc (-4) (2*b) c x 5 := by
  intro b x c hc0 hc1 hc2 hc3
  dsimp only [trunc, rising]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, Nat.factorial]
  push_cast
  field_simp [hc0, hc1, hc2, hc3]
  dsimp only [c]
  ring

end OMA.P_mo_151747

theorem OMA.solution : type_of% @OMA.S_mo_151747.main := OMA.P_mo_151747.solution
