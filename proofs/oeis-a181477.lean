import OMAStatements.S_oeis_a181477

open OMA.S_oeis_a181477

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a181477.main) := by
  intro h
  have h1 : a (1 - 1) = monomials 1 := h 1 Nat.zero_lt_one
  have ha : a 0 = 1 := rfl
  have hm : monomials 1 = 5 := rfl
  rw [Nat.sub_self, ha, hm] at h1
  injection h1 with h2
  cases h2
