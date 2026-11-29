import OMAStatements.S_mo_227716

-- Problem: mo-227716
-- Credit: @Kaarssteun

theorem mo227716_pent_mono (a b : ℕ) (h : a ≤ b) :
    OMA.S_mo_227716.pent a ≤ OMA.S_mo_227716.pent b := by
  unfold OMA.S_mo_227716.pent
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem OMA.solution : type_of% @OMA.S_mo_227716.main := by
  refine ⟨by decide, by decide, ?_⟩
  intro N m hN hm h
  by_cases hm15 : 15 ≤ m
  · have h1 := mo227716_pent_mono 15 m hm15
    have h2 : OMA.S_mo_227716.pent 15 = 330 := by decide
    omega
  · by_cases hN6 : 6 ≤ N
    · have a1 := mo227716_pent_mono 6 N hN6
      have a2 := mo227716_pent_mono 7 (N + 1) (by omega)
      have a3 := mo227716_pent_mono 8 (N + 2) (by omega)
      have a4 := mo227716_pent_mono 9 (N + 3) (by omega)
      have b1 : OMA.S_mo_227716.pent 6 = 51 := by decide
      have b2 : OMA.S_mo_227716.pent 7 = 70 := by decide
      have b3 : OMA.S_mo_227716.pent 8 = 92 := by decide
      have b4 : OMA.S_mo_227716.pent 9 = 117 := by decide
      omega
    · have hN5 : N ≤ 5 := by omega
      have hm14 : m ≤ 14 := by omega
      interval_cases N <;> interval_cases m <;> revert h <;> decide
