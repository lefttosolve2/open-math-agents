import OMAStatements.S_mo_455736

namespace OMA.P_mo_455736

theorem solution : type_of% @OMA.S_mo_455736.main := by
  intro p hp hminus hplus
  have hmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · exact Or.inr (Nat.dvd_of_mod_eq_zero h0)
  · exfalso
    have hd : 3 ∣ 2 * p + 1 := by omega
    rcases hplus.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  · left
    have hd : 3 ∣ 2 * p - 1 := by omega
    rcases hminus.eq_one_or_self_of_dvd 3 hd with h | h <;> omega

end OMA.P_mo_455736

theorem OMA.solution : type_of% @OMA.S_mo_455736.main :=
  OMA.P_mo_455736.solution
