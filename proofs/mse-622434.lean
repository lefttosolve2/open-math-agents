import OMAStatements.S_mse_622434

theorem OMA.solution : type_of% @OMA.S_mse_622434.main := by
  intro a h
  rcases h with ⟨ha, -, -, ⟨d, hd⟩, -⟩
  revert ha d
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha d hd
    have hd2 : d = 2 * (d / 2) := by
      rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
      · omega
      · exfalso
        have hsq : d = 2 * (d / 2) + 1 := by omega
        have : d ^ 2 = 4 * (d / 2) ^ 2 + 4 * (d / 2) + 1 := by nlinarith
        omega
    set k := d / 2
    have ha_eq : a ^ 2 = k ^ 2 + k ^ 2 := by nlinarith
    have ha2 : a = 2 * (a / 2) := by
      rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
      · omega
      · exfalso
        have hsq : a = 2 * (a / 2) + 1 := by omega
        have : a ^ 2 = 4 * (a / 2) ^ 2 + 4 * (a / 2) + 1 := by nlinarith
        omega
    set m := a / 2
    have hm_pos : 0 < m := by omega
    have hm_lt : m < a := by omega
    have hk_eq : k ^ 2 = m ^ 2 + m ^ 2 := by nlinarith
    exact ih m hm_lt hm_pos k hk_eq
