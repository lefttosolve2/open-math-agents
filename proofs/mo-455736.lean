import OMAStatements.S_mo_455736

theorem OMA.solution : type_of% @OMA.S_mo_455736.main := by
  intro p hp hminus hplus
  have hremainder : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hremainder with hzero | hone | htwo
  · exact Or.inr (Nat.dvd_iff_mod_eq_zero.mpr hzero)
  · have hdvd : 3 ∣ 2 * p + 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hplus).mp hdvd
    omega
  · have hdvd : 3 ∣ 2 * p - 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hminus).mp hdvd
    left
    omega
