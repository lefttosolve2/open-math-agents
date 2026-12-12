import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_b_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1209_erdos_1209_parts_iii_b_R1_H2_R1.H1 := by
  intro p j hp hlarge a ha
  have hu : IsUnit a := by
    apply isUnit_iff_dvd_one.mpr
    exact ha ▸ dvd_pow_self a (by positivity : (2 : ℕ) ^ j ≠ 0)
  have he : a ^ Nat.totient (p ^ 2) = 1 := by
    simpa only [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] using congrArg (fun u : (ZMod (p ^ 2))ˣ => (u : ZMod (p ^ 2)))
      (ZMod.pow_totient hu.unit)
  rw [Nat.totient_prime_pow_succ hp 1, pow_one] at he
  have hc : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))
  have ho : Nat.Coprime (orderOf a) p :=
    Nat.Coprime.of_dvd_left (orderOf_dvd_of_pow_eq_one ha) (hc.pow_left j)
  exact orderOf_dvd_iff_pow_eq_one.mp (ho.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one he))
