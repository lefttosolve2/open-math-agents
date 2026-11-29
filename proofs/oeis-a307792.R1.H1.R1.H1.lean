import OMAReductions.R_oeis_a307792_R1_H1_R1

private theorem triangle_last_digit (n : ℕ) (hmod : n % 5 = 4)
    (hprod : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : n = 1 := by
  let t := n * (n + 1) / 2
  change (Nat.digits 10 t).prod = n at hprod
  by_cases ht : t = 0
  · simpa [ht] using hprod.symm
  have h2 : 2 ∣ n * (n + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self n)
  have h5succ : 5 ∣ n + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h5mul : 5 ∣ n * (n + 1) := dvd_mul_of_dvd_right h5succ n
  have h5t : 5 ∣ t :=
    (Nat.dvd_div_iff_mul_dvd h2).mpr
      ((by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2 h5mul)
  have hlast : t % 10 ∈ Nat.digits 10 t := by
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero ht)]
    simp
  have hdigit : 5 ∣ t % 10 := (Nat.dvd_mod_iff (by decide : 5 ∣ 10)).mpr h5t
  have h5n : 5 ∣ n := hprod ▸ hdigit.trans (List.dvd_prod hlast)
  have hnmod := Nat.mod_eq_zero_of_dvd h5n
  omega

theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R1.H1 := by
  intro u v w
  exact triangle_last_digit (2 ^ u * 3 ^ v * 7 ^ w)
