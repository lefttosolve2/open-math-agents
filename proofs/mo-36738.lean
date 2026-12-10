import OMAStatements.S_mo_36738
-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_36738.main := by
  intro n hn
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have hdv : n / n.minFac = m := Nat.div_eq_of_eq_mul_right hp.pos hm
  have hmin : n.minFac ∣ n := Nat.minFac_dvd n
  rw [hdv]
  generalize n.minFac = p at *
  constructor
  · rintro (hnp | ⟨a, b, ha, hb, hab⟩)
    · have hpn : p = n := (Nat.prime_dvd_prime_iff_eq hp hnp).1 hmin
      left
      subst hpn
      have : p * m = p * 1 := by rw [← hm]; ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    · have hd2 : p ∣ a * b := hab ▸ hmin
      rcases (Nat.Prime.dvd_mul hp).1 hd2 with h | h
      · have hpa : p = a := (Nat.prime_dvd_prime_iff_eq hp ha).1 h
        subst hpa
        right
        have : p * m = p * b := by rw [← hm, hab]
        rw [Nat.eq_of_mul_eq_mul_left hp.pos this]; exact hb
      · have hpb : p = b := (Nat.prime_dvd_prime_iff_eq hp hb).1 h
        subst hpb
        right
        have : p * m = p * a := by rw [← hm, hab]; ring
        rw [Nat.eq_of_mul_eq_mul_left hp.pos this]; exact ha
  · rintro (h | h)
    · left
      have : n = p := by rw [h] at hm; simpa using hm
      rw [this]; exact hp
    · right
      exact ⟨p, m, hp, h, hm⟩
