import OMAStatements.S_mo_36738

theorem OMA.solution : type_of% @OMA.S_mo_36738.main := by
  intro n hn
  have hmin := Nat.minFac_prime (show n ≠ 1 by omega)
  have hprod : n.minFac*(n/n.minFac) = n :=
    Nat.mul_div_cancel' (Nat.minFac_dvd n)
  constructor
  · rintro (hp | ⟨a,b,ha,hb,rfl⟩)
    · left
      rw [hp.minFac_eq, Nat.div_self hp.pos]
    · right
      rcases hmin.dvd_mul.mp (Nat.minFac_dvd (a*b)) with h | h
      · rcases (Nat.dvd_prime ha).1 h with hh | hh
        · exact (hmin.ne_one hh).elim
        · rwa [hh, Nat.mul_div_cancel_left _ ha.pos]
      · rcases (Nat.dvd_prime hb).1 h with hh | hh
        · exact (hmin.ne_one hh).elim
        · rw [hh, mul_comm a b, Nat.mul_div_cancel_left _ hb.pos]
          exact ha
  · rintro (h | h)
    · left
      rw [h, mul_one] at hprod
      rwa [hprod] at hmin
    · exact Or.inr ⟨n.minFac,n/n.minFac,hmin,h,hprod.symm⟩