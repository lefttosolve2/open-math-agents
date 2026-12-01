import OMAStatements.S_mo_36738
-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_36738.main := by
  intro n hn
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  constructor
  · rintro (hprime | ⟨a, b, ha, hb, hab⟩)
    · exact Or.inl (by rw [hprime.minFac_eq, Nat.div_self (by omega)])
    · have hdvd : n.minFac ∣ a * b := hab ▸ Nat.minFac_dvd n
      rcases hp.dvd_mul.mp hdvd with hpa | hpb
      · have hpa' : n.minFac = a := (ha.eq_one_or_self_of_dvd n.minFac hpa).resolve_left hp.ne_one
        exact Or.inr (by rw [hpa', hab, Nat.mul_div_cancel_left b ha.pos]; exact hb)
      · have hpb' : n.minFac = b := (hb.eq_one_or_self_of_dvd n.minFac hpb).resolve_left hp.ne_one
        exact Or.inr (by rw [hpb', hab, Nat.mul_div_cancel a hb.pos]; exact ha)
  · rintro (h1 | hq)
    · exact Or.inl (by rw [← hmul, h1, mul_one]; exact hp)
    · exact Or.inr ⟨n.minFac, n / n.minFac, hp, hq, hmul.symm⟩
