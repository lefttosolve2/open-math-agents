import OMAStatements.S_mo_36738

theorem OMA.solution : type_of% @OMA.S_mo_36738.main := by
  intro n hn
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  constructor
  · rintro (hn_p | ⟨a, b, ha, hb, rfl⟩)
    · left
      rw [hn_p.minFac_eq, Nat.div_self (by omega)]
    · right
      have hdvd : (a * b).minFac ∣ a * b := Nat.minFac_dvd (a * b)
      rcases hp.dvd_mul.mp hdvd with hpa | hpb
      · have heq : (a * b).minFac = a := (Nat.dvd_prime ha).mp hpa |>.resolve_left hp.ne_one
        have hm : a * b / (a * b).minFac = b := by
          rw [heq, Nat.mul_div_cancel_left b ha.pos]
        rw [hm]
        exact hb
      · have heq : (a * b).minFac = b := (Nat.dvd_prime hb).mp hpb |>.resolve_left hp.ne_one
        have hm : a * b / (a * b).minFac = a := by
          rw [heq, Nat.mul_div_cancel a hb.pos]
        rw [hm]
        exact ha
  · rintro (h1 | hm_p)
    · left
      rw [h1, mul_one] at hmul
      rw [← hmul]
      exact hp
    · right
      exact ⟨n.minFac, n / n.minFac, hp, hm_p, hmul.symm⟩
