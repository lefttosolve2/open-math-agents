import OMAReductions.R_oeis_a254576_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a254576_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a254576_R1_H2_R1_H1_R1.H1
  intro p c hp _ _ _ hg h
  have h2 := hp.two_le
  have e : p - 1 = (p - 2) + 1 := by omega
  rw [e] at h
  have h1 : Nat.gcd (p - 2) (Nat.totient (p - 2)) ∣ (p - 2) + 1 :=
    (Nat.gcd_dvd_right _ _).trans ⟨c, h⟩
  have h0 : Nat.gcd (p - 2) (Nat.totient (p - 2)) ∣ p - 2 := Nat.gcd_dvd_left _ _
  have h3 : Nat.gcd (p - 2) (Nat.totient (p - 2)) ∣ 1 := (Nat.dvd_add_right h0).1 h1
  have h4 := Nat.le_of_dvd Nat.one_pos h3
  omega
