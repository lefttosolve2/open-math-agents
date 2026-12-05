import OMAReductions.R_Erdos376_erdos_376_R2

theorem OMA.solution : OMA.R_Erdos376_erdos_376_R2.H3 := by
  rintro ⟨S, hS, hS'⟩
  refine hS.mono fun n hn => ?_
  obtain ⟨h3, h5, h7⟩ := hS' n hn
  have c3 : Nat.Coprime n.centralBinom 3 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3)
  have c5 : Nat.Coprime n.centralBinom 5 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5)
  have c7 : Nat.Coprime n.centralBinom 7 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr h7)
  show Nat.Coprime n.centralBinom 105
  rw [show (105 : ℕ) = 3 * 5 * 7 by norm_num]
  exact Nat.Coprime.mul_right (Nat.Coprime.mul_right c3 c5) c7
