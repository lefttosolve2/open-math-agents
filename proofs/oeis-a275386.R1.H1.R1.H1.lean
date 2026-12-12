import OMAReductions.R_oeis_a275386_R1_H1_R1

-- Credit: @MacChan1203
-- A positive prefix contributes a nonzero multiple of ten.

open OMA.S_oeis_a275386

theorem OMA.solution : OMA.R_oeis_a275386_R1_H1_R1.H1 := by
  intro d m hd hm hp
  have hlen : 0 < (Nat.digits 10 m).length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne')
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hlen.ne'
  rw [cat, hn, pow_succ, ← Nat.mul_assoc] at hp
  have pos : 0 < d * 10 ^ n := Nat.mul_pos hd (Nat.pow_pos (by decide))
  have not_two : ¬ 2 ∣ d * 10 ^ n * 10 + m := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have not_five : ¬ 5 ∣ d * 10 ^ n * 10 + m := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  omega
