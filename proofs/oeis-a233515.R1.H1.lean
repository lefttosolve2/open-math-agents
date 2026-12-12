import OMAReductions.R_oeis_a233515_R1

/-!
For a composite integer, a prime sum of complementary divisors forces
opposite parities. A repeated prime factor would divide one of the sums.
The divisor two then rules out the residue two modulo three.
-/

theorem OMA.solution : OMA.R_oeis_a233515_R1.H1 := by
  intro m large composite test
  obtain ⟨d, hd, d2, dlt⟩ := (Nat.not_prime_iff_exists_dvd_lt large.le).mp composite
  have pos : 0 < m / d := Nat.div_pos dlt.le (by omega)
  have oddSum : (m / d + d) % 2 = 1 :=
    (test d hd d2 dlt).eq_two_or_odd.resolve_left (by omega)
  have even : 2 ∣ m := by
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · exact (Nat.dvd_of_mod_eq_zero h).trans hd
    · have hq : (m / d) % 2 = 0 := by omega
      exact (Nat.dvd_of_mod_eq_zero hq).trans (Nat.div_dvd_of_dvd hd)
  have sq : Squarefree m := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp square
    have divides : p ∣ m := (dvd_mul_right p p).trans square
    have proper : p < m := by
      refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) divides) ?_
      rintro rfl
      exact composite hp
    have quotient : p ∣ m / p := by
      obtain ⟨t, ht⟩ := square
      rw [ht, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
      exact dvd_mul_right p t
    have posq := Nat.div_pos proper.le hp.pos
    exact Nat.not_prime_of_dvd_of_lt (dvd_add quotient (dvd_refl p)) hp.two_le
      (by omega) (test p divides hp.one_lt proper)
  have four : ¬ 4 ∣ m := Nat.squarefree_iff_prime_squarefree.mp sq 2 Nat.prime_two
  refine ⟨sq, by omega, ?_⟩
  intro residue
  have divides : 3 ∣ m / 2 + 2 := by omega
  exact Nat.not_prime_of_dvd_of_lt divides (by decide) (by omega)
    (test 2 even (by decide) large)
