import OMAStatements.S_mse_3131506

theorem OMA.solution : type_of% @OMA.S_mse_3131506.main := by
  constructor
  · intro n a b ha hb hab
    have ha2 : 2 ≤ a := ha.two_le
    have hb2 : 2 ≤ b := hb.two_le
    by_cases hna : n ≤ a
    · refine ⟨a, ha, hna, ?_, ?_⟩
      · omega
      · intro hn
        have hane : a ≠ n := by
          intro h
          exact hn (by simpa [h] using ha)
        exact lt_of_le_of_ne hna (Ne.symm hane)
    · have hnb : n ≤ b := by omega
      refine ⟨b, hb, hnb, ?_, ?_⟩
      · omega
      · intro hn
        have hbne : b ≠ n := by
          intro h
          exact hn (by simpa [h] using hb)
        exact lt_of_le_of_ne hnb (Ne.symm hbne)
  · intro n p q r hn hnp hpn hr1 hr2 hrprime hgap
    have hp_pos : 0 < p := lt_of_lt_of_le (pow_pos hn 2) hnp
    have hn2_pos : 0 < n^2 := pow_pos hn 2
    have hpr : p < r := lt_trans hpn hr1
    by_cases hqp : q ≤ p
    · have h1 : q * n^2 ≤ p * n^2 := Nat.mul_le_mul_right (n^2) hqp
      have h2 : p * n^2 < p * (n+2)^2 := by
        apply Nat.mul_lt_mul_of_pos_left _ hp_pos
        nlinarith
      exact lt_of_le_of_lt h1 h2
    · have hqr : q ≤ r := by
        by_contra h
        have hrq : r < q := by omega
        exact hgap r hpr hrq hrprime
      have hq_lt : q < (n+2)^2 := lt_of_le_of_lt hqr hr2
      have h1 : q * n^2 < (n+2)^2 * n^2 :=
        Nat.mul_lt_mul_of_pos_right hq_lt hn2_pos
      have h2 : (n+2)^2 * n^2 ≤ (n+2)^2 * p :=
        Nat.mul_le_mul_left ((n+2)^2) hnp
      have h3 : q * n^2 < (n+2)^2 * p := lt_of_lt_of_le h1 h2
      rw [Nat.mul_comm ((n+2)^2) p] at h3
      exact h3
