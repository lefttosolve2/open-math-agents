import OMAReductions.R_Erdos1095_erdos_1095_variants_log_equivalent_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1095_erdos_1095_variants_log_equivalent_R2_H2_R1.H1 := by
  intro k d hk hd
  have hkn : k ≤ k + d := by omega
  have large : 1 < (k + d).choose k := by
    refine lt_of_lt_of_le ?_ (Nat.choose_le_choose k (show k + 1 ≤ k + d by omega))
    rw [Nat.choose_succ_self_right]
    omega
  constructor
  · intro h p hp hpk j
    cases j with
    | zero => simp [Nat.mod_one]
    | succ j =>
      have hnd : ¬ p ∣ (k + d).choose k :=
        fun dv => h.not_ge ((Nat.minFac_le_of_dvd hp.two_le dv).trans hpk)
      have hz := Nat.factorization_eq_zero_of_not_dvd hnd
      -- Enlarge the counting interval to include the exponent under consideration.
      rw [Nat.factorization_choose hp hkn
        (show Nat.log p (k + d) < Nat.log p (k + d) + j + 2 by omega),
        Nat.add_sub_cancel_left, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
      exact lt_of_not_ge (@hz (j + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
  · intro clear
    by_contra! h
    have hp := Nat.minFac_prime large.ne'
    have pos := hp.factorization_pos_of_dvd (ne_of_gt (lt_trans Nat.zero_lt_one large))
      (Nat.minFac_dvd _)
    rw [Nat.factorization_choose hp hkn (Nat.lt_succ_self _),
      Nat.add_sub_cancel_left, Finset.card_pos] at pos
    obtain ⟨j, hj⟩ := pos
    exact (clear _ hp h j).not_ge (Finset.mem_filter.mp hj).2
