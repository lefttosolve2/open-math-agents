import OMAStatements.S_mo_217990

-- Proof against a statement another account has sent (pull request 160626); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217990.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_217990.main := by
  constructor
  · intro x
    unfold OMA.S_mo_217990.fluxThreeHalves OMA.S_mo_217990.flux3
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, if_pos (mul_nonneg h h), Real.sqrt_mul_self h]
    · rw [abs_of_nonpos h]
      rcases eq_or_lt_of_le h with h' | h'
      · subst h'; simp
      · rw [if_neg (by nlinarith)]
        rw [show -(x * -x) = (-x) * (-x) by ring, Real.sqrt_mul_self (by linarith)]
        ring
  · intro y
    unfold OMA.S_mo_217990.fluxThreeHalves OMA.S_mo_217990.flux3
    split_ifs with h
    · rw [abs_of_nonneg (Real.sqrt_nonneg y), Real.mul_self_sqrt h]
    · have h' : 0 ≤ -y := by linarith
      rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [neg_mul, Real.mul_self_sqrt h']
      ring
