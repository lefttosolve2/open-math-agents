import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2

/-! Subtracting n % p leaves p * (n / p), so dividing by p and then p ^ r equals n / p ^ (r + 1). -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro n p i r hi
  subst hi
  have hdiv : (n - n % p) / p = n / p := by
    by_cases hp : p = 0
    · simp [hp]
    · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
      have hsub : n - n % p = p * (n / p) := by
        have hdm := Nat.div_add_mod n p
        omega
      rw [hsub, Nat.mul_div_cancel_left _ hp_pos]
  rw [hdiv, Nat.div_div_eq_div_mul, pow_succ']
