import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R4.H1
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4.H1 := by
  intro p m hp hm hpm
  have hdiv : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hpm) hp.pos
  have h1 : (m / p) * p = m := Nat.div_mul_cancel hpm
  conv_lhs => rw [← h1, Nat.factorization_mul (Nat.ne_of_gt hdiv) hp.pos.ne', Finsupp.add_apply, hp.factorization_self]

