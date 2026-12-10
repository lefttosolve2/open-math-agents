import OMAStatements.S_mo_33359

theorem OMA.solution : type_of% @OMA.S_mo_33359.main := by
  intro n K h
  have g := geom_sum_mul (1 - K) n
  rw [h, zero_sub] at g
  have e : (1 - K - 1) = -K := by abel
  rw [e, mul_neg] at g
  unfold OMA.S_mo_33359.alternatingInverse
  exact neg_inj.1 g
