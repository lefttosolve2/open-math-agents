import OMAReductions.R_Erdos470_erdos_470_parts_i_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R1.H1 := by
  intro s D x y p q E hD hp hq
  have hx : x = D * p - s := by linarith
  have hy : y = D * q - s := by linarith
  subst hx hy
  constructor
  · intro h
    have h1 : D * (s + p * s + q * s - D * p * q - E) = 0 := by linear_combination (-1 : ℤ) * h
    have h2 := (mul_eq_zero.1 h1).resolve_left (ne_of_gt hD)
    linear_combination h2
  · intro h
    linear_combination (-D) * h
