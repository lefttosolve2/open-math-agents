import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H2.R2.H1
-- Credit: @qwe75983
--
-- `n = p * (n / p) + n % p` (`Nat.div_add_mod`), so with `n % p = i` the dividend `n - i`
-- is exactly `p * (n / p)`, and dividing by `p` returns `n / p`.

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R2.H1 := by
  intro n p i h
  have hEq : n - i = p * (n / p) := by
    rw [← h]
    exact Nat.sub_eq_of_eq_add (Nat.div_add_mod n p).symm
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    simp
  · rw [hEq, Nat.mul_div_right _ hp]
