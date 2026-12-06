import OMAReductions.R_Erdos458_erdos_458_R2

-- Step Erdos458.erdos_458.R2.H1: hypothesis H1 of reduction Erdos458.erdos_458.R2
-- Credit: @Whiteoak789
-- H1 := Erdos458.lcm_upto ((0 + 1).nth Prime - 1) <     ((0 : ℕ).nth Prime) * Erdos458.lcm_upto ((0 : ℕ).nth Prime)

theorem OMA.solution : OMA.R_Erdos458_erdos_458_R2.H1 := by
  unfold OMA.R_Erdos458_erdos_458_R2.H1
  have h : (Prime : ℕ → Prop) = Nat.Prime := funext fun n => propext Nat.prime_iff.symm
  rw [zero_add, h, Nat.nth_prime_one_eq_three, Nat.nth_prime_zero_eq_two]
  unfold Erdos458.lcm_upto
  decide

