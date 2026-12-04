import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1

-- Step Firoozbakht.firoozbakht_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction Firoozbakht.firoozbakht_conjecture.R1.H2.R1
-- Credit: @ryanchard

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1.H1 := by
  intro h n hn
  have hlt := h n hn
  unfold Firoozbakht.firoozbakhtSeq
  have hP : (_root_.Prime : ℕ → Prop) = Nat.Prime := funext fun p => propext Nat.prime_iff.symm
  rw [hP]
  set a : ℝ := ((n + 1).nth Nat.Prime : ℝ) with ha
  set b : ℝ := ((n).nth Nat.Prime : ℝ) with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hlt' : a ^ (n + 1) < b ^ (n + 2) := by
    rw [ha, hb]; exact_mod_cast hlt
  have e : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
  have h1 : a ^ (1 / (((n + 1 : ℕ) : ℝ) + 1)) = (a ^ ((n : ℝ) + 1)) ^ (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
    rw [← Real.rpow_mul ha0]; congr 1; push_cast; field_simp; ring
  have h2 : b ^ (1 / ((n : ℝ) + 1)) = (b ^ ((n : ℝ) + 2)) ^ (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
    rw [← Real.rpow_mul hb0]; congr 1; field_simp
  rw [h1, h2]
  apply Real.rpow_lt_rpow (by positivity) _ (by positivity)
  have c1 : a ^ ((n : ℝ) + 1) = a ^ (n + 1) := by exact_mod_cast Real.rpow_natCast a (n + 1)
  have c2 : b ^ ((n : ℝ) + 2) = b ^ (n + 2) := by exact_mod_cast Real.rpow_natCast b (n + 2)
  rw [c1, c2]; exact hlt'
