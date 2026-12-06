import OMAReductions.R_oeis_a253647_R1

-- Step oeis-a253647.R1.H1: hypothesis H1 of reduction oeis-a253647.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n : ℕ, 5 ∣ n → n ^ 4 % 10000 = 0 ∨ n ^ 4 % 10000 = 625

theorem OMA.solution : OMA.R_oeis_a253647_R1.H1 := by
  intro n hn
  obtain ⟨m, rfl⟩ := hn
  have e : (5 * m) ^ 4 % 10000 = 625 * (m ^ 4 % 16) := by
    rw [show (5 * m) ^ 4 = 625 * m ^ 4 by ring, show (10000 : ℕ) = 625 * 16 by norm_num,
      Nat.mul_mod_mul_left]
  rw [e, Nat.pow_mod]
  have h : m % 16 < 16 := Nat.mod_lt _ (by norm_num)
  interval_cases m % 16 <;> simp
