import OMAStatements.S_oeis_a237274

open OMA.S_oeis_a237274

-- Write n = r + 18q with r < 18; for each r, expand and let omega handle the /4 and %9.
theorem OMA.solution : type_of% @OMA.S_oeis_a237274.main := fun n => by
  rw [← n.mod_add_div 18]
  have : n % 18 < 18 := by omega
  generalize n % 18 = r, n / 18 = q at *
  interval_cases r <;> simp [a, A236283, pow_add, pow_mul] <;> ring_nf <;> omega
