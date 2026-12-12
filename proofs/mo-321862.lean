import OMAStatements.S_mo_321862

lemma mo_321862_cast (n : ℕ) :
    ((n ^ 2 - n + 41 : ℕ) : ℤ) = (n : ℤ) ^ 2 - n + 41 := by
  have hn2 : n ≤ n ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_self n
  rw [Nat.cast_add, Nat.cast_sub hn2]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_321862.main := by
  constructor
  · intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn40 : n ≤ 40 := (Finset.mem_Icc.mp hn).2
    interval_cases n <;> decide +kernel
  · intro a ha b hb hab
    rcases ha with ⟨ha1, ha40⟩
    rcases hb with ⟨hb1, hb40⟩
    have haz0 : (((a ^ 2 - a + 41 : ℕ) : ℤ)) = (((b ^ 2 - b + 41 : ℕ) : ℤ)) := by
      exact congrArg (fun q : ℕ => (q : ℤ)) hab
    rw [mo_321862_cast a, mo_321862_cast b] at haz0
    have hfactor : ((a : ℤ) - b) * ((a : ℤ) + b - 1) = 0 := by
      linear_combination haz0
    have hpos : 0 < (a : ℤ) + b - 1 := by
      have ha1z : (1 : ℤ) ≤ a := by exact_mod_cast ha1
      have hb1z : (1 : ℤ) ≤ b := by exact_mod_cast hb1
      linarith
    rcases mul_eq_zero.mp hfactor with hdiff | hsum
    · have hz : (a : ℤ) = b := by linarith
      exact_mod_cast hz
    · linarith
