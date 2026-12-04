import OMAStatements.S_mo_462247

theorem OMA.solution : type_of% @OMA.S_mo_462247.main := by
  intro n
  have factorial_identity (k : ℕ) :
      Nat.choose (2 * k) k * (Nat.factorial k)^2 = Nat.factorial (2 * k) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * k) (k := k) (by omega)
    rw [show 2 * k - k = k by omega] at h
    simpa only [pow_two, Nat.mul_assoc] using h
  have recurrence :
      (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) =
        2 * (2 * n + 1) * Nat.choose (2 * n) n := by
    have hfactor : 0 < (n + 1) * (Nat.factorial n)^2 :=
      Nat.mul_pos (Nat.succ_pos n) (pow_pos (Nat.factorial_pos n) 2)
    apply Nat.mul_right_cancel hfactor
    calc
      _ = Nat.choose (2 * (n + 1)) (n + 1) * (Nat.factorial (n + 1))^2 := by
        rw [Nat.factorial_succ]
        ring
      _ = Nat.factorial (2 * (n + 1)) := factorial_identity (n + 1)
      _ = 2 * (2 * n + 1) * ((n + 1) * Nat.factorial (2 * n)) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
          Nat.factorial_succ, Nat.factorial_succ]
        ring
      _ = _ := by
        rw [← factorial_identity n]
        ring
  refine ⟨recurrence, ?_⟩
  rw [← mul_pow, recurrence]
  ring
