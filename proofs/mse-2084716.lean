import OMAStatements.S_mse_2084716

theorem OMA.solution : type_of% @OMA.S_mse_2084716.main := by
  have hb : ∀ n : ℕ, OMA.S_mse_2084716.bTerm n =
      3 * (n.factorial : ℚ) * ((2*n+2).factorial : ℚ) / ((3*n+3).factorial : ℚ) := by
    intro n
    induction n with
    | zero => simp [OMA.S_mse_2084716.bTerm]; norm_num [Nat.factorial]
    | succ n ih =>
      rw [OMA.S_mse_2084716.bTerm, ih]
      rw [show 2*(n+1)+2 = (2*n+2)+1+1 by ring, show 3*(n+1)+3 = (3*n+3)+1+1+1 by ring]
      simp only [Nat.factorial_succ]
      push_cast
      field_simp
      ring
  intro n
  constructor
  · induction n with
    | zero => (simp [OMA.S_mse_2084716.aTerm]) <;> norm_num [Nat.factorial]
    | succ n ih =>
      rw [OMA.S_mse_2084716.aTerm, ih]
      rw [show 2*(n+1) = (2*n)+1+1 by ring, show 3*(n+1)+2 = (3*n+2)+1+1+1 by ring]
      simp only [Nat.factorial_succ]
      push_cast
      field_simp
      ring
  · rw [hb n]
    have hc := Nat.choose_mul_factorial_mul_factorial (show n+1 ≤ 3*(n+1) by omega)
    rw [show 3*(n+1) - (n+1) = 2*n+2 by omega, show 3*(n+1) = 3*n+3 by ring] at hc
    have hc' : ((Nat.choose (3*n+3) (n+1) : ℕ) : ℚ) * ((n+1).factorial : ℚ) * ((2*n+2).factorial : ℚ)
        = ((3*n+3).factorial : ℚ) := by exact_mod_cast hc
    rw [show 3*(n+1) = 3*n+3 by ring, ← hc']
    rw [Nat.factorial_succ]
    push_cast
    have h1 : ((Nat.choose (3*n+3) (n+1) : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have h2 : ((n.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    have h3 : (((2*n+2).factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp
    rw [Nat.factorial_succ]; push_cast; ring
