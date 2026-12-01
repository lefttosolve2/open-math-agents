import OMAStatements.S_mse_2084716

open OMA.S_mse_2084716

theorem OMA.solution : type_of% @OMA.S_mse_2084716.main := by
  intro n
  refine ⟨?_, ?_⟩
  · induction n with
    | zero => norm_num [aTerm]
    | succ n ih =>
      rw [aTerm, ih]
      have h1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
      have h2 : (2 * (n + 1)).factorial = (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
      have h3 : (3 * (n + 1) + 2).factorial =
          (3 * n + 5) * (3 * n + 4) * (3 * n + 3) * (3 * n + 2).factorial := by
        rw [show 3 * (n + 1) + 2 = (3 * n + 4) + 1 by omega, Nat.factorial_succ,
            show 3 * n + 4 = (3 * n + 3) + 1 by omega, Nat.factorial_succ,
            show 3 * n + 3 = (3 * n + 2) + 1 by omega, Nat.factorial_succ]
        ring
      rw [h1, h2, h3]; push_cast
      have hf : ((3 * n + 2).factorial : ℚ) ≠ 0 := by positivity
      field_simp; ring
  · induction n with
    | zero => norm_num [bTerm]
    | succ n ih =>
      rw [bTerm, ih]
      have hch : ∀ k : ℕ, ((3 * k).choose k : ℚ) * (k.factorial : ℚ) * ((2 * k).factorial : ℚ) =
          ((3 * k).factorial : ℚ) := fun k => by
        have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k by omega)
        rw [show 3 * k - k = 2 * k by omega] at h
        exact_mod_cast h
      have hc1 := hch (n + 1)
      have hc2 := hch (n + 2)
      have hf1 : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
      have hf2 : ((2 * (n + 1)).factorial : ℚ) ≠ 0 := by positivity
      have hf3 : ((n + 2).factorial : ℚ) ≠ 0 := by positivity
      have hf4 : ((2 * (n + 2)).factorial : ℚ) ≠ 0 := by positivity
      have hch1 : ((3 * (n + 1)).choose (n + 1) : ℚ) =
          ((3 * (n + 1)).factorial : ℚ) / (((n + 1).factorial : ℚ) * ((2 * (n + 1)).factorial : ℚ)) := by
        rw [eq_div_iff (mul_ne_zero hf1 hf2)]; linarith
      have hch2 : ((3 * (n + 1 + 1)).choose (n + 1 + 1) : ℚ) =
          ((3 * (n + 2)).factorial : ℚ) / (((n + 2).factorial : ℚ) * ((2 * (n + 2)).factorial : ℚ)) := by
        rw [eq_div_iff (mul_ne_zero hf3 hf4)]; linarith
      rw [hch1, hch2]
      have h1 : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
      have h2 : (2 * (n + 2)).factorial = (2 * n + 4) * (2 * n + 3) * (2 * (n + 1)).factorial := by
        rw [show 2 * (n + 2) = (2 * n + 3) + 1 by omega, Nat.factorial_succ,
            show 2 * n + 3 = (2 * (n + 1)) + 1 by omega, Nat.factorial_succ]
        ring
      have h3 : (3 * (n + 2)).factorial =
          (3 * n + 6) * (3 * n + 5) * (3 * n + 4) * (3 * (n + 1)).factorial := by
        rw [show 3 * (n + 2) = (3 * n + 5) + 1 by omega, Nat.factorial_succ,
            show 3 * n + 5 = (3 * n + 4) + 1 by omega, Nat.factorial_succ,
            show 3 * n + 4 = (3 * (n + 1)) + 1 by omega, Nat.factorial_succ]
        ring
      rw [h1, h2, h3]; push_cast
      have hf5 : ((3 * (n + 1)).factorial : ℚ) ≠ 0 := by positivity
      field_simp; ring
