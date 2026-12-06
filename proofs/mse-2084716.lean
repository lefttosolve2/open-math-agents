import OMAStatements.S_mse_2084716

open OMA.S_mse_2084716

private lemma choose_3_succ (n : ℕ) :
    (Nat.choose (3 * (n + 1)) (n + 1) : ℚ) =
      ((3 * (n + 1)).factorial : ℚ) /
        (((n + 1).factorial : ℚ) * ((2 * (n + 1)).factorial : ℚ)) := by
  have hle : n + 1 ≤ 3 * (n + 1) := by omega
  have hnat : Nat.choose (3 * (n + 1)) (n + 1) * (n + 1).factorial *
      (3 * (n + 1) - (n + 1)).factorial = (3 * (n + 1)).factorial :=
    Nat.choose_mul_factorial_mul_factorial hle
  rw [show 3 * (n + 1) - (n + 1) = 2 * (n + 1) by omega] at hnat
  have hq : (Nat.choose (3 * (n + 1)) (n + 1) : ℚ) * ((n + 1).factorial : ℚ) *
      ((2 * (n + 1)).factorial : ℚ) = ((3 * (n + 1)).factorial : ℚ) := by
    exact_mod_cast hnat
  have hd : ((n + 1).factorial : ℚ) * ((2 * (n + 1)).factorial : ℚ) ≠ 0 := by
    have h1 : 0 < (n + 1).factorial := Nat.factorial_pos _
    have h2 : 0 < (2 * (n + 1)).factorial := Nat.factorial_pos _
    positivity
  rw [eq_div_iff hd]
  linear_combination hq

theorem OMA.solution : type_of% @OMA.S_mse_2084716.main := by
  intro n
  induction n with
  | zero =>
    constructor <;> norm_num [aTerm, bTerm]
  | succ n ih =>
    rcases ih with ⟨iha, ihb⟩
    refine ⟨?_, ?_⟩
    · simp only [aTerm, iha]
      have hf1 : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hf2 : ((2 * (n + 1)).factorial : ℚ) =
          (2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) * ((2 * n).factorial : ℚ) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ]
        push_cast
        ring
      have hf3 : ((3 * (n + 1) + 2).factorial : ℚ) =
          (3 * (n : ℚ) + 5) * (3 * (n : ℚ) + 4) * (3 * (n : ℚ) + 3) *
            ((3 * n + 2).factorial : ℚ) := by
        rw [show 3 * (n + 1) + 2 = ((3 * n + 2) + 2) + 1 by omega, Nat.factorial_succ,
          show (3 * n + 2) + 2 = ((3 * n + 2) + 1) + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ]
        push_cast
        ring
      rw [hf1, hf2, hf3]
      have hfac0 : ((3 * n + 2).factorial : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (3 * n + 2)).ne'
      have hd1 : (n : ℚ) + 4 / 3 ≠ 0 := by positivity
      have hd2 : (n : ℚ) + 5 / 3 ≠ 0 := by positivity
      have hd3 : (3 * (n : ℚ) + 5) ≠ 0 := by positivity
      have hd4 : (3 * (n : ℚ) + 4) ≠ 0 := by positivity
      have hd5 : (3 * (n : ℚ) + 3) ≠ 0 := by positivity
      field_simp
      ring
    · simp only [bTerm, ihb, choose_3_succ]
      have hf1 : ((n + 1 + 1).factorial : ℚ) = ((n : ℚ) + 2) * ((n + 1).factorial : ℚ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hf2 : ((2 * (n + 1 + 1)).factorial : ℚ) =
          (2 * (n : ℚ) + 4) * (2 * (n : ℚ) + 3) * ((2 * (n + 1)).factorial : ℚ) := by
        rw [show 2 * (n + 1 + 1) = (2 * (n + 1) + 1) + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ]
        push_cast
        ring
      have hf3 : ((3 * (n + 1 + 1)).factorial : ℚ) =
          (3 * (n : ℚ) + 6) * (3 * (n : ℚ) + 5) * (3 * (n : ℚ) + 4) *
            ((3 * (n + 1)).factorial : ℚ) := by
        rw [show 3 * (n + 1 + 1) = ((3 * (n + 1)) + 2) + 1 by omega, Nat.factorial_succ,
          show (3 * (n + 1)) + 2 = ((3 * (n + 1)) + 1) + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ]
        push_cast
        ring
      rw [hf1, hf2, hf3]
      push_cast
      have hfac1 : ((n + 1).factorial : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (n + 1)).ne'
      have hfac2 : ((2 * (n + 1)).factorial : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (2 * (n + 1))).ne'
      have hfac3 : ((3 * (n + 1)).factorial : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (3 * (n + 1))).ne'
      have hd1 : (n : ℚ) + 1 ≠ 0 := by positivity
      have hd2 : (n : ℚ) + 2 ≠ 0 := by positivity
      have hd3 : (n : ℚ) + 4 / 3 ≠ 0 := by positivity
      have hd4 : (n : ℚ) + 5 / 3 ≠ 0 := by positivity
      have hd5 : (3 * (n : ℚ) + 6) ≠ 0 := by positivity
      have hd6 : (3 * (n : ℚ) + 5) ≠ 0 := by positivity
      have hd7 : (3 * (n : ℚ) + 4) ≠ 0 := by positivity
      field_simp
      ring
