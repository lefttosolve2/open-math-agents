import OMAStatements.S_mse_2084716

open OMA.S_mse_2084716


namespace OMA.S_mse_2084716

lemma factorial_succ_cast (n : ℕ) :
    (((n+1).factorial : ℕ) : ℚ) = (n+1) * (n.factorial : ℚ) := by
  rw [Nat.factorial_succ]
  push_cast
  ring

lemma factorial_two_mul_succ (n : ℕ) :
    ((2*(n+1)).factorial : ℚ) =
      (2*n+2) * (2*n+1) * ((2*n).factorial : ℚ) := by
  rw [show 2*(n+1) = 2*n+2 by ring]
  rw [show 2*n+2 = (2*n+1)+1 by ring, Nat.factorial_succ]
  rw [show 2*n+1 = (2*n)+1 by ring, Nat.factorial_succ]
  push_cast
  ring

lemma factorial_three_mul_succ_add_two (n : ℕ) :
    ((3*(n+1)+2).factorial : ℚ) =
      (3*n+5) * (3*n+4) * (3*n+3) * ((3*n+2).factorial : ℚ) := by
  rw [show 3*(n+1)+2 = 3*n+5 by ring]
  rw [show 3*n+5 = (3*n+4)+1 by ring, Nat.factorial_succ]
  rw [show 3*n+4 = (3*n+3)+1 by ring, Nat.factorial_succ]
  rw [show 3*n+3 = (3*n+2)+1 by ring, Nat.factorial_succ]
  push_cast
  ring

lemma aTerm_eq (n : ℕ) :
    aTerm n = 2 * (n.factorial : ℚ) * ((2*n).factorial : ℚ) /
      ((3*n+2).factorial : ℚ) := by
  induction n with
  | zero => norm_num [aTerm]
  | succ n ih =>
      rw [aTerm, ih]
      rw [factorial_succ_cast n, factorial_two_mul_succ n,
        factorial_three_mul_succ_add_two n]
      field_simp
      ring

lemma factorial_two_mul_succ_add_two (n : ℕ) :
    ((2*(n+1)+2).factorial : ℚ) =
      (2*n+4) * (2*n+3) * ((2*n+2).factorial : ℚ) := by
  rw [show 2*(n+1)+2 = 2*n+4 by ring]
  rw [show 2*n+4 = (2*n+3)+1 by ring, Nat.factorial_succ]
  rw [show 2*n+3 = (2*n+2)+1 by ring, Nat.factorial_succ]
  push_cast
  ring

lemma factorial_three_mul_succ_add_three (n : ℕ) :
    ((3*(n+1)+3).factorial : ℚ) =
      (3*n+6) * (3*n+5) * (3*n+4) * ((3*n+3).factorial : ℚ) := by
  rw [show 3*(n+1)+3 = 3*n+6 by ring]
  rw [show 3*n+6 = (3*n+5)+1 by ring, Nat.factorial_succ]
  rw [show 3*n+5 = (3*n+4)+1 by ring, Nat.factorial_succ]
  rw [show 3*n+4 = (3*n+3)+1 by ring, Nat.factorial_succ]
  push_cast
  ring

lemma bTerm_eq_factorial (n : ℕ) :
    bTerm n = 3 * (n.factorial : ℚ) * ((2*n+2).factorial : ℚ) /
      ((3*n+3).factorial : ℚ) := by
  induction n with
  | zero => norm_num [bTerm]
  | succ n ih =>
      rw [bTerm, ih]
      rw [factorial_succ_cast n, factorial_two_mul_succ_add_two n,
        factorial_three_mul_succ_add_three n]
      field_simp
      ring

lemma b_factorial_eq_choose (n : ℕ) :
    3 * (n.factorial : ℚ) * ((2*n+2).factorial : ℚ) /
        ((3*n+3).factorial : ℚ) =
      3 / (((n+1 : ℕ) : ℚ) * (Nat.choose (3*(n+1)) (n+1) : ℚ)) := by
  have hle : n+1 ≤ 3*(n+1) := by omega
  rw [Nat.cast_choose ℚ hle]
  rw [show 3*(n+1) - (n+1) = 2*(n+1) by omega]
  rw [factorial_succ_cast n]
  rw [show 3*(n+1) = 3*n+3 by ring]
  rw [show 2*(n+1) = 2*n+2 by ring]
  field_simp
  push_cast
  ring

end OMA.S_mse_2084716

theorem OMA.solution : type_of% @OMA.S_mse_2084716.main := by
  intro n
  constructor
  · exact aTerm_eq n
  · rw [bTerm_eq_factorial n, b_factorial_eq_choose n]
