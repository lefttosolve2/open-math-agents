import OMAStatements.S_oeis_a341920

open OMA.S_oeis_a341920 in
theorem OMA.solution : type_of% @OMA.S_oeis_a341920.main := by
  intro n hn
  have hc1 : ((Nat.choose (3 * (n + 1)) (n + 1) : ℕ) : ℚ) =
      ((3 * n + 3) * (3 * n + 2) * (3 * n + 1)) / ((n + 1) * (2 * n + 2) * (2 * n + 1)) *
        ((Nat.choose (3 * n) n : ℕ) : ℚ) := by
    rw [Nat.cast_choose ℚ (by omega : n + 1 ≤ 3 * (n + 1)), Nat.cast_choose ℚ (by omega : n ≤ 3 * n)]
    have e1 : 3 * (n + 1) - (n + 1) = (2 * n + 1) + 1 := by omega
    have e2 : 3 * n - n = 2 * n := by omega
    have e3 : 3 * (n + 1) = ((3 * n + 1) + 1) + 1 := by ring
    rw [e1, e2, e3, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n), Nat.factorial_succ n]
    have f1 : ((3 * n).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have f2 : ((2 * n).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have f3 : ((n).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    push_cast
    field_simp
    ring
  unfold a
  rw [hc1]
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have h53 : (5 * (n : ℚ) - 3) ≠ 0 := by linarith
  have hC : ((Nat.choose (3 * n) n : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : n ≤ 3 * n)).ne'
  push_cast
  field_simp
  ring
