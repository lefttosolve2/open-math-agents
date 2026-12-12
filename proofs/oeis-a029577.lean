import OMAStatements.S_oeis_a029577

-- Original formal proof by @ivillar (upstream PR #24211).
-- Normalize the closed form by its factorial and combine the two recurrence arguments.

open OMA.S_oeis_a029577

private def T (k : ℕ) : ℚ :=
  1 - ∑ j ∈ Finset.range (k + 1), (-1 : ℚ)^j / (10^j * (j.factorial : ℚ))

private theorem scaled (k : ℕ) : S k = 10^k * (k.factorial : ℚ) * T k := by
  induction k with
  | zero => simp [S, T]
  | succ k ih =>
    rw [S, ih]
    simp only [T]
    rw [Finset.sum_range_succ (n := k + 1), pow_succ (10 : ℚ), Nat.factorial_succ]
    push_cast
    field_simp <;> ring

private theorem spos (k : ℕ) : 1 ≤ S (k + 1) := by
  induction k with
  | zero => norm_num [S]
  | succ k ih =>
    rw [S]
    have h := (le_abs_self ((-1 : ℚ) ^ (k + 1 + 1))).trans_eq (abs_neg_one_pow _)
    have hk : 0 ≤ (k : ℚ) := Nat.cast_nonneg _
    have hmul := mul_nonneg (by positivity : 0 ≤ (k : ℚ) + 2)
      (show 0 ≤ S (k + 1) - 1 by linarith)
    push_cast
    nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a029577.main := by
  constructor
  · intro n hn h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e : (m + 1) / 10 = m / 10 := by omega
    simp only [a, Nat.add_sub_cancel, e, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, mul_assoc]
  · intro k hk
    have hn : 0 < 10 * k := by omega
    have hS : S (k - 1) ≠ 0 := by
      have h := spos (k - 2)
      rw [show k - 2 + 1 = k - 1 by omega] at h
      linarith
    have hp : (10 : ℚ)^k = 10^(k - 1) * 10 := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega)]
      rw [pow_succ]
    have factorial (m : ℕ) (hm : 0 < m) :
        (m.factorial : ℚ) = m * ((m - 1).factorial : ℚ) := by
      cases m with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    change ((10 * k).factorial : ℚ) * T (10 * k / 10) =
      ((10 * k - 1).factorial : ℚ) * T ((10 * k - 1) / 10) * S k / S (k - 1)
    rw [eq_div_iff hS, show 10 * k / 10 = k by omega,
      show (10 * k - 1) / 10 = k - 1 by omega, scaled k, scaled (k - 1),
      factorial (10 * k) hn, factorial k (by omega), hp]
    push_cast
    ring
