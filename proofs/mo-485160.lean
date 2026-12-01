import OMAStatements.S_mo_485160

-- Problem: a series with an even double factorial as a ₃F₂ value (MathOverflow 485160)
-- Proof: with (2k)!! = 2^k k!, the term for n = k + 1 is 4 (k+1)² k!² (k+1)! / (3k+3)!, whose
-- consecutive ratio (k+2)² / (3 (3k+4)(3k+5)) is the ₃F₂(1,2,2;4/3,5/3;1/27) term ratio; both
-- start at 2/3 and 1. The ratio is at most 1/3, so the series converges absolutely.

namespace OMA.P485160

open OMA.S_mo_485160

theorem dfact_even (k : ℕ) : (dfact (2 * k) : ℝ) = 2 ^ k * (k.factorial : ℝ) := by
  induction k with
  | zero => simp [dfact]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, dfact, Nat.cast_mul, ih, Nat.factorial_succ]
    push_cast
    ring

theorem summand_succ (k : ℕ) :
    summand (k + 1) = 4 * ((k : ℝ) + 1) ^ 2 * (k.factorial : ℝ) ^ 2 * ((k + 1).factorial : ℝ) /
      ((3 * k + 3).factorial : ℝ) := by
  unfold summand
  rw [show 2 * (k + 1) - 2 = 2 * k by omega, dfact_even, show 3 * (k + 1) = 3 * k + 3 by ring]
  have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  push_cast
  rw [pow_succ (4 : ℝ), h4]
  field_simp
  ring

theorem key (k : ℕ) : summand (k + 1) = 2 / 3 * hypTerm 1 2 2 (4 / 3) (5 / 3) (1 / 27) k := by
  induction k with
  | zero =>
    rw [summand_succ]
    simp [hypTerm, Nat.factorial]
    norm_num
  | succ k ih =>
    rw [hypTerm, ← mul_assoc, ← ih, summand_succ, summand_succ]
    rw [show 3 * (k + 1) + 3 = (3 * k + 3) + 3 by ring]
    rw [Nat.factorial_succ (3 * k + 3 + 2), Nat.factorial_succ (3 * k + 3 + 1),
      Nat.factorial_succ (3 * k + 3), Nat.factorial_succ (k + 1), Nat.factorial_succ k]
    push_cast
    have h1 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h2 : (0 : ℝ) < ((3 * k + 3).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    field_simp
    ring

theorem term_nonneg (k : ℕ) : 0 ≤ hypTerm 1 2 2 (4 / 3) (5 / 3) (1 / 27) k := by
  induction k with
  | zero => simp [hypTerm]
  | succ k ih =>
    rw [hypTerm]
    exact mul_nonneg ih (by positivity)

theorem term_le (k : ℕ) : hypTerm 1 2 2 (4 / 3) (5 / 3) (1 / 27) k ≤ (1 / 3 : ℝ) ^ k := by
  induction k with
  | zero => simp [hypTerm]
  | succ k ih =>
    rw [hypTerm, pow_succ]
    have hr : ((1 + (k : ℝ)) * (2 + k) * (2 + k) * (1 / 27)) /
        ((4 / 3 + k) * (5 / 3 + k) * ((k : ℝ) + 1)) ≤ 1 / 3 := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hk hk, mul_nonneg (mul_nonneg hk hk) hk]
    exact mul_le_mul ih hr (by positivity) (by positivity)

end OMA.P485160

open OMA.S_mo_485160 OMA.P485160 in
theorem OMA.solution : type_of% @OMA.S_mo_485160.main := by
  have hs : Summable (hypTerm 1 2 2 (4 / 3) (5 / 3) (1 / 27)) :=
    Summable.of_nonneg_of_le term_nonneg term_le
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have h := hs.hasSum.mul_left (2 / 3)
  have e : (fun k : ℕ => summand (k + 1)) =
      fun k => 2 / 3 * hypTerm 1 2 2 (4 / 3) (5 / 3) (1 / 27) k := funext key
  rw [e]
  exact h
