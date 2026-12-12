import OMAStatements.S_oeis_a160077

-- Based on the scaling and coprimality argument in
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a160077.lean
open OMA.S_oeis_a160077

private def scaledH : ℕ → ℤ
  | 0 => 1
  | 1 => 19
  | n + 2 => 19 * scaledH (n + 1) - 338 * (((n : ℤ) + 1) * scaledH n)

theorem OMA.solution : type_of% @OMA.S_oeis_a160077.main := by
  have inv (n : ℕ) : (13 : ℚ) ^ n * hermiteAt (19 / 26) n = scaledH n ∧
      scaledH n % 13 ≠ 0 := by
    induction n using Nat.twoStepInduction with
    | zero | one => norm_num [scaledH, hermiteAt]
    | more n h g =>
      rw [scaledH, hermiteAt]
      refine ⟨?_, by omega⟩
      push_cast
      linear_combination 19 * g.1 - 338 * ((n : ℚ) + 1) * h.1
  have num (n : ℕ) : a n = scaledH n := by
    rw [a, show hermiteAt (19 / 26) n = scaledH n / ((13 ^ n : ℤ) : ℚ) by
      rw [eq_div_iff (by positivity), mul_comm]
      push_cast
      exact (inv n).1]
    refine Rat.num_div_eq_of_coprime (by positivity) ?_
    rw [Int.natAbs_pow]
    exact .pow_right _ (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2
      fun d => (inv n).2 (Int.emod_eq_zero_of_dvd (Int.ofNat_dvd_left.2 d))))
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [num, num, num, scaledH]
  push_cast
  ring
