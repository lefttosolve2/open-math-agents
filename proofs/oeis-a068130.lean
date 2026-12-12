import OMAStatements.S_oeis_a068130

/-!
As in the disproof of the related A068129, take T = 1.
Keep digit sums zero and one together in the induction. For a triangular
power of ten, just the factor 5^j gives the necessary bound.
Source: https://github.com/lefttosolve2/open-math-agents/blob/7e2233e221f062002bbe4773af570aa12a401177/proofs/oeis-a068129.lean
-/

open OMA.S_oeis_a068130

private lemma sparse (k : ℕ) (h : digitSum k ≤ 1) :
    ∃ j : ℕ, k = digitSum k * 10 ^ j := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | pos
    · exact ⟨0, rfl⟩
    have e : digitSum k = k % 10 + digitSum (k / 10) := by
      rw [digitSum, Nat.digits_def' (by decide) pos, List.sum_cons]; rfl
    obtain ⟨j,hj⟩ := ih (k/10) (Nat.div_lt_self pos (by decide)) (by omega)
    rcases Nat.eq_zero_or_pos (k % 10) with hz | hp
    · refine ⟨j+1, ?_⟩
      rw [e, hz, zero_add, pow_succ, ← mul_assoc, ← hj]
      omega
    · rw [show digitSum (k/10) = 0 by omega, zero_mul] at hj
      exact ⟨0, by rw [pow_zero, mul_one]; omega⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a068130.main) := by
  intro hall
  apply hall 1 le_rfl ⟨1, by decide⟩
  apply (Set.finite_le_nat 10).subset
  rintro k ⟨⟨m,hm⟩,hd⟩
  obtain ⟨j,hk⟩ := sparse k hd.le
  rw [hd, one_mul] at hk
  change k ≤ 10
  rw [hk]
  by_cases low : j ≤ 1
  · exact Nat.pow_le_pow_right (by decide : 0 < 10) low
  have gap : ∀ i : ℕ, 2 ≤ i → 2 * 2 ^ i + 1 < 5 ^ i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ, pow_succ 5]; omega
  have := Nat.even_iff.mp (Nat.even_mul_succ_self m)
  have eq : m * (m+1) = 2 * 2^j * 5^j := by
    rw [mul_assoc, ← mul_pow, show (2:ℕ)*5 = 10 by decide]
    omega
  have hp : IsPrimePow (5 ^ j) :=
    (isPrimePow_nat_iff _).2 ⟨5, j, by decide, by omega, rfl⟩
  have cop : m.Coprime (m+1) := by simp
  have pos : 0 < m := by
    have : 0 < m * (m+1) := by rw [eq]; positivity
    exact Nat.pos_of_mul_pos_right this
  have ub : 5^j ≤ m+1 := by
    rcases (cop.isPrimePow_dvd_mul hp).mp (show 5^j ∣ m*(m+1) by rw [eq]; exact dvd_mul_left _ _) with h|h
    · exact (Nat.le_of_dvd pos h).trans (by omega)
    · exact Nat.le_of_dvd (by omega) h
  have r := Nat.mul_le_mul_left m ub
  rw [eq] at r
  have := Nat.le_of_mul_le_mul_right r (by positivity : 0 < 5^j)
  have := gap j (by omega)
  omega
