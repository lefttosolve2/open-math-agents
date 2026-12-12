import OMAStatements.S_oeis_a167137

open OMA.S_oeis_a167137 Finset

-- Evaluate the Stirling expansion at x. Larger columns vanish at this argument.
private lemma expand (n x : ℕ) :
    ∑ j ∈ range (x+1), stirling2 n j * x.descFactorial j = x^n := by
  induction n with
  | zero => simp [sum_range_succ', stirling2]
  | succ n ih =>
    let A := fun j => j * stirling2 n j * x.descFactorial j
    let B := fun j => stirling2 n j * x.descFactorial (j+1)
    calc
      _ = (∑ j ∈ range x, A (j+1)) + ∑ j ∈ range x, B j := by
        rw [sum_range_succ', ← sum_add_distrib]
        simp only [stirling2, zero_mul, add_zero, add_mul, A, B]
      _ = ∑ j ∈ range (x+1), (A j + B j) := by
        rw [sum_add_distrib, sum_range_succ' A, sum_range_succ B]
        simp [A, B, Nat.descFactorial_succ]
      _ = x^(n+1) := by
        rw [pow_succ, ← ih, sum_mul]
        refine sum_congr rfl fun j hj => ?_
        have le := Nat.le_of_lt_succ (mem_range.mp hj)
        simp only [A, B, Nat.descFactorial_succ]
        nlinarith only [congrArg (fun t => t * stirling2 n j * x.descFactorial j)
          (Nat.add_sub_of_le le)]

-- Prime-power argument as in the proof of A006531. A nonunit vanishes modulo its prime-power component by time k.
private lemma periodic {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) (x : ℕ) :
    (x : ZMod k)^(n+k.totient) = (x : ZMod k)^n := by
  rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd,
    Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  rw [← Int.natCast_dvd, ← Nat.modEq_iff_dvd]
  by_cases h : p ∣ x
  · have he : e ≤ n := (Nat.lt_pow_self hp.one_lt).le.trans ((Nat.le_of_dvd hk hd).trans hn)
    have z := (pow_dvd_pow_of_dvd h e).trans (pow_dvd_pow x he)
    exact (z.trans (pow_dvd_pow x (by omega))).modEq_zero_nat.trans z.modEq_zero_nat.symm
  · obtain ⟨t, ht⟩ := Nat.totient_dvd_of_dvd hd
    have u := Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd.mpr h).symm.pow_right e)
    simpa [ht, pow_add, pow_mul] using (u.pow t).mul_left (x^n)

-- The coefficient of column x is choose x x = 1, so no modular division is needed.
private lemma column {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) (x : ℕ) :
    (stirling2 (n+k.totient) x : ZMod k) * x.factorial = (stirling2 n x : ZMod k) * x.factorial := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    have h := periodic hk hn x
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← expand, ← expand, sum_range_succ, sum_range_succ] at h
    simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_self, mul_one,
      Nat.cast_add, Nat.cast_sum, Nat.cast_mul, ← mul_assoc] at h
    exact add_left_cancel ((congrArg (· + _) (sum_congr rfl fun j hj =>
      congrArg (· * (x.choose j : ZMod k)) (ih j (mem_range.mp hj)))).symm.trans h)

private lemma weighted {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) (g : ℕ → ZMod k) :
    (∑ j ∈ range (n+k.totient+1), (stirling2 (n+k.totient) j : ZMod k) * j.factorial * g j) =
    ∑ j ∈ range (n+1), (stirling2 n j : ZMod k) * j.factorial * g j := by
  simp_rw [column hk hn]
  symm
  refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
  have z : (j.factorial : ZMod k) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_factorial hk (by simp at hj; omega))
  rw [z, mul_zero, zero_mul]

theorem OMA.solution : type_of% @OMA.S_oeis_a167137.main := by
  constructor
  · intro k hk
    refine ⟨k, fun n hn => ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa only [a, Nat.cast_sum, Nat.cast_mul, mul_comm, mul_assoc, mul_left_comm] using
      weighted hk hn (fun j => Fintype.card (Nat.Partition j))
  · intro g k hk
    refine ⟨k, fun n hn => ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa only [evalG, Int.cast_sum, Int.cast_mul, Int.cast_natCast, mul_comm, mul_assoc,
      mul_left_comm] using weighted hk hn (fun j => g j)
