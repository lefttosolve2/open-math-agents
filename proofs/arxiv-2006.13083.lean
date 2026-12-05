import OMAStatements.S_arxiv_2006_13083

open OMA.S_arxiv_2006_13083 Polynomial

private lemma coeff_pow_zero_of_lt {g : Polynomial ℤ} (hg : g.coeff 0 = 0) :
    ∀ (k m : ℕ), m < k → (g ^ k).coeff m = 0 := by
  intro k
  induction k with
  | zero => intro m h; omega
  | succ k ih =>
    intro m h
    rw [pow_succ, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hsum : ij.1 + ij.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
    by_cases hj : ij.2 = 0
    · rw [hj, hg, mul_zero]
    · have hi : ij.1 < k := by omega
      rw [ih ij.1 hi, zero_mul]

private noncomputable def choosePoly (k : ℕ) : Polynomial ℚ :=
  Polynomial.C (1 / (k.factorial : ℚ)) * ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℚ))

private lemma prod_sub_eq_descFactorial (k n : ℕ) :
    (∏ i ∈ Finset.range k, ((n : ℚ) - (i : ℚ))) = (n.descFactorial k : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
    by_cases hkn : k ≤ n
    · rw [Nat.cast_mul, Nat.cast_sub hkn]
      ring
    · push_neg at hkn
      have h1 : n.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.2 hkn
      rw [h1]
      simp

private lemma eval_choosePoly (k n : ℕ) :
    (choosePoly k).eval (n : ℚ) = (n.choose k : ℚ) := by
  simp only [choosePoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, prod_sub_eq_descFactorial]
  have hfac : (k.factorial : ℚ) * (n.choose k : ℚ) = (n.descFactorial k : ℚ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  have hk0 : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [hk0]
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_13083.main := by
  intro f hf j
  by_cases hj : 0 ≤ j
  · set m := j.toNat
    rcases hf with hf0 | hf1
    · refine ⟨0, m + 1, fun n hn => ?_⟩
      simp only [Polynomial.eval_zero, integerCoeff, hj, ↓reduceIte]
      rw [coeff_pow_zero_of_lt hf0 n m (by omega)]
      simp
    · set g : Polynomial ℤ := f - 1
      have hg0 : g.coeff 0 = 0 := by simp [g, hf1]
      have hf_eq : f = g + 1 := by simp [g]
      refine ⟨∑ k ∈ Finset.range (m + 1),
        Polynomial.C (((g ^ k).coeff m : ℤ) : ℚ) * choosePoly k, m, fun n hn => ?_⟩
      simp only [integerCoeff, hj, ↓reduceIte]
      have hpow : (f ^ n).coeff m =
          ∑ k ∈ Finset.range (n + 1), (g ^ k).coeff m * (n.choose k : ℤ) := by
        rw [hf_eq, add_pow, Polynomial.finset_sum_coeff]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [one_pow, mul_one, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C]
      have htrunc :
          ∑ k ∈ Finset.range (n + 1), (g ^ k).coeff m * (n.choose k : ℤ) =
          ∑ k ∈ Finset.range (m + 1), (g ^ k).coeff m * (n.choose k : ℤ) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
        simp only [Finset.mem_range, not_lt] at hk
        rw [coeff_pow_zero_of_lt hg0 k m (by omega), zero_mul]
      rw [hpow, htrunc]
      simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        eval_choosePoly, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  · refine ⟨0, 0, fun n _ => ?_⟩
    simp [integerCoeff, hj]
