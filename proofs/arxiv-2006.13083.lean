import OMAStatements.S_arxiv_2006_13083

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_13083.main := by
  intro f hf j
  have hvanish : ∀ (g : Polynomial ℤ), g.coeff 0 = 0 →
      ∀ (k m : ℕ), m < k → (g ^ k).coeff m = 0 := by
    intro g hg0 k m hmk
    have hdvd : Polynomial.X ^ k ∣ g ^ k :=
      pow_dvd_pow_of_dvd (Polynomial.X_dvd_iff.mpr hg0) k
    exact Polynomial.X_pow_dvd_iff.mp hdvd m hmk
  by_cases hj : 0 ≤ j
  · set m : ℕ := j.toNat
    have hic : ∀ h : Polynomial ℤ, OMA.S_arxiv_2006_13083.integerCoeff h j = h.coeff m := by
      intro h
      simp [OMA.S_arxiv_2006_13083.integerCoeff, hj, m]
    rcases hf with hf0 | hf1
    · refine ⟨0, m + 1, fun n hn => ?_⟩
      rw [hic, hvanish f hf0 n m (by omega)]
      simp
    · set g : Polynomial ℤ := f - 1
      have hg0 : g.coeff 0 = 0 := by
        simp [g, hf1]
      let binomPoly : ℕ → Polynomial ℚ := fun k =>
        (∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℚ))) *
          Polynomial.C ((k.factorial : ℚ)⁻¹)
      have hdesc : ∀ k n : ℕ, k ≤ n →
          (∏ i ∈ Finset.range k, ((n : ℚ) - (i : ℚ))) = (n.descFactorial k : ℚ) := by
        intro k
        induction k with
        | zero =>
          intro n _
          simp
        | succ k ih =>
          intro n hkn
          rw [Finset.prod_range_succ, ih n (Nat.le_of_succ_le hkn), Nat.descFactorial_succ,
            Nat.cast_mul, Nat.cast_sub (Nat.le_of_succ_le hkn), mul_comm]
      have hbinom : ∀ k n : ℕ, k ≤ n → (binomPoly k).eval (n : ℚ) = (n.choose k : ℚ) := by
        intro k n hkn
        dsimp only [binomPoly]
        rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_C]
        have hprod : (∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℚ)).eval (n : ℚ)) =
            ∏ i ∈ Finset.range k, ((n : ℚ) - (i : ℚ)) := by
          refine Finset.prod_congr rfl (fun i _ => ?_)
          simp
        rw [hprod, hdesc k n hkn, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
        have hfac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hfac]
      refine ⟨∑ k ∈ Finset.range (m + 1),
          Polynomial.C (((g ^ k).coeff m : ℤ) : ℚ) * binomPoly k, m, fun n hn => ?_⟩
      rw [hic]
      have hfn : (f ^ n).coeff m =
          ∑ k ∈ Finset.range (m + 1), (g ^ k).coeff m * (n.choose k : ℤ) := by
        have hfadd : f = g + 1 := (sub_add_cancel f 1).symm
        rw [hfadd, add_pow, Polynomial.finset_sum_coeff]
        have hterm : ∀ k ∈ Finset.range (n + 1),
            (g ^ k * 1 ^ (n - k) * (n.choose k : Polynomial ℤ)).coeff m =
              (g ^ k).coeff m * (n.choose k : ℤ) := by
          intro k _
          rw [one_pow, mul_one, Polynomial.coeff_mul_natCast]
        rw [Finset.sum_congr rfl hterm]
        refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn)) ?_).symm
        intro k hk hknot
        rw [Finset.mem_range] at hk hknot
        rw [hvanish g hg0 k m (by omega), zero_mul]
      rw [hfn, Int.cast_sum, Polynomial.eval_finset_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [Finset.mem_range] at hk
      rw [Polynomial.eval_mul, Polynomial.eval_C, hbinom k n (by omega)]
      simp
  · refine ⟨0, 0, fun n _ => ?_⟩
    simp [OMA.S_arxiv_2006_13083.integerCoeff, hj]
