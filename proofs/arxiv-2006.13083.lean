import OMAStatements.S_arxiv_2006_13083

namespace OMA.P_arxiv_2006_13083
open OMA.S_arxiv_2006_13083 Polynomial

private lemma coeff_pow_eq_zero_of_coeff_zero {g : Polynomial ℤ} (hg : g.coeff 0 = 0) :
    ∀ (m k : ℕ), k < m → (g ^ m).coeff k = 0 := by
  have hdvd : Polynomial.X ∣ g := Polynomial.X_dvd_iff.mpr hg
  obtain ⟨q, rfl⟩ := hdvd
  intro m k hkm
  rw [mul_pow, Polynomial.coeff_X_pow_mul']
  rw [if_neg (not_le.mpr hkm)]

theorem solution : ∀ f : Polynomial ℤ, (f.coeff 0 = 0 ∨ f.coeff 0 = 1) →
    ∀ j : ℤ, ∃ p : Polynomial ℚ, ∃ N : ℕ, ∀ n ≥ N,
      p.eval (n : ℚ) = (integerCoeff (f ^ n) j : ℚ) := by
  intro f hf j
  by_cases hj : 0 ≤ j
  · set k : ℕ := j.toNat
    have hint : ∀ g : Polynomial ℤ, integerCoeff g j = g.coeff k := fun g => if_pos hj
    simp_rw [hint]
    rcases hf with h0 | h1
    · refine ⟨0, k + 1, fun n hn => ?_⟩
      rw [Polynomial.eval_zero, coeff_pow_eq_zero_of_coeff_zero h0 n k (by omega), Int.cast_zero]
    · set g : Polynomial ℤ := f - 1
      have hg0 : g.coeff 0 = 0 := by simp [g, h1]
      have hf_eq : f = g + 1 := by dsimp only [g]; ring
      let p : Polynomial ℚ :=
        ∑ m ∈ Finset.range (k + 1),
          Polynomial.C (((g ^ m).coeff k : ℚ) / (m.factorial : ℚ)) * descPochhammer ℚ m
      refine ⟨p, k, fun n hn => ?_⟩
      have hbinom : (f ^ n).coeff k =
          ∑ m ∈ Finset.range (k + 1), (n.choose m : ℤ) * (g ^ m).coeff k := by
        rw [hf_eq, add_pow]
        simp only [one_pow, mul_one, Polynomial.finset_sum_coeff, Polynomial.coeff_mul_natCast,
          mul_comm _ (n.choose _ : ℤ)]
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + 1)) ?_
        intro m _ hmnot
        have hkm : k < m := by
          rw [Finset.mem_range] at hmnot
          omega
        rw [coeff_pow_eq_zero_of_coeff_zero hg0 m k hkm, mul_zero]
      rw [hbinom, Int.cast_sum]
      simp only [p, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Int.cast_mul, Int.cast_natCast]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hpoch : (descPochhammer ℚ m).eval (n : ℚ) = (n.descFactorial m : ℚ) := by
        rw [descPochhammer_eval_eq_descFactorial]
      have hchoose : (n.choose m : ℚ) * (m.factorial : ℚ) = (n.descFactorial m : ℚ) := by
        have := Nat.descFactorial_eq_factorial_mul_choose n m
        have hcast : (n.descFactorial m : ℚ) = (m.factorial : ℚ) * (n.choose m : ℚ) := by
          exact_mod_cast this
        linarith
      have hfac_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [hpoch, ← hchoose]
      field_simp [hfac_ne]
  · refine ⟨0, 0, fun n _ => ?_⟩
    simp [integerCoeff, hj]

end OMA.P_arxiv_2006_13083

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_13083.main := OMA.P_arxiv_2006_13083.solution
