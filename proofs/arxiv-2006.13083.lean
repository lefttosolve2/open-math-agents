import OMAStatements.S_arxiv_2006_13083
import Mathlib

/-!
For negative `j` the coefficient is zero. If `f.coeff 0 = 0` then `X ^ n` divides `f ^ n`, so the
coefficient vanishes for `n > j`. If `f.coeff 0 = 1` write `f = X * g + 1`; the binomial theorem gives
`(f ^ n).coeff m = ∑ k ≤ m, choose n k * (g ^ k).coeff (m - k)` for `n ≥ m`, and `choose n k` is the
value at `n` of the rational polynomial `descPochhammer ℚ k / k !`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_13083.main := by
  intro f hf0 j
  unfold OMA.S_arxiv_2006_13083.integerCoeff
  by_cases hj : 0 ≤ j
  swap
  · exact ⟨0, 0, fun n _ => by simp [hj]⟩
  simp only [if_pos hj]
  set m := j.toNat
  rcases hf0 with h0 | h1
  · refine ⟨0, m + 1, fun n hn => ?_⟩
    have hX : (Polynomial.X : Polynomial ℤ) ^ n ∣ f ^ n :=
      pow_dvd_pow_of_dvd (Polynomial.X_dvd_iff.mpr h0) n
    rw [Polynomial.X_pow_dvd_iff.mp hX m (by omega)]
    simp
  · set g := f.divX
    have hf : f = Polynomial.X * g + 1 := by
      have := Polynomial.divX_mul_X_add f
      rw [h1, map_one] at this
      rw [mul_comm]
      exact this.symm
    have key : ∀ n ≥ m, (f ^ n).coeff m =
        ∑ k ∈ Finset.range (m + 1), (n.choose k : ℤ) * (g ^ k).coeff (m - k) := by
      intro n hn
      rw [hf, add_pow, Polynomial.finsetSum_coeff]
      have hterm : ∀ k, ((Polynomial.X * g) ^ k * 1 ^ (n - k) * (n.choose k : Polynomial ℤ)).coeff m
          = if k ≤ m then (n.choose k : ℤ) * (g ^ k).coeff (m - k) else 0 := by
        intro k
        rw [one_pow, mul_one, ← map_natCast Polynomial.C, Polynomial.coeff_mul_C, mul_pow,
          Polynomial.coeff_X_pow_mul']
        split_ifs <;> ring
      simp only [hterm]
      rw [← Finset.sum_subset (s₁ := Finset.range (m + 1))
        (by intro k hk; simp only [Finset.mem_range] at hk ⊢; omega)
        (fun k hk hk' => by
          simp only [Finset.mem_range] at hk hk'
          rw [if_neg (by omega)])]
      exact Finset.sum_congr rfl (fun k hk => by
        simp only [Finset.mem_range] at hk
        rw [if_pos (by omega)])
    refine ⟨∑ k ∈ Finset.range (m + 1), Polynomial.C (((g ^ k).coeff (m - k) : ℤ) : ℚ) *
      (Polynomial.C ((k.factorial : ℚ)⁻¹) * descPochhammer ℚ k), m, fun n hn => ?_⟩
    rw [key n hn]
    push_cast
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Nat.cast_choose_eq_descPochhammer_div ℚ]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    ring
