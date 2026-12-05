import OMAStatements.S_arxiv_2006_13083

-- Proof of pending statement arxiv-2006.13083 (pull request 140660), faithful to Uwe Nagel Lemma 5.17.
-- For j < 0, integerCoeff (f ^ n) j = 0 so p = 0 works.
-- For j >= 0 (k = j.toNat):
--   If f.coeff 0 = 0, then (f ^ n).coeff k = 0 for all n >= k + 1, so p = 0 works.
--   If f.coeff 0 = 1, write f = 1 + g with g.coeff 0 = 0; then (g ^ i).coeff k = 0 for i > k,
--   so by the binomial theorem, for all n >= k,
--   (f ^ n).coeff k = sum_{i=0}^k (n.choose i) * (g ^ i).coeff k,
--   which is a rational polynomial in n via falling factorials.

namespace Arxiv200613083Proof

open OMA.S_arxiv_2006_13083 Polynomial

lemma coeff_pow_eq_zero_of_lt {g : Polynomial ℤ} (hg : g.coeff 0 = 0) :
    ∀ i k : ℕ, k < i → (g ^ i).coeff k = 0 := by
  intro i
  induction i with
  | zero => intro k hk; omega
  | succ i ih =>
    intro k hk
    rw [pow_succ, Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    simp at hx
    by_cases hb : x.2 = 0
    · rw [hb, hg, mul_zero]
    · have ha : x.1 < i := by omega
      rw [ih x.1 ha, zero_mul]

noncomputable def fallPoly (i : ℕ) : Polynomial ℚ :=
  ∏ m ∈ Finset.range i, (X - C (m : ℚ))

lemma eval_fallPoly (i n : ℕ) (hin : i ≤ n) :
    (fallPoly i).eval (n : ℚ) = (i.factorial : ℚ) * (n.choose i : ℚ) := by
  induction i with
  | zero => simp [fallPoly]
  | succ i ih =>
    have hi : i ≤ n := by omega
    rw [fallPoly, Finset.prod_range_succ, eval_mul, eval_sub, eval_X, eval_C]
    change (fallPoly i).eval (n : ℚ) * ((n : ℚ) - (i : ℚ)) = _
    rw [ih hi]
    have hsub : ((n : ℚ) - (i : ℚ)) = ((n - i : ℕ) : ℚ) := by
      rw [Nat.cast_sub hi]
    rw [hsub, mul_assoc, ← Nat.cast_mul, ← Nat.choose_succ_right_eq n i]
    rw [Nat.factorial_succ]
    push_cast
    ring

theorem main_proof : ∀ f : Polynomial ℤ, (f.coeff 0 = 0 ∨ f.coeff 0 = 1) →
    ∀ j : ℤ, ∃ p : Polynomial ℚ, ∃ N : ℕ, ∀ n ≥ N,
      p.eval (n : ℚ) = (integerCoeff (f ^ n) j : ℚ) := by
  intro f hf j
  by_cases hj : 0 ≤ j
  · set k := j.toNat
    have hcoef : ∀ n : ℕ, integerCoeff (f ^ n) j = (f ^ n).coeff k := by
      intro n
      unfold integerCoeff
      rw [if_pos hj]
    rcases hf with hf0 | hf1
    · refine ⟨0, k + 1, ?_⟩
      intro n hn
      rw [hcoef, coeff_pow_eq_zero_of_lt hf0 n k (by omega)]
      simp
    · let g : Polynomial ℤ := f - 1
      have hg0 : g.coeff 0 = 0 := by
        simp [g, hf1]
      have hf_eq : f = g + 1 := by
        dsimp [g]; ring
      let p : Polynomial ℚ :=
        ∑ i ∈ Finset.range (k + 1),
          C (((g ^ i).coeff k : ℚ) / (i.factorial : ℚ)) * fallPoly i
      refine ⟨p, k, ?_⟩
      intro n hn
      rw [hcoef, hf_eq, add_pow]
      simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_natCast]
      have htrunc :
          ∑ i ∈ Finset.range (n + 1), (g ^ i).coeff k * (n.choose i : ℤ) =
          ∑ i ∈ Finset.range (k + 1), (g ^ i).coeff k * (n.choose i : ℤ) := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro i hi hni
        simp only [Finset.mem_range] at hi hni
        rw [coeff_pow_eq_zero_of_lt hg0 i k (by omega), zero_mul]
      rw [htrunc]
      dsimp only [p]
      rw [Polynomial.eval_finsetSum]
      push_cast
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [eval_mul, eval_C, eval_fallPoly i n (by omega)]
      have hfac : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      field_simp [hfac]
  · refine ⟨0, 0, ?_⟩
    intro n _
    unfold integerCoeff
    rw [if_neg hj]
    simp

end Arxiv200613083Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_13083.main :=
  Arxiv200613083Proof.main_proof
