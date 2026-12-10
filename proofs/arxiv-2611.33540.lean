import OMAStatements.S_arxiv_2611_33540

/-!
# arxiv-2611.33540, Lemma 4.2: tilted binomial moments

By `integral_binomial`, the expectation is `∑_{k ≤ N} C(N,k) qᵏ (1-q)^{N-k} C(k,r) z^{k-r}`. The
terms with `k < r` vanish. Writing `k = r + j` and using `C(N, r+j) C(r+j, r) = C(N, r) C(N-r, j)`
(`Nat.choose_mul`), the sum becomes `C(N,r) qʳ ∑_j C(N-r, j) (qz)ʲ (1-q)^{N-r-j}`, which is
`C(N,r) qʳ (qz + 1 - q)^{N-r}` by the binomial theorem (`add_pow`).
-/

-- Problem: arXiv 2611.33540, Lemma 4.2 (tilted binomial moments)
-- Credit: @SulkBash

open MeasureTheory ProbabilityTheory Finset
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_33540.main := by
  intro N r q z hr _ _
  rw [integral_binomial]
  simp only [smul_eq_mul]
  set g : ℕ → ℝ := fun k => ((N.choose k : ℝ) * (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (N - k)) *
    ((k.choose r : ℝ) * z ^ (k - r)) with hg
  have hsub : ∑ k ∈ Iic N, g k = ∑ k ∈ Ico r (N + 1), g k := by
    symm
    apply Finset.sum_subset
    · intro k hk
      simp only [mem_Ico] at hk
      simp only [mem_Iic]
      omega
    · intro k hk hk'
      simp only [mem_Iic] at hk
      simp only [mem_Ico, not_and, not_lt] at hk'
      have hkr : k < r := by
        by_contra h
        push Not at h
        have := hk' h
        omega
      simp [hg, Nat.choose_eq_zero_of_lt hkr]
  rw [hsub, Finset.sum_Ico_eq_sum_range, show N + 1 - r = (N - r) + 1 by omega,
    show (1 - (q : ℝ) + q * z) = q * z + (1 - q) by ring, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ N - r := by simp only [mem_range] at hj; omega
  have hc : (N.choose (r + j) : ℝ) * ((r + j).choose r : ℝ) = N.choose r * (N - r).choose j := by
    have : N.choose (r + j) * (r + j).choose r = N.choose r * (N - r).choose (r + j - r) :=
      Nat.choose_mul (by omega : r ≤ r + j)
    rw [show r + j - r = j by omega] at this
    exact_mod_cast this
  simp only [hg]
  rw [show r + j - r = j by omega, show N - (r + j) = N - r - j by omega, pow_add, mul_pow]
  linear_combination ((q : ℝ) ^ r * (q : ℝ) ^ j * (1 - (q : ℝ)) ^ (N - r - j) * z ^ j) * hc
