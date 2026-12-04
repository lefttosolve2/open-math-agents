import OMAStatements.S_arxiv_1906_02623

open OMA.S_arxiv_1906_02623

namespace OMA.P_arxiv_1906_02623

lemma vand (i j N : ℕ) (hj : j < N) :
    ∑ k ∈ Finset.range N, (i.choose k) * ((j + 1).choose (k + 1)) = (i + 1 + j).choose (i + 1) := by
  have h1 : (i + 1 + j).choose (i + 1) = (i + (j + 1)).choose j := by
    rw [show i + 1 + j = i + (j + 1) by ring]
    rw [Nat.choose_symm_of_eq_add]; ring
  rw [h1, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h2 : ∀ k ∈ Finset.range (j + 1), i.choose k * (j + 1).choose (j - k)
      = i.choose k * (j + 1).choose (k + 1) := by
    intro k hk
    rw [Finset.mem_range] at hk
    congr 1
    rw [Nat.choose_symm_of_eq_add]; omega
  rw [Finset.sum_congr rfl h2]
  symm
  apply Finset.sum_subset
  · intro k hk; simp [Finset.mem_range] at hk ⊢; omega
  · intro k hk hk'
    simp [Finset.mem_range] at hk hk'
    rw [Nat.choose_eq_zero_of_lt (show j + 1 < k + 1 by omega), mul_zero]

end OMA.P_arxiv_1906_02623

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_02623.main := by
  intro n _
  let L : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i k => (((i : ℕ)).choose (k : ℕ) : ℤ)
  let U : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun k j => ((((j : ℕ) + 1)).choose ((k : ℕ) + 1) : ℤ)
  have hLU : binomMatrix n = L * U := by
    ext i j
    simp only [binomMatrix, L, U, Matrix.mul_apply, Matrix.of_apply]
    rw [← OMA.P_arxiv_1906_02623.vand i j n j.isLt]
    push_cast
    rw [Fin.sum_univ_eq_sum_range (fun k => ((i : ℕ).choose k : ℤ) * (((j : ℕ) + 1).choose (k + 1) : ℤ))]
  have hL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [L]
    · intro i k hik
      simp only [L, Matrix.of_apply]
      rw [Nat.choose_eq_zero_of_lt (by exact hik)]
      simp
  have hU : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [U]
    · intro k j hjk
      simp only [U, Matrix.of_apply]
      rw [Nat.choose_eq_zero_of_lt]
      · simp
      · have : (j : ℕ) < k := hjk
        omega
  rw [hLU, Matrix.det_mul, hL, hU, mul_one]
