import OMAStatements.S_arxiv_1906_02623

-- Credit: @Oceanswave

/-!
The matrix `binomMatrix n` with entries `C(i + 1 + j, i + 1)` admits the unitriangular LU
factorization `L * U` where `L_{i,k} = C(i, k)` (lower unitriangular) and
`U_{k,j} = C(j + 1, k + 1)` (upper unitriangular), by Vandermonde's identity. Hence
`det (binomMatrix n) = det L * det U = 1 * 1 = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_02623.main := by
  intro n _
  let L : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i k => ((i : ℕ).choose (k : ℕ) : ℤ)
  let U : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun k j => (((j : ℕ) + 1).choose ((k : ℕ) + 1) : ℤ)
  have hLU : L * U = OMA.S_arxiv_1906_02623.binomMatrix n := by
    ext i j
    simp only [L, U, OMA.S_arxiv_1906_02623.binomMatrix, Matrix.mul_apply, Matrix.of_apply]
    have hnat : ∑ k : Fin n, (i : ℕ).choose (k : ℕ) * ((j : ℕ) + 1).choose ((k : ℕ) + 1) =
        ((i : ℕ) + 1 + (j : ℕ)).choose ((i : ℕ) + 1) := by
      set a : ℕ := i.val
      set b : ℕ := j.val
      rw [Fin.sum_univ_eq_sum_range (fun k => a.choose k * (b + 1).choose (k + 1))]
      have hsub : ∑ k ∈ Finset.range (a + 1), a.choose k * (b + 1).choose (k + 1) =
          ∑ k ∈ Finset.range n, a.choose k * (b + 1).choose (k + 1) := by
        apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt))
        intro k _ hk
        rw [Finset.mem_range] at hk
        rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
      rw [← hsub]
      symm
      rw [show a + 1 + b = (b + 1) + a by omega, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y => (b + 1).choose x * a.choose y) (a + 1),
        Finset.sum_range_succ']
      rw [Nat.sub_zero, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self a), mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show a + 1 - (k + 1) = a - k by omega, Nat.choose_symm hka, mul_comm]
    calc ∑ k : Fin n, ((i : ℕ).choose (k : ℕ) : ℤ) * (((j : ℕ) + 1).choose ((k : ℕ) + 1) : ℤ)
        = ((∑ k : Fin n, (i : ℕ).choose (k : ℕ) * ((j : ℕ) + 1).choose ((k : ℕ) + 1) : ℕ) : ℤ) := by
          simp only [Nat.cast_sum, Nat.cast_mul]
      _ = (((i : ℕ) + 1 + (j : ℕ)).choose ((i : ℕ) + 1) : ℤ) := congrArg Nat.cast hnat
  have hL : L.IsLowerTriangular := by
    intro i k hik
    have hlt : (i : ℕ) < (k : ℕ) := OrderDual.toDual_lt_toDual.mp hik
    simp only [L, Matrix.of_apply, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  have hU : U.IsUpperTriangular := by
    intro k j hjk
    have hlt : (j : ℕ) + 1 < (k : ℕ) + 1 := Nat.succ_lt_succ hjk
    simp only [U, Matrix.of_apply, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  rw [← hLU, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL,
    Matrix.det_of_isUpperTriangular hU]
  simp only [L, U, Matrix.of_apply, Nat.choose_self, Nat.cast_one, Finset.prod_const_one, mul_one]
