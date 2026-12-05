import OMAStatements.S_arxiv_1906_02623

namespace OMA.P_arxiv_1906_02623

open OMA.S_arxiv_1906_02623

private lemma sum_choose_mul_choose_succ (i j : ℕ) :
    ∑ k ∈ Finset.range (i + 1), i.choose k * (j + 1).choose (k + 1) =
      (i + 1 + j).choose (i + 1) := by
  have hv := Nat.add_choose_eq (j + 1) i (i + 1)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (j + 1).choose a * i.choose b) (i + 1)] at hv
  rw [Finset.sum_range_succ'] at hv
  have hzero : (j + 1).choose 0 * i.choose (i + 1 - 0) = 0 := by
    rw [Nat.sub_zero, Nat.choose_succ_self, mul_zero]
  rw [hzero, add_zero] at hv
  have hcast : j + 1 + i = i + 1 + j := by omega
  rw [hcast] at hv
  rw [hv]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : i + 1 - (k + 1) = i - k := by omega
  rw [hsub, Nat.choose_symm hki, mul_comm]

theorem solution : type_of% @OMA.S_arxiv_1906_02623.main := by
  intro n _
  let L : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i k => ((i.val).choose k.val : ℤ)
  let U : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun k j => ((j.val + 1).choose (k.val + 1) : ℤ)
  have hLU : binomMatrix n = L * U := by
    ext i j
    simp only [binomMatrix, L, U, Matrix.mul_apply, Matrix.of_apply]
    have hnat : (∑ k : Fin n, i.val.choose k.val * (j.val + 1).choose (k.val + 1)) =
        (i.val + 1 + j.val).choose (i.val + 1) := by
      rw [← sum_choose_mul_choose_succ i.val j.val]
      rw [Fin.sum_univ_eq_sum_range (fun k => i.val.choose k * (j.val + 1).choose (k + 1))]
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt)) fun k _ hk => ?_
      have hgt : i.val < k := Nat.not_lt.mp (by simpa [Finset.mem_range] using hk)
      rw [Nat.choose_eq_zero_of_lt hgt, zero_mul]
    exact_mod_cast hnat.symm
  have hL_tri : L.BlockTriangular OrderDual.toDual := by
    intro i k hik
    change i.val < k.val at hik
    simp only [L, Matrix.of_apply]
    exact_mod_cast Nat.choose_eq_zero_of_lt hik
  have hU_tri : U.BlockTriangular id := by
    intro k j hkj
    change j.val < k.val at hkj
    simp only [U, Matrix.of_apply]
    exact_mod_cast Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hkj)
  rw [hLU, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL_tri,
    Matrix.det_of_isUpperTriangular hU_tri]
  have hL1 : (∏ i : Fin n, L i i) = 1 :=
    Finset.prod_eq_one fun i _ => by simp [L]
  have hU1 : (∏ i : Fin n, U i i) = 1 :=
    Finset.prod_eq_one fun i _ => by simp [U]
  rw [hL1, hU1, mul_one]

end OMA.P_arxiv_1906_02623

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_02623.main :=
  OMA.P_arxiv_1906_02623.solution
