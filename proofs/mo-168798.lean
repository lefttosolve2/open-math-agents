import OMAStatements.S_mo_168798

namespace OMA.X_mo_168798
open OMA.S_mo_168798 Polynomial

theorem natDeg_lt {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) (i : Fin n) :
    (L x i).natDegree < n := by
  unfold L
  have h1 := natDegree_C_mul_le ((Finset.prod (Finset.univ.erase i) (fun m => x i - x m))⁻¹)
    (Finset.prod (Finset.univ.erase i) (fun m => Polynomial.X - Polynomial.C (x m)))
  have h2 : (Finset.prod (Finset.univ.erase i)
      (fun m => Polynomial.X - Polynomial.C (x m))).natDegree ≤ n - 1 := by
    refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
    calc ∑ m ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (x m)).natDegree
        = ∑ m ∈ Finset.univ.erase i, 1 := by
          apply Finset.sum_congr rfl; intro m _; exact natDegree_X_sub_C _
      _ = n - 1 := by simp [Finset.card_erase_of_mem]
  have := i.isLt
  omega

theorem eval_L {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) (hx : Function.Injective x)
    (k i : Fin n) : (L x i).eval (x k) = if k = i then 1 else 0 := by
  unfold L
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  split_ifs with h
  · subst h
    apply inv_mul_cancel₀
    rw [Finset.prod_ne_zero_iff]
    intro m hm
    rw [sub_ne_zero]
    intro e
    exact (Finset.mem_erase.mp hm).1 (hx e).symm
  · apply mul_eq_zero_of_right
    exact Finset.prod_eq_zero (i := k) (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩) (sub_self _)

theorem VM {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) (hx : Function.Injective x) :
    V x * Minv x = 1 := by
  ext k i
  rw [Matrix.mul_apply, Matrix.one_apply, ← eval_L x hx k i,
    eval_eq_sum_range' (natDeg_lt x i)]
  rw [← Fin.sum_univ_eq_sum_range (fun j => (L x i).coeff j * x k ^ j) n]
  apply Finset.sum_congr rfl
  intro j _
  simp [V, Minv, mul_comm]

end OMA.X_mo_168798

theorem OMA.solution : type_of% @OMA.S_mo_168798.main := by
  intro K _ n x hx
  have h := OMA.X_mo_168798.VM x hx
  exact ⟨h, mul_eq_one_comm.mp h⟩
