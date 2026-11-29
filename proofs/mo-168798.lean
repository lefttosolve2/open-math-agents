import OMAStatements.S_mo_168798
import Mathlib

/-!
# MO 168798: explicit inverse of the Vandermonde matrix via Lagrange polynomials

AI-assisted (Claude). Credit: @timlantin.
Source: https://mathoverflow.net/questions/168798

The i-th column of the candidate inverse lists the coefficients of the i-th
Lagrange basis polynomial `L x i`, which has degree less than `n`. Hence the
`(k, i)` entry of `V * Minv` is the evaluation of `L x i` at `x k`, which is
`1` if `k = i` and `0` otherwise. The other product follows since a one-sided
inverse of a square matrix over a field is two-sided.
-/

namespace OMA.P168798

open OMA.S_mo_168798

theorem eval_L {K : Type*} [Field K] {n : ℕ} (x : Fin n → K)
    (hx : Function.Injective x) (k i : Fin n) :
    (L x i).eval (x k) = if k = i then 1 else 0 := by
  unfold L
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  split_ifs with h
  · subst h
    refine inv_mul_cancel₀ ?_
    rw [Finset.prod_ne_zero_iff]
    intro m hm
    rw [sub_ne_zero]
    intro hkm
    exact (Finset.ne_of_mem_erase hm) (hx hkm).symm
  · have hz : (Finset.univ.erase i).prod (fun m => x k - x m) = 0 :=
      Finset.prod_eq_zero (i := k) (Finset.mem_erase.mpr ⟨h, Finset.mem_univ k⟩) (sub_self _)
    rw [hz, mul_zero]

theorem natDegree_L_lt {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) (i : Fin n) :
    (L x i).natDegree < n := by
  unfold L
  refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
  refine lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _) ?_
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have := i.pos
  omega

theorem left_inv {K : Type*} [Field K] {n : ℕ} (x : Fin n → K)
    (hx : Function.Injective x) : V x * Minv x = (1 : Matrix (Fin n) (Fin n) K) := by
  ext k i
  rw [Matrix.mul_apply, Matrix.one_apply, ← eval_L x hx k i,
    Polynomial.eval_eq_sum_range' (natDegree_L_lt x i),
    ← Fin.sum_univ_eq_sum_range (fun j => (L x i).coeff j * x k ^ j) n]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem right_inv {K : Type*} [Field K] {n : ℕ} (x : Fin n → K)
    (hx : Function.Injective x) : Minv x * V x = (1 : Matrix (Fin n) (Fin n) K) := by
  have h := left_inv x hx
  exact mul_eq_one_comm.mp h

end OMA.P168798

theorem OMA.solution : type_of% @OMA.S_mo_168798.main := by
  intro K _ n x hx
  exact ⟨OMA.P168798.left_inv x hx, OMA.P168798.right_inv x hx⟩
