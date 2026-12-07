import OMAStatements.S_oeis_a379104
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-! Common recurrences for the elementary symmetric sums of Fibonacci and Lucas prefixes. -/

open Finset Polynomial Matrix OMA.S_oeis_a379104
open scoped Polynomial

private abbrev Index (k : ℕ) := Σ r : Fin (k + 1), Fin (r.val + 1)

private def mon (x y : ℤ) (r i : ℕ) := x ^ i * y ^ (r - i)

private noncomputable def state (u : ℕ → ℤ) (k n : ℕ) (v : Index k) :=
  mon (u n) (u (n + 1)) v.1 v.2 * elementary u (k - v.1.val) n

-- The two terms advance the current homogeneous block and its next neighbor.
private def T (k : ℕ) : Matrix (Index k) (Index k) ℤ := fun v w =>
  (if w.1 = v.1 then ((v.1.val - v.2.val).choose w.2.val : ℤ) else 0) +
  (if w.1.val = v.1.val + 1 ∧ 0 < w.2.val then
    ((v.1.val - v.2.val).choose (w.2.val - 1) : ℤ) else 0)

private theorem binomial (x y : ℤ) {r i : ℕ} (hi : i ≤ r) :
    (∑ j ∈ range (r + 1), ((r - i).choose j : ℤ) * mon x y r j) = mon y (x + y) r i := by
  unfold mon
  rw [add_pow, mul_sum, ← sum_subset (range_mono (show r - i + 1 ≤ r + 1 by omega))]
  · apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [show r - j = i + (r - i - j) by omega, pow_add]
    ring
  · intro j _ hj
    simp [Nat.choose_eq_zero_of_lt (show r - i < j by simp at hj; omega)]

private theorem shifted (x y : ℤ) {r i : ℕ} (hi : i ≤ r) :
    (∑ j ∈ range (r + 2), (if 0 < j then ((r - i).choose (j - 1) : ℤ) else 0) *
      mon x y (r + 1) j) = x * mon y (x + y) r i := by
  rw [← binomial x y hi, mul_sum, sum_range_succ']
  simp [mon, pow_succ, mul_assoc, mul_comm]

private theorem dimension (k : ℕ) : Fintype.card (Index k) = (k + 1) * (k + 2) / 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun r => r + 1)]
  have h := sum_range_id (k + 2)
  rw [sum_range_succ'] at h
  simpa [Nat.mul_comm] using h

private theorem step (u : ℕ → ℤ) (hu : ∀ n, u (n + 2) = u n + u (n + 1)) (k n : ℕ) :
    T k *ᵥ state u k n = state u k (n + 1) := by
  ext ⟨r, i⟩
  have hi := Nat.le_of_lt_succ i.isLt
  let x := u n
  let y := u (n + 1)
  unfold mulVec dotProduct T
  simp only [add_mul, sum_add_distrib, Fintype.sum_sigma]
  rw [sum_eq_single r (fun s _ hs => by simp [hs]) (by simp)]
  simp only [if_true, state, ← mul_assoc, ← sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => ((r.val - i.val).choose j : ℤ) * mon x y r j),
    binomial x y hi, hu]
  by_cases hr : r.val < k
  · let s : Fin (k + 1) := ⟨r.val + 1, by omega⟩
    rw [sum_eq_single s]
    · simp only [s, true_and]
      rw [Fin.sum_univ_eq_sum_range (fun j => (if 0 < j then ((r.val - i.val).choose (j - 1) : ℤ)
        else 0) * mon x y (r.val + 1) j), shifted x y hi]
      have e : k - (r.val + 1) + 1 = k - r.val := by omega
      have nextElem (j : ℕ) :
          elementary u (j + 1) (n + 1) = elementary u (j + 1) n + u n * elementary u j n := by
        simp only [elementary, prod_range_succ, mul_add, mul_one, coeff_add, ← mul_assoc,
          coeff_mul_X, coeff_mul_C, mul_comm (u n)]
      rw [← e, nextElem, e]
      dsimp [x, y]
      ring
    · intro t _ ht
      have ne : t.val ≠ r.val + 1 := fun h => ht (Fin.ext h)
      simp [ne]
    · simp
  · have eq : r.val = k := by have := r.isLt; omega
    rw [sum_eq_zero]
    · simp [eq, x, y, elementary, coeff_zero_eq_eval_zero, eval_prod]
    · intro s _
      have ne : s.val ≠ r.val + 1 := by have := s.isLt; omega
      simp [ne]

private def block (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
  fun i j => (r - i.val).choose j.val

-- Reversing the columns of the binomial block makes it unitriangular.
private theorem block_det (r : ℕ) : (block r).det ≠ 0 := by
  let M := (block r).submatrix id Fin.revPerm
  have tri : M.IsUpperTriangular := by
    intro i j h
    change ((r - i.val).choose ((r + 1) - (j.val + 1)) : ℤ) = 0
    change j.val < i.val at h
    simp [Nat.choose_eq_zero_of_lt (show r - i.val < r - j.val by have := i.isLt; omega)]
  have diag (i : Fin (r + 1)) : M i i = 1 := by
    change ((r - i.val).choose ((r + 1) - (i.val + 1)) : ℤ) = 1
    simp
  intro hz
  have h := Matrix.det_permute' Fin.revPerm (block r)
  change M.det = _ at h
  simp [det_of_isUpperTriangular tri, diag, hz] at h

private def fiber (k : ℕ) (r : Fin (k + 1)) : Fin (r.val + 1) ≃ {v : Index k // v.1 = r} where
  toFun j := ⟨⟨r, j⟩, rfl⟩
  invFun := fun ⟨⟨_, j⟩, h⟩ => h ▸ j
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨s, j⟩, h⟩; change s = r at h; subst s; rfl

private theorem det_ne (k : ℕ) : (T k).det ≠ 0 := by
  classical
  have tri : (T k).BlockTriangular Sigma.fst := by
    intro v w h
    change w.1 < v.1 at h
    have ne : w.1.val ≠ v.1.val + 1 := by change w.1.val < v.1.val at h; omega
    simp [T, ne_of_lt h, ne]
  rw [tri.det_fintype]
  refine prod_ne_zero_iff.mpr fun r _ => ?_
  rw [← Matrix.det_submatrix_equiv_self (fiber k r)]
  convert block_det r.val using 2
  ext i j
  change T k ⟨r, i⟩ ⟨r, j⟩ = block r.val i j
  simp [T, block]

-- Cayley-Hamilton annihilates the state, so it annihilates its first coordinate.
private theorem recurrence (u : ℕ → ℤ) (hu : ∀ n, u (n + 2) = u n + u (n + 1)) (k : ℕ) :
    IsRecurrence (T k).charpoly u k := by
  intro n
  have iter (i : ℕ) : T k ^ i *ᵥ state u k n = state u k (n + i) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', ← mulVec_mulVec, ih, step u hu, Nat.add_assoc]
  have h := aeval_self_charpoly (T k)
  rw [aeval_eq_sum_range] at h
  have hv := congrArg (· *ᵥ state u k n) h
  simp only [sum_mulVec, smul_mulVec, zero_mulVec, iter] at hv
  simpa [state, mon, Finset.sum_apply, smul_eq_mul] using congrFun hv (⟨0, 0⟩ : Index k)

theorem OMA.solution : type_of% @OMA.S_oeis_a379104.main := by
  intro k _
  refine ⟨(T k).charpoly, charpoly_monic _, ?_, ?_, recurrence a (fun _ => rfl) k,
    recurrence b (fun _ => rfl) k⟩
  · rw [charpoly_natDegree_eq_dim, dimension]
  · intro hz
    apply det_ne k
    rw [det_eq_sign_charpoly_coeff, hz, mul_zero]
