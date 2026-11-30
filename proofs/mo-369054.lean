import OMAStatements.S_mo_369054
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin

-- Problem: the Coxeter matrix of the hereditary Nakayama algebra A_n has period n + 1
-- (MathOverflow 369054, the case r = n)
-- Proof: C K = -Cᵀ for the matrix K with rows e_(i+1) (i < n - 1) and last row -(1, …, 1);
-- since det C = 1 this gives M = K. Then e_0 K^k = e_k for k < n, e_0 K^n = -(1, …, 1),
-- e_0 K^(n+1) = e_0, and every e_j = e_0 K^j, so K^(n+1) = 1 while e_0 K^k ≠ e_0 for k ≤ n.

namespace OMA.P369054

open OMA.S_mo_369054 Matrix

/-- The explicit form of `M_{m+1,m+1}`. -/
def K (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := fun i j =>
  if (i : ℕ) = m then -1 else if (i : ℕ) + 1 = j then 1 else 0

theorem sum_shift {m : ℕ} (f : Fin m → ℤ) (t : ℕ) :
    ∑ l : Fin m, (if (l : ℕ) + 1 = t then f l else 0) =
      if h : 1 ≤ t ∧ t ≤ m then f ⟨t - 1, by omega⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨t - 1, by omega⟩]
    · simp only [if_pos (show t - 1 + 1 = t by omega)]
    · intro l _ hl
      rw [if_neg]
      intro hl'
      apply hl
      ext
      simp only
      omega
    · simp
  · apply Finset.sum_eq_zero
    intro l _
    rw [if_neg]
    have := l.isLt
    omega

theorem CK (m : ℕ) : C (m + 1) * K m = -(C (m + 1)).transpose := by
  ext i j
  simp only [mul_apply, neg_apply, transpose_apply, C, K]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, if_true, Fin.le_last]
  have hl : ∀ l : Fin m, (l : ℕ) ≠ m := fun l => l.isLt.ne
  simp only [hl, if_false, mul_ite, mul_one, mul_zero]
  rw [sum_shift (fun l : Fin m => if i ≤ Fin.castSucc l then (1 : ℤ) else 0) (j : ℕ)]
  have hj := j.isLt
  have hi := i.isLt
  split_ifs with h1 h2 h3 h3 h2 <;> simp only [Fin.le_def, Fin.val_castSucc] at * <;> omega

theorem detC (m : ℕ) : (C (m + 1)).det = 1 := by
  rw [det_of_isUpperTriangular]
  · simp [C]
  · intro i j hij
    simp only [C]
    rw [if_neg]
    exact not_le.2 hij

theorem M_eq (m : ℕ) : M (m + 1) = K m := by
  have hu : IsUnit (C (m + 1)).det := by rw [detC]; exact isUnit_one
  unfold M
  rw [show (C (m + 1)).transpose = -(C (m + 1) * K m) by rw [CK, neg_neg], mul_neg, neg_neg,
    ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]

/-- Standard row vector. -/
def e {m : ℕ} (i : Fin (m + 1)) : Fin (m + 1) → ℤ := Pi.single i 1

theorem row_K {m : ℕ} (i : Fin (m + 1)) (hi : (i : ℕ) < m) :
    e i ᵥ* K m = e ⟨i + 1, by omega⟩ := by
  rw [e, single_one_vecMul]
  funext j
  simp only [row, K, e, Pi.single_apply, hi.ne, if_false, Fin.ext_iff]
  split_ifs <;> omega

theorem row_last (m : ℕ) : e (Fin.last m) ᵥ* K m = -(fun _ => 1) := by
  rw [e, single_one_vecMul]
  funext j
  simp [row, K]

theorem ones_K (m : ℕ) : (fun _ => (1 : ℤ)) ᵥ* K m = -e 0 := by
  funext j
  simp only [vecMul, dotProduct, one_mul, K]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, if_true]
  have hl : ∀ l : Fin m, (l : ℕ) ≠ m := fun l => l.isLt.ne
  simp only [hl, if_false]
  rw [sum_shift (fun _ => (1 : ℤ)) (j : ℕ)]
  have hj := j.isLt
  simp only [e, Pi.neg_apply, Pi.single_apply, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> omega

theorem e0_pow (m : ℕ) : ∀ k (hk : k ≤ m), e 0 ᵥ* K m ^ k = e ⟨k, by omega⟩ := by
  intro k
  induction k with
  | zero => intro _; rw [pow_zero, vecMul_one]; rfl
  | succ k ih =>
    intro hk
    rw [pow_succ, ← vecMul_vecMul, ih (by omega), row_K _ (by simp only; omega)]

theorem e0_pow_m1 (m : ℕ) : e 0 ᵥ* K m ^ (m + 1) = -(fun _ => 1) := by
  rw [pow_succ, ← vecMul_vecMul, e0_pow m m le_rfl]
  exact row_last m

theorem e0_pow_m2 (m : ℕ) : e 0 ᵥ* K m ^ (m + 2) = e 0 := by
  rw [pow_succ, ← vecMul_vecMul, e0_pow_m1, neg_vecMul, ones_K, neg_neg]

theorem K_pow (m : ℕ) : K m ^ (m + 2) = 1 := by
  ext j l
  have hj : e j = e 0 ᵥ* K m ^ (j : ℕ) := by
    rw [e0_pow m j (by have := j.isLt; omega)]
  have key : e j ᵥ* K m ^ (m + 2) = e j := by
    rw [hj, vecMul_vecMul, ← pow_add, Nat.add_comm (j : ℕ) (m + 2), pow_add, ← vecMul_vecMul,
      e0_pow_m2]
  have := congrFun key l
  rw [e, single_one_vecMul] at this
  rw [show (K m ^ (m + 2)) j l = (K m ^ (m + 2)).row j l from rfl, this]
  simp [one_apply, Pi.single_apply, eq_comm]

theorem K_pow_ne (m : ℕ) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ m + 1) : K m ^ k ≠ 1 := by
  intro h
  have key : e 0 ᵥ* K m ^ k = e 0 := by rw [h, vecMul_one]
  rcases Nat.lt_or_ge k (m + 1) with hlt | hge
  · rw [e0_pow m k (by omega)] at key
    have := congrFun key 0
    simp only [e, Pi.single_apply, Fin.ext_iff, Fin.val_zero] at this
    split_ifs at this with h1 <;> omega
  · rw [show k = m + 1 by omega, e0_pow_m1] at key
    have := congrFun key 0
    simp [e] at this

end OMA.P369054

open OMA.S_mo_369054 OMA.P369054 in
theorem OMA.solution : type_of% @OMA.S_mo_369054.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [M_eq]
  exact ⟨K_pow m, fun k hk1 hk => K_pow_ne m k hk1 hk⟩
