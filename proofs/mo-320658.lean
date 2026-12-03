import OMAStatements.S_mo_320658
import Mathlib

-- Credit: @Oceanswave
/-! Direct proof of `mo-320658`: matrices of block-diagonal upper-triangular type with constant
entries along each diagonal block (`IsType blk`) are closed under scalar matrices, addition, and
matrix multiplication (where upper triangularity forces `(A * B) i i = A i i * B i i`). Induction
on `p : Polynomial K` therefore yields `IsType blk (Polynomial.aeval M p)`. -/

namespace OMA.P_mo_320658

open OMA.S_mo_320658

lemma isType_algebraMap {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ) (a : K) :
    IsType blk (algebraMap K (Matrix (Fin n) (Fin n) K) a) := by
  constructor
  · intro i j hij
    rw [Matrix.algebraMap_matrix_apply] at hij
    by_cases h : i = j
    · subst h
      exact ⟨rfl, le_rfl⟩
    · simp [h] at hij
  · intro _ _ _
    simp [Matrix.algebraMap_matrix_apply]

lemma isType_add {K : Type} [Field K] {n : ℕ} {blk : Fin n → ℕ}
    {A B : Matrix (Fin n) (Fin n) K} (hA : IsType blk A) (hB : IsType blk B) :
    IsType blk (A + B) := by
  constructor
  · intro i j hij
    change A i j + B i j ≠ 0 at hij
    by_cases h0 : A i j = 0
    · rw [h0, zero_add] at hij
      exact hB.1 i j hij
    · exact hA.1 i j h0
  · intro i j hblk
    change A i i + B i i = A j j + B j j
    rw [hA.2 i j hblk, hB.2 i j hblk]

lemma isType_mul {K : Type} [Field K] {n : ℕ} {blk : Fin n → ℕ}
    {A B : Matrix (Fin n) (Fin n) K} (hA : IsType blk A) (hB : IsType blk B) :
    IsType blk (A * B) := by
  constructor
  · intro i j hij
    rw [Matrix.mul_apply] at hij
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    have h1 := hA.1 i k (left_ne_zero_of_mul hk)
    have h2 := hB.1 k j (right_ne_zero_of_mul hk)
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  · have hdiag : ∀ i : Fin n, (A * B) i i = A i i * B i i := by
      intro i
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · intro k _ hki
        by_contra hne
        have hik : i ≤ k := (hA.1 i k (left_ne_zero_of_mul hne)).2
        have hki' : k ≤ i := (hB.1 k i (right_ne_zero_of_mul hne)).2
        exact hki (le_antisymm hki' hik)
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    intro i j hblk
    rw [hdiag i, hdiag j, hA.2 i j hblk, hB.2 i j hblk]

end OMA.P_mo_320658

theorem OMA.solution : type_of% @OMA.S_mo_320658.main := by
  intro K _ n blk _ M hM p
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro a
    rw [Polynomial.aeval_C]
    exact OMA.P_mo_320658.isType_algebraMap blk a
  · intro _ _ hq hr
    rw [map_add]
    exact OMA.P_mo_320658.isType_add hq hr
  · intro _ _ hka
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    exact OMA.P_mo_320658.isType_mul hka hM
