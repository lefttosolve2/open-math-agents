import OMAStatements.S_mo_320658
import Mathlib

open OMA.S_mo_320658

theorem OMA.one320658 {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ) :
    IsType blk (1 : Matrix (Fin n) (Fin n) K) := by
  refine ⟨fun i j h => ?_, fun i j _ => ?_⟩
  · have hij : i = j := by
      by_contra hne
      exact h (Matrix.one_apply_ne hne)
    subst hij
    exact ⟨rfl, le_rfl⟩
  · rw [Matrix.one_apply_eq, Matrix.one_apply_eq]

theorem OMA.smul320658 {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ) (a : K)
    (M : Matrix (Fin n) (Fin n) K) (hM : IsType blk M) : IsType blk (a • M) := by
  refine ⟨fun i j h => hM.1 i j ?_, fun i j hij => ?_⟩
  · intro h0
    apply h
    rw [Matrix.smul_apply, h0, smul_zero]
  · rw [Matrix.smul_apply, Matrix.smul_apply, hM.2 i j hij]

theorem OMA.add320658 {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ)
    (M N : Matrix (Fin n) (Fin n) K) (hM : IsType blk M) (hN : IsType blk N) :
    IsType blk (M + N) := by
  refine ⟨fun i j h => ?_, fun i j hij => ?_⟩
  · by_cases h0 : M i j = 0
    · refine hN.1 i j ?_
      intro h1
      apply h
      rw [Matrix.add_apply, h0, h1, add_zero]
    · exact hM.1 i j h0
  · rw [Matrix.add_apply, Matrix.add_apply, hM.2 i j hij, hN.2 i j hij]

theorem OMA.mul320658 {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ)
    (M N : Matrix (Fin n) (Fin n) K) (hM : IsType blk M) (hN : IsType blk N) :
    IsType blk (M * N) := by
  have hdiag : ∀ i, (M * N) i i = M i i * N i i := by
    intro i
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single i (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ i) h)
    by_contra hne
    have h1 : M i k ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
    have h2 : N k i ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    exact hk (le_antisymm (hN.1 k i h2).2 (hM.1 i k h1).2)
  refine ⟨fun i j h => ?_, fun i j hij => ?_⟩
  · rw [Matrix.mul_apply] at h
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : M i k ≠ 0 := fun h0 => hk (by rw [h0, zero_mul])
    have h2 : N k j ≠ 0 := fun h0 => hk (by rw [h0, mul_zero])
    exact ⟨(hM.1 i k h1).1.trans (hN.1 k j h2).1, (hM.1 i k h1).2.trans (hN.1 k j h2).2⟩
  · rw [hdiag, hdiag, hM.2 i j hij, hN.2 i j hij]

theorem OMA.solution : type_of% @OMA.S_mo_320658.main := by
  intro K _ n blk _ M hM p
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact OMA.smul320658 blk a 1 (OMA.one320658 blk)
  | add p q hp hq =>
    rw [map_add]
    exact OMA.add320658 blk _ _ hp hq
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    exact OMA.mul320658 blk _ _ ih hM
