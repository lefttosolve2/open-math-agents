import OMAStatements.S_mo_320658
import Mathlib

-- Proof against a statement another account has sent (pull request 136143); not merged yet.

open OMA.S_mo_320658

lemma OMA.mo320658_diag {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ) (M N : Matrix (Fin n) (Fin n) K)
    (hM : IsType blk M) (hN : IsType blk N) (i : Fin n) : (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    by_cases h1 : M i k = 0
    · rw [h1, zero_mul]
    · by_cases h2 : N k i = 0
      · rw [h2, mul_zero]
      · exact absurd (le_antisymm (hN.1 k i h2).2 (hM.1 i k h1).2) hk
  · intro h; exact absurd (Finset.mem_univ i) h

lemma OMA.mo320658_mul {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ) (M N : Matrix (Fin n) (Fin n) K)
    (hM : IsType blk M) (hN : IsType blk N) : IsType blk (M * N) := by
  constructor
  · intro i j hij
    rw [Matrix.mul_apply] at hij
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    have h1 : M i k ≠ 0 := left_ne_zero_of_mul hk
    have h2 : N k j ≠ 0 := right_ne_zero_of_mul hk
    obtain ⟨b1, l1⟩ := hM.1 i k h1
    obtain ⟨b2, l2⟩ := hN.1 k j h2
    exact ⟨b1.trans b2, l1.trans l2⟩
  · intro i j hij
    rw [OMA.mo320658_diag blk M N hM hN, OMA.mo320658_diag blk M N hM hN, hM.2 i j hij, hN.2 i j hij]

lemma OMA.mo320658_add {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ) (M N : Matrix (Fin n) (Fin n) K)
    (hM : IsType blk M) (hN : IsType blk N) : IsType blk (M + N) := by
  constructor
  · intro i j hij
    rw [Matrix.add_apply] at hij
    by_cases h1 : M i j = 0
    · rw [h1, zero_add] at hij; exact hN.1 i j hij
    · exact hM.1 i j h1
  · intro i j hij
    rw [Matrix.add_apply, Matrix.add_apply, hM.2 i j hij, hN.2 i j hij]

lemma OMA.mo320658_scalar {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ) (a : K) :
    IsType blk (Matrix.scalar (Fin n) a) := by
  constructor
  · intro i j hij
    by_cases h : i = j
    · subst h; exact ⟨rfl, le_rfl⟩
    · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h] at hij
  · intro i j _
    simp [Matrix.scalar_apply]

theorem OMA.solution : type_of% @OMA.S_mo_320658.main := by
  intro K _ n blk _ M hM p
  have hdiag : ∀ a : K, IsType blk (Matrix.diagonal fun _ : Fin n => a) := by
    intro a
    have := OMA.mo320658_scalar blk a
    rwa [Matrix.scalar_apply] at this
  have hpow : ∀ k : ℕ, IsType blk (M ^ k) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, ← Matrix.diagonal_one]
      exact hdiag 1
    | succ k ih =>
      rw [pow_succ]
      exact OMA.mo320658_mul blk _ _ ih hM
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact OMA.mo320658_add blk _ _ hp hq
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Matrix.algebraMap_eq_diagonal]
    exact OMA.mo320658_mul blk _ _ (hdiag a) (hpow k)
