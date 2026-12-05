import OMAStatements.S_mo_320658
import Mathlib
open OMA.S_mo_320658
namespace OMAAux_S_mo_320658

theorem main_aux :
    ∀ (K : Type) [Field K] (n : ℕ) (blk : Fin n → ℕ), Monotone blk →
      ∀ M : Matrix (Fin n) (Fin n) K, IsType blk M →
        ∀ p : Polynomial K, IsType blk (Polynomial.aeval M p)  := by
  intro K _ n blk hblk M hM p
  have key : ∀ A B : Matrix (Fin n) (Fin n) K,
      (∀ i j, A i j ≠ 0 → blk i = blk j ∧ i ≤ j) → (∀ i j, B i j ≠ 0 → blk i = blk j ∧ i ≤ j) →
      (∀ i j, (A * B) i j ≠ 0 → blk i = blk j ∧ i ≤ j) ∧ (∀ i, (A * B) i i = A i i * B i i) := by
    intro A B hA hB
    constructor
    · intro i j h
      rw [Matrix.mul_apply] at h
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have h1 := hA i k (left_ne_zero_of_mul hk)
      have h2 := hB k j (right_ne_zero_of_mul hk)
      exact ⟨h1.1.trans h2.1, le_trans h1.2 h2.2⟩
    · intro i
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_single
      · intro k _ hki
        by_contra h
        have h1 := hA i k (left_ne_zero_of_mul h)
        have h2 := hB k i (right_ne_zero_of_mul h)
        exact hki (le_antisymm h2.2 h1.2)
      · simp
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Matrix.algebraMap_eq_diagonal]
    constructor
    · intro i j h
      by_cases hij : i = j
      · subst hij; exact ⟨rfl, le_refl _⟩
      · rw [Matrix.diagonal_apply_ne _ hij] at h
        exact absurd rfl h
    · intro i j _
      simp
  | add p q hp hq =>
    rw [map_add]
    constructor
    · intro i j h
      rw [Matrix.add_apply] at h
      by_cases h1 : Polynomial.aeval M p i j = 0
      · rw [h1, zero_add] at h
        exact hq.1 i j h
      · exact hp.1 i j h1
    · intro i j hij
      rw [Matrix.add_apply, Matrix.add_apply, hp.2 i j hij, hq.2 i j hij]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    have h := key _ M ih.1 hM.1
    refine ⟨h.1, ?_⟩
    intro i j hij
    rw [h.2 i, h.2 j, ih.2 i j hij, hM.2 i j hij]
end OMAAux_S_mo_320658

theorem OMA.solution : type_of% @OMA.S_mo_320658.main := by exact @OMAAux_S_mo_320658.main_aux
