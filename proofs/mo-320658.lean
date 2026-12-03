import OMAStatements.S_mo_320658
import Mathlib

namespace OMA.Aux320658

open OMA.S_mo_320658

variable {K : Type} [Field K] {n : ℕ} {blk : Fin n → ℕ}

lemma isType_one : IsType blk (1 : Matrix (Fin n) (Fin n) K) := by
  constructor
  · intro i j h
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, le_rfl⟩
    · exact absurd (Matrix.one_apply_ne hij) h
  · intro i j _
    rw [Matrix.one_apply_eq, Matrix.one_apply_eq]

lemma isType_smul (c : K) {A : Matrix (Fin n) (Fin n) K} (hA : IsType blk A) :
    IsType blk (c • A) := by
  constructor
  · intro i j h
    apply hA.1
    intro h0
    apply h
    rw [Matrix.smul_apply, h0, smul_zero]
  · intro i j hij
    rw [Matrix.smul_apply, Matrix.smul_apply, hA.2 i j hij]

lemma isType_add {A B : Matrix (Fin n) (Fin n) K} (hA : IsType blk A) (hB : IsType blk B) :
    IsType blk (A + B) := by
  constructor
  · intro i j h
    by_cases hA0 : A i j = 0
    · apply hB.1
      intro hB0
      apply h
      rw [Matrix.add_apply, hA0, hB0, add_zero]
    · exact hA.1 i j hA0
  · intro i j hij
    rw [Matrix.add_apply, Matrix.add_apply, hA.2 i j hij, hB.2 i j hij]

lemma isType_mul {A B : Matrix (Fin n) (Fin n) K} (hA : IsType blk A) (hB : IsType blk B) :
    IsType blk (A * B) := by
  have hdiag : ∀ i, (A * B) i i = A i i * B i i := by
    intro i
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_single i
    · intro k _ hki
      by_contra hne
      have hA' : A i k ≠ 0 := left_ne_zero_of_mul hne
      have hB' : B k i ≠ 0 := right_ne_zero_of_mul hne
      exact hki (le_antisymm (hB.1 k i hB').2 (hA.1 i k hA').2)
    · intro h
      exact absurd (Finset.mem_univ i) h
  constructor
  · intro i j h
    rw [Matrix.mul_apply] at h
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hA' := hA.1 i k (left_ne_zero_of_mul hk)
    have hB' := hB.1 k j (right_ne_zero_of_mul hk)
    exact ⟨hA'.1.trans hB'.1, hA'.2.trans hB'.2⟩
  · intro i j hij
    rw [hdiag, hdiag, hA.2 i j hij, hB.2 i j hij]

end OMA.Aux320658

open OMA.Aux320658 in
theorem OMA.solution : type_of% @OMA.S_mo_320658.main := by
  intro K _ n blk _ M hM p
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro a
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact isType_smul a isType_one
  · intro p q hp hq
    rw [map_add]
    exact isType_add hp hq
  · intro k a ih
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    exact isType_mul ih hM
