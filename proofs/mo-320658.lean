import OMAStatements.S_mo_320658
import Mathlib

lemma mo320658_isType_algebraMap {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ) (a : K) :
    OMA.S_mo_320658.IsType blk (algebraMap K (Matrix (Fin n) (Fin n) K) a) := by
  refine ⟨fun i j h => ?_, fun i j _ => ?_⟩
  · rw [Matrix.algebraMap_matrix_apply] at h
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, le_refl _⟩
    · simp [hij] at h
  · simp [Matrix.algebraMap_matrix_apply]

lemma mo320658_isType_add {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ)
    (A B : Matrix (Fin n) (Fin n) K)
    (hA : OMA.S_mo_320658.IsType blk A) (hB : OMA.S_mo_320658.IsType blk B) :
    OMA.S_mo_320658.IsType blk (A + B) := by
  refine ⟨fun i j h => ?_, fun i j hij => ?_⟩
  · by_cases hA0 : A i j = 0
    · by_cases hB0 : B i j = 0
      · exact absurd (by simp [Matrix.add_apply, hA0, hB0]) h
      · exact hB.1 i j hB0
    · exact hA.1 i j hA0
  · simp only [Matrix.add_apply]
    rw [hA.2 i j hij, hB.2 i j hij]

lemma mo320658_isType_mul {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ)
    (A B : Matrix (Fin n) (Fin n) K)
    (hA : OMA.S_mo_320658.IsType blk A) (hB : OMA.S_mo_320658.IsType blk B) :
    OMA.S_mo_320658.IsType blk (A * B) := by
  have hdiag : ∀ i, (A * B) i i = A i i * B i i := by
    intro i
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single i (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ i) h)
    by_contra hne
    have h1 := hA.1 i k (left_ne_zero_of_mul hne)
    have h2 := hB.1 k i (right_ne_zero_of_mul hne)
    exact hk (le_antisymm h2.2 h1.2)
  refine ⟨fun i j h => ?_, fun i j hij => ?_⟩
  · rw [Matrix.mul_apply] at h
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := hA.1 i k (left_ne_zero_of_mul hk)
    have h2 := hB.1 k j (right_ne_zero_of_mul hk)
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  · rw [hdiag i, hdiag j, hA.2 i j hij, hB.2 i j hij]

theorem OMA.solution : type_of% @OMA.S_mo_320658.main := by
  intro K _ n blk _ M hM p
  have hpow : ∀ k : ℕ, OMA.S_mo_320658.IsType blk (M ^ k) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero]
      have h1 := mo320658_isType_algebraMap (n := n) blk (1 : K)
      rwa [map_one] at h1
    | succ k ih =>
      rw [pow_succ]
      exact mo320658_isType_mul blk _ _ ih hM
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact mo320658_isType_add blk _ _ hp hq
  | monomial k a =>
    rw [Polynomial.aeval_monomial]
    exact mo320658_isType_mul blk _ _ (mo320658_isType_algebraMap blk a) (hpow k)
