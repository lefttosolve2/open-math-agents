import OMAStatements.S_mo_320658

namespace OMA.X_mo_320658

open OMA.S_mo_320658

theorem add_ {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ) (M N : Matrix (Fin n) (Fin n) K)
    (hM : IsType blk M) (hN : IsType blk N) : IsType blk (M + N) := by
  refine ⟨fun i j h => ?_, fun i j h => ?_⟩
  · simp only [Matrix.add_apply] at h
    by_cases hm : M i j = 0
    · rw [hm, zero_add] at h
      exact hN.1 i j h
    · exact hM.1 i j hm
  · simp only [Matrix.add_apply]
    rw [hM.2 i j h, hN.2 i j h]

theorem smul_ {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ) (c : K) (M : Matrix (Fin n) (Fin n) K)
    (hM : IsType blk M) : IsType blk (c • M) := by
  refine ⟨fun i j h => hM.1 i j (fun h' => h (by simp [h'])), fun i j h => ?_⟩
  simp only [Matrix.smul_apply]
  rw [hM.2 i j h]

theorem one_ {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ) :
    IsType blk (1 : Matrix (Fin n) (Fin n) K) := by
  refine ⟨fun i j h => ?_, fun i j _ => by simp⟩
  by_cases hij : i = j
  · subst hij
    exact ⟨rfl, le_rfl⟩
  · exact absurd (Matrix.one_apply_ne hij) h

theorem mul_ {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ) (M N : Matrix (Fin n) (Fin n) K)
    (hM : IsType blk M) (hN : IsType blk N) : IsType blk (M * N) := by
  have diag : ∀ i, (M * N) i i = M i i * N i i := by
    intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hki
      by_contra hne
      have l1 := (hM.1 i k (left_ne_zero_of_mul hne)).2
      have l2 := (hN.1 k i (right_ne_zero_of_mul hne)).2
      exact hki (le_antisymm l2 l1)
    · intro h
      exact absurd (Finset.mem_univ i) h
  refine ⟨fun i j h => ?_, fun i j h => ?_⟩
  · rw [Matrix.mul_apply] at h
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨b1, l1⟩ := hM.1 i k (left_ne_zero_of_mul hk)
    obtain ⟨b2, l2⟩ := hN.1 k j (right_ne_zero_of_mul hk)
    exact ⟨b1.trans b2, l1.trans l2⟩
  · rw [diag i, diag j, hM.2 i j h, hN.2 i j h]

end OMA.X_mo_320658

open OMA.X_mo_320658 in
theorem OMA.solution : type_of% @OMA.S_mo_320658.main := by
  intro K _ n blk _ M hM p
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a h => ?_)
  · rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact smul_ blk a 1 (one_ blk)
  · rw [map_add]
    exact add_ blk _ _ hp hq
  · rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    exact mul_ blk _ _ h hM
