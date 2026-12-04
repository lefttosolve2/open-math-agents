import OMAStatements.S_mo_352808
open OMA.S_mo_352808
open scoped BigOperators

lemma adr_factor {m : ℕ} (h : ℕ → ℕ) :
    cartan m h =
      (Matrix.of fun k j : Fin m => if j ≤ k then (1 : ℚ) else 0) *
      (Matrix.of fun j t : Fin m => if j ≤ t then (h (t.val - j.val) : ℚ) else 0) := by
  classical
  ext k t
  rw [Matrix.mul_apply]
  unfold cartan
  let S := (Finset.univ : Finset (Fin m)).filter (fun j => j ≤ k ∧ j ≤ t)
  calc
    _ = ∑ j ∈ S, (h (t.val - j.val) : ℚ) := by
      symm
      refine Finset.sum_bij (fun j _ => t.val - j.val) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' : j.val ≤ k.val ∧ j.val ≤ t.val := by simpa [S] using hj
        rw [Finset.mem_Ico]
        omega
      · intro j hj l hl heq
        have hj' : j.val ≤ k.val ∧ j.val ≤ t.val := by simpa [S] using hj
        have hl' : l.val ≤ k.val ∧ l.val ≤ t.val := by simpa [S] using hl
        apply Fin.ext
        omega
      · intro i hi
        rw [Finset.mem_Ico] at hi
        refine ⟨⟨t.val - i, by omega⟩, ?_, ?_⟩
        · apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          change t.val - i ≤ k.val ∧ t.val - i ≤ t.val
          omega
        · change t.val - (t.val - i) = i
          omega
      · intros
        rfl
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hjk : j ≤ k <;> by_cases hjt : j ≤ t <;> simp [hjk, hjt]

lemma adr_det_lower {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ)
    (H : ∀ i j, i < j → M i j = 0) : M.det = ∏ i, M i i := by
  exact Matrix.det_of_isLowerTriangular M H

lemma adr_det_upper {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ)
    (H : ∀ i j, j < i → M i j = 0) : M.det = ∏ i, M i i := by
  exact Matrix.det_of_isUpperTriangular H

theorem OMA.solution : type_of% @OMA.S_mo_352808.main := by
  classical
  intro m hm h h0
  have hd : (cartan m h).det = 1 := by
    rw [adr_factor h, Matrix.det_mul, adr_det_lower, adr_det_upper]
    · simp [h0]
    · intro i j hij
      simp [not_le_of_gt hij]
    · intro i j hij
      simp [not_le_of_gt hij]
  let z : Fin m := ⟨0, by omega⟩
  have hz (i : Fin m) : cartan m h i z = 1 := by
    simp [cartan, z, h0]
  have hi : (cartan m h)⁻¹ * cartan m h = 1 :=
    Matrix.nonsing_inv_mul _ (hd ▸ isUnit_one)
  unfold magnitude
  calc
    _ = ∑ k, ((cartan m h)⁻¹ * cartan m h) k z := by
      simp [Matrix.mul_apply, hz]
    _ = 1 := by
      rw [hi]
      simp [Matrix.one_apply]
