import OMAStatements.S_mo_235812

/-!
# Counterexample to bounding singular values from positive off-diagonal entries

For `n = 2`, `k = 1`, and off-diagonal entries equal to `1`, the rank-1 symmetric matrices
`![![t, 1], ![1, t⁻¹]]` with `t > 0` have positive diagonal entries and nonzero singular value
`t + t⁻¹`, which is unbounded as `t → ∞`.
-/

namespace OMA.P235812

lemma rank_counterexample {t : ℝ} (ht : t ≠ 0) :
    (Matrix.of ![![t, 1], ![1, t⁻¹]] : Matrix (Fin 2) (Fin 2) ℝ).rank = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![t, 1], ![1, t⁻¹]]
  let u : Fin 2 → ℝ := ![t, 1]
  have hrange : LinearMap.range A.mulVecLin = Submodule.span ℝ {u} := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hmul : A.mulVecLin x = (x 0 + t⁻¹ * x 1) • u := by
        ext i
        fin_cases i
        · simp [A, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          field_simp [ht]
        · simp [A, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨![1, 0], ?_⟩
      ext i
      fin_cases i <;> simp [A, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hu : u ≠ 0 := by
    intro h
    have h1 := congr_fun h 1
    simp [u] at h1
  change Module.finrank ℝ (LinearMap.range A.mulVecLin) = 1
  rw [hrange, finrank_span_singleton hu]

end OMA.P235812

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235812.main) := by
  intro hmain
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hD : ∀ i j : Fin 2, i ≠ j → 0 < D i j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [D] at hij ⊢
  obtain ⟨K, hK⟩ := hmain 2 1 (by decide) D hD
  let t : ℝ := max 1 (K + 1)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left 1 (K + 1))
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have ht_gt : K < t := lt_of_lt_of_le (lt_add_one K) (le_max_right 1 (K + 1))
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![t, 1], ![1, t⁻¹]]
  have hsymm : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hrank : A.rank = 1 := OMA.P235812.rank_counterexample ht_ne
  have hdiag : ∀ i : Fin 2, 0 < A i i := by
    intro i
    fin_cases i
    · simpa [A] using ht_pos
    · simpa [A] using inv_pos.mpr ht_pos
  have hoff : ∀ i j : Fin 2, i ≠ j → A i j = D i j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [A, D] at hij ⊢
  let s : ℝ := t + t⁻¹
  have hs_nonneg : 0 ≤ s := by positivity
  let v : Fin 2 → ℝ := ![t, 1]
  have hv_ne : v ≠ 0 := by
    intro h
    have h1 := congr_fun h 1
    simp [v] at h1
  have hAv : A.mulVec v = s • v := by
    ext i
    fin_cases i
    · simp [A, v, s, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [ht_ne]
    · simp [A, v, s, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hgram : (A.transpose * A).mulVec v = s ^ 2 • v := by
    rw [hsymm.eq, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, hAv, smul_smul, sq]
  have hbound : s ≤ K := hK A hsymm hrank hdiag hoff s hs_nonneg ⟨v, hv_ne, hgram⟩
  have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
  linarith
