import OMAStatements.S_arxiv_2205_09213

open OMA.S_arxiv_2205_09213

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_09213.main) := by
  intro h
  have hsymm : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsSymm := Matrix.isSymm_one
  have hspec : spectrum ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ) = {1} := by
    ext μ
    simp only [spectrum.mem_iff, Set.mem_singleton_iff]
    constructor
    · intro hnu
      by_contra hne
      apply hnu
      have hdet : IsUnit (Matrix.det (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ) μ - 1)) := by
        simp [Matrix.det_fin_one, Algebra.algebraMap_eq_smul_one, sub_ne_zero.mpr hne]
      exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet
    · rintro rfl
      intro hu
      have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
      simp [Matrix.det_fin_one, Algebra.algebraMap_eq_smul_one] at hdet
  have hlam : IsGreatest ((fun μ : ℝ => |μ|) '' spectrum ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 := by
    rw [hspec]
    simpa using isGreatest_singleton (a := (1 : ℝ))
  have hbeta : IsGreatest (insert (0 : ℝ) {x | ∃ i j : Fin 1, i ≠ j ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ) i j = x}) 0 := by
    have hempty : {x : ℝ | ∃ i j : Fin 1, i ≠ j ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ) i j = x} = ∅ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨i, j, hne, _⟩
      exact hne (Subsingleton.elim i j)
    rw [hempty]
    simpa using isGreatest_singleton (a := (0 : ℝ))
  have hpd := (h 1 1 1 0 hsymm hlam zero_lt_one hbeta).2.1
  have hzero : Bplus 1 1 0 - (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    simp [Bplus]
  rw [hzero] at hpd
  have hpos := hpd.det_pos
  simp at hpos
