import OMAStatements.S_arxiv_2205_09213

namespace OMA.P_arxiv_2205_09213

open OMA.S_arxiv_2205_09213

theorem disproof : ¬ (∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) (lam beta : ℝ), B.IsSymm →
    IsGreatest ((fun μ => |μ|) '' spectrum ℝ B) lam → 0 < lam →
    IsGreatest (insert 0 {x | ∃ i j, i ≠ j ∧ B i j = x}) beta →
    (Bplus N lam beta).PosDef ∧ (Bplus N lam beta - B).PosDef ∧
    (∀ i j, 0 ≤ Bplus N lam beta i j) ∧ (∀ i j, 0 ≤ (Bplus N lam beta - B) i j)) := by
  intro h
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hsymm : B.IsSymm := Matrix.isSymm_one
  have hspec : (fun μ => |μ|) '' spectrum ℝ B = {1} := by
    ext x
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
      have hsub : μ • (1 : Matrix (Fin 1) (Fin 1) ℝ) - B = (μ - 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        simp [B, sub_smul]
      rw [hsub] at hμ
      have hμ1 : μ = 1 := by
        by_contra hne
        apply hμ
        rw [Matrix.isUnit_iff_isUnit_det]
        simp [sub_ne_zero.mpr hne]
      subst hμ1
      norm_num
    · rintro rfl
      refine ⟨1, ?_, by norm_num⟩
      rw [spectrum.mem_iff]
      simp [B]
  have hlam : IsGreatest ((fun μ => |μ|) '' spectrum ℝ B) 1 := by
    rw [hspec]
    exact isGreatest_singleton
  have hbeta : IsGreatest (insert (0 : ℝ) {x | ∃ i j : Fin 1, i ≠ j ∧ B i j = x}) 0 := by
    have hempty : {x : ℝ | ∃ i j : Fin 1, i ≠ j ∧ B i j = x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro i j hij
      exact absurd (Subsingleton.elim i j) hij
    rw [hempty]
    exact ⟨Set.mem_insert 0 ∅, fun x hx => by
      rcases Set.mem_insert_iff.mp hx with rfl | h'
      · exact le_rfl
      · exact False.elim h'⟩
  have hpd := (h 1 B 1 0 hsymm hlam zero_lt_one hbeta).2.1
  have hzero : Bplus 1 1 0 - B = 0 := by
    simp [Bplus, B]
  rw [hzero] at hpd
  have hpos := hpd.2 (x := Finsupp.single (0 : Fin 1) (1 : ℝ)) (by simp)
  simp at hpos

end OMA.P_arxiv_2205_09213

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_09213.main) := OMA.P_arxiv_2205_09213.disproof
