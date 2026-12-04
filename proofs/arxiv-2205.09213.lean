import OMAStatements.S_arxiv_2205_09213

open OMA.S_arxiv_2205_09213

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_09213.main) := by
  intro hmain
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hsymm : B.IsSymm := Matrix.isSymm_one
  have hspec : spectrum ℝ B = {1} := by
    ext r
    simp only [Set.mem_singleton_iff, spectrum.mem_iff, B, Algebra.algebraMap_eq_smul_one]
    constructor
    · intro hnot
      by_contra hr
      apply hnot
      have hsub : r • (1 : Matrix (Fin 1) (Fin 1) ℝ) - 1 = (r - 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rw [sub_smul, one_smul]
      rw [hsub]
      refine isUnit_iff_exists_inv.mpr ⟨(r - 1)⁻¹ • 1, ?_⟩
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hr),
        one_smul, mul_one]
    · rintro rfl
      rw [one_smul, sub_self]
      intro hu
      obtain ⟨M, hM⟩ := isUnit_iff_exists_inv.mp hu
      rw [zero_mul] at hM
      have h01 := congrFun (congrFun hM 0) 0
      simp at h01
  have hlam : IsGreatest ((fun μ => |μ|) '' spectrum ℝ B) 1 := by
    rw [hspec]
    simp
  have hbeta : IsGreatest (insert (0 : ℝ) {x | ∃ i j : Fin 1, i ≠ j ∧ B i j = x}) 0 := by
    have hempty : {x : ℝ | ∃ i j : Fin 1, i ≠ j ∧ B i j = x} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro i j hij
      exact absurd (Subsingleton.elim i j) hij
    rw [hempty]
    simp
  have hres := hmain 1 B 1 0 hsymm hlam (by norm_num) hbeta
  have hposdef : (Bplus 1 1 0 - B).PosDef := hres.2.1
  have hzero : Bplus 1 1 0 - B = 0 := by
    unfold Bplus
    simp [B]
  rw [hzero] at hposdef
  have hlt := hposdef.dotProduct_mulVec_pos (x := fun _ => (1 : ℝ))
    (by intro h; have := congrFun h 0; norm_num at this)
  simp at hlt
