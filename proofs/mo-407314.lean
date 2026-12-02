import OMAStatements.S_mo_407314

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407314.main) := by
  rintro ⟨N, hdef, C, hC, hbound⟩
  let e : Fin 2 → ℝ := ![1,0]
  let v : Fin 2 → ℝ := ![0,1]
  have he : e ≠ 0 := by
    intro hz
    have := congrFun hz 0
    norm_num [e] at this
  have hv : v ≠ 0 := by
    intro hz
    have := congrFun hz 1
    norm_num [v] at this
  let x : {x : Fin 2 → ℝ // x ≠ 0} := ⟨e, he⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, C+1]
  have hdet : A.det ≠ 0 := by
    rw [det_fin_two]
    simp [A]
    linarith
  let g := GeneralLinearGroup.mkOfDetNeZero A hdet
  have hfix : x.val = g.val.mulVec x.val := by
    ext j
    fin_cases j <;> simp [g, A, x, e, Matrix.mulVec_eq_sum, Fin.sum_univ_two]
  have hscale : g.val.mulVec v = (C+1) • v := by
    ext j
    fin_cases j <;> simp [g, A, v, Matrix.mulVec_eq_sum, Fin.sum_univ_two]
  let L := LinearMap.toContinuousLinearMap g.val.mulVecLin
  have hder : fderiv ℝ (fun z : Fin 2 → ℝ => g.val.mulVec z) x.val = L := L.fderiv
  have hh := hbound g x x hfix v
  rw [hder] at hh
  change N x (g.val.mulVec v) ≤ C * N x v at hh
  rw [hscale, map_smul_eq_mul, Real.norm_of_nonneg (by linarith : 0 ≤ C+1)] at hh
  have hpos : 0 < N x v := lt_of_le_of_ne (apply_nonneg _ _) (fun hz => hv (hdef x v hz.symm))
  nlinarith
