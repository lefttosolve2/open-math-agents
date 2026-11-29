import OMAStatements.S_mo_393133

open Set Metric OMA.S_mo_393133
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_393133.main := by
  have h (X : Type) [PseudoEMetricSpace X] (a : ℝ) (ha : 0 < a) (A B : Set X) :
      powered a A B = (hausdorffEDist A B) ^ a := by
    let e := ENNReal.orderIsoRpow a ha
    change _ = e (hausdorffEDist A B)
    simp only [hausdorffEDist_def, infEDist, e.map_sup, e.map_iSup, e.map_iInf]
    rfl
  refine ⟨h, ?_⟩
  rw [h ℝ 2 (by norm_num), h ℝ 2 (by norm_num), h ℝ 2 (by norm_num)]
  simp only [hausdorffEDist_singleton, ENNReal.rpow_ofNat]
  have hd : edist (0 : ℝ) 2 = 2 := by
    rw [edist_dist, Real.dist_eq]
    norm_num
  have he : edist (0 : ℝ) 1 = 1 := by
    rw [edist_dist, Real.dist_eq]
    norm_num
  have hf : edist (1 : ℝ) 2 = 1 := by
    rw [edist_dist, Real.dist_eq]
    norm_num
  rw [hd, he, hf]
  norm_num
