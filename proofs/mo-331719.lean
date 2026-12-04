import OMAStatements.S_mo_331719

theorem OMA.X_mo_331719.hfd (c : ℂ) :
    HasFDerivAt (fun z : ℂ × ℂ => (z.1, z.2 + c * z.1 ^ 2)) (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0 := by
  have h1 : HasFDerivAt (fun z : ℂ × ℂ => z.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) 0 := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : ℂ × ℂ => z.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) 0 := hasFDerivAt_snd
  have h3 := (h1.pow 2).const_mul c
  have h4 := h2.add h3
  have h5 := h1.prodMk h4
  have heq : (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
      (ContinuousLinearMap.snd ℂ ℂ ℂ + c • (2 • (0 : ℂ × ℂ).1 ^ (2 - 1)) • ContinuousLinearMap.fst ℂ ℂ ℂ) =
      ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
    ext p <;> simp
  exact h5.congr_fderiv heq

theorem OMA.solution : type_of% @OMA.S_mo_331719.main := by
  simp only
  have hF := OMA.X_mo_331719.hfd 1
  have hφ := OMA.X_mo_331719.hfd (-1)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hF hφ
  refine ⟨?_, ?_, by simp, by simp, hF.fderiv, hφ.fderiv, fun z => ⟨?_, ?_⟩⟩
  · fun_prop
  · fun_prop
  · ext <;> simp
  · ext <;> simp
