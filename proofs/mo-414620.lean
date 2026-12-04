import OMAStatements.S_mo_414620

open OMA.S_mo_414620 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_414620.main := by
  intro k n μ _ φ hφ U _ _ hU
  have hμ : InFamily μ φ U μ := by
    refine ⟨inferInstance,1,by norm_num,0,hU,?_⟩
    simp [exponentialTilt,withDensity_one]
  have ac (ν : Measure (Fin k → ℝ)) (hν : InFamily μ φ U ν) : μ ≪ ν := by
    obtain ⟨_,C,hC,x,hx,rfl⟩ := hν
    unfold exponentialTilt
    have hm : Measurable (fun ω => ENNReal.ofReal (C * Real.exp (-∑ i, x i * φ i ω))) :=
      (measurable_const.mul (Real.continuous_exp.measurable.comp
        (Finset.measurable_sum _ fun i _ => measurable_const.mul (hφ i)).neg)).ennreal_ofReal
    exact withDensity_absolutelyContinuous' hm.aemeasurable (.of_forall fun ω =>
      (ENNReal.ofReal_pos.mpr (mul_pos hC (Real.exp_pos _))).ne')
  constructor
  · intro h
    by_contra hk
    let b : Fin k → ℝ := fun _ => 1
    have hb : b ≠ 0 := by
      intro e
      exact one_ne_zero (congrFun e ⟨0,by omega⟩)
    have diracF (z : Fin k → ℝ) : InFamily μ φ U (Measure.dirac z) := by
      have hd := h μ hμ (0 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) z
      have e : μ.map (fun x => (0 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) x + z) =
          Measure.dirac z := by
        simp [Measure.map_const]
      exact e ▸ hd
    have hA := ac _ (diracF 0)
    have hB := ac _ (diracF b)
    have h₁ : μ ({0}ᶜ) = 0 := hA (by simp [Measure.dirac_apply' _ (measurableSet_singleton _).compl])
    have h₂ : μ ({0} : Set (Fin k → ℝ)) = 0 :=
      hB (by simp [Measure.dirac_apply' _ (measurableSet_singleton _),hb])
    have he : μ univ = 0 := by
      rw [← union_compl_self ({0} : Set (Fin k → ℝ)),
        measure_union disjoint_compl_right (measurableSet_singleton _).compl,h₂,h₁,zero_add]
    exact (one_ne_zero : (1 : ENNReal) ≠ 0) (by simpa using he)
  · rintro rfl ν hν A b
    have e : (fun x => A x+b) = id := by funext x; exact Subsingleton.elim _ _
    rw [e,Measure.map_id]
    exact hν
