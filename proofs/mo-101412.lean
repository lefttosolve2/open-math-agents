import OMAStatements.S_mo_101412

-- A uniform equivalence carries completeness. A closed subset of `ℝⁿ` is complete, so
-- `(0,1)` would be complete, hence closed in `ℝ`; but `0` lies in its closure.

theorem OMA.solution : type_of% @OMA.S_mo_101412.main := by
  refine ⟨isOpen_Ioo.locallyCompactSpace, inferInstance, ?_⟩
  rintro ⟨n, Y, hY, ⟨e⟩⟩
  have hYc : CompleteSpace Y := by
    haveI : IsClosed Y := hY
    infer_instance
  have hX : CompleteSpace (Set.Ioo (0 : ℝ) 1) := e.completeSpace_iff.2 hYc
  have hcl : IsClosed (Set.Ioo (0 : ℝ) 1) :=
    (completeSpace_coe_iff_isComplete.1 hX).isClosed
  have h0 : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]
    simp
  rw [hcl.closure_eq] at h0
  simp at h0
