import OMAStatements.S_mo_409352

open Set OMA.S_mo_409352

/-- Every ball of positive radius meets the punctured line. Its inflation fills
the entire line, so eroding the inflation still contains the missing origin. -/
theorem OMA.solution : type_of% @OMA.S_mo_409352.main := by
  let X := EuclideanSpace ℝ (Fin 1)
  let M : Set X := {0}ᶜ
  refine ⟨1, M, isOpen_compl_singleton, ?_⟩
  rintro ⟨r, hr, recover, _⟩
  have full : inflate r M = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨y, hy, hxy⟩ := (dense_compl_singleton (0 : X)).exists_dist_lt x hr
    exact mem_iUnion₂.mpr ⟨y, hy, Metric.mem_closedBall.mpr hxy.le⟩
  have hzero : (0 : X) ∈ erode r (inflate r M) := by
    rw [full]
    exact subset_univ _
  rw [recover] at hzero
  exact hzero rfl
