import OMAStatements.S_mo_503425

open Set OMA.S_mo_503425

private theorem smallUnique (U : SmallCover) : (U : Set ℝ) = centers := by
  obtain ⟨x, hx, hU⟩ := U.property
  rw [hU]
  ext y
  refine ⟨fun hy => hy.1, fun hy => ⟨hy, ?_⟩⟩
  simp only [centers, mem_insert_iff, mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    norm_num [Metric.mem_ball, Real.dist_eq]

private theorem existsAsymmetry (U : LargeCover) :
    ∃ x : ℝ, x ∈ (U : Set ℝ) ∧ -x ∉ (U : Set ℝ) := by
  obtain ⟨x, hx, hU⟩ := U.property
  rw [hU]
  simp only [centers, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · refine ⟨-1, ⟨?_, ?_⟩, ?_⟩
    · simp [augmented]
    · norm_num [Metric.mem_ball, Real.dist_eq]
    · norm_num [Metric.mem_ball, Real.dist_eq]
  · refine ⟨1, ⟨?_, ?_⟩, ?_⟩
    · simp [augmented]
    · norm_num [Metric.mem_ball, Real.dist_eq]
    · norm_num [Metric.mem_ball, Real.dist_eq]

theorem OMA.solution : type_of% @OMA.S_mo_503425.main := by
  rintro ⟨inc, reflectSmall, reflectLarge, _, _, hr, hc⟩
  let U : SmallCover := ⟨_, -(1 / 4), by simp [centers], rfl⟩
  have eqU : reflectSmall U = U :=
    Subtype.ext ((smallUnique (reflectSmall U)).trans (smallUnique U).symm)
  have hfixed : inc U = reflectLarge (inc U) := by simpa only [eqU] using hc U
  obtain ⟨x, hx, hneg⟩ := existsAsymmetry (inc U)
  apply hneg
  rw [hfixed]
  exact hr (inc U) ⟨x, hx, rfl⟩
