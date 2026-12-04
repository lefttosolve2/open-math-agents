import OMAStatements.S_mo_506822

theorem OMA.solution : type_of% @OMA.S_mo_506822.main := by
  classical
  intro Ψ hΨ
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ ⋃ x : Set.Icc (0 : ℝ) 1, Metric.ball (x : ℝ) (Ψ x) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hΨ x hx)⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) hcover
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  · intro x hx
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hs hx)
    obtain ⟨hys, hxy⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨y, hys, rfl⟩, hxy⟩⟩
