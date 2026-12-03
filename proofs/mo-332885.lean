import OMAStatements.S_mo_332885

theorem OMA.solution : type_of% @OMA.S_mo_332885.main := by
  refine ⟨⟨⟨1, 1⟩, rfl, by decide⟩, ?_⟩
  intro z h
  rw [Zsqrtd.norm_def] at h
  have h3 := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at h3
  generalize (z.re : ZMod 3) = a at h3
  generalize (z.im : ZMod 3) = b at h3
  revert a b
  decide
