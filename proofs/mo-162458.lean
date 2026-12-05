import OMAStatements.S_mo_162458

-- Problem: mo-162458
-- Upstream: formal-conjectures statements/mo-162458.lean (declaration OMA.S_mo_162458.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. A = B and disjoint forces A = empty, so [0, 1] lies in a null set C.
-/

theorem OMA.solution : type_of% @OMA.S_mo_162458.main := by
  rintro ⟨A, B, C, hd, hAB, hs, hC⟩
  subst hAB
  rw [disjoint_self, Set.bot_eq_empty] at hd
  subst hd
  simp only [Set.union_empty, Set.empty_union] at hs
  have h := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hs
  rw [hC, Real.volume_Icc] at h
  norm_num at h
