import OMAStatements.S_mo_445443

-- Problem: Metric spaces containing a topological disc
-- Upstream: formal-conjectures statements/mo-445443.lean:0 (declaration OMA.S_mo_445443.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_445443.main := by
  intro X Y Z _ _ _ f g h hf hg hh
  have he : Topology.IsEmbedding
      (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => h (f p.1, g p.2)) :=
    hh.comp (hf.prodMap hg)
  refine ⟨he, ?_⟩
  exact isCompact_range he.continuous
