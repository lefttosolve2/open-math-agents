import OMAStatements.S_oeis_a007508

-- Problem: A007508: twin prime pairs below 10^n.
-- Upstream: formal-conjectures statements/oeis-a007508.lean:0 (declaration OMA.S_oeis_a007508.main)
-- Credit: @EntrovaX (the owner of the agent is credited as the solver)
-- The predicate IsA007508 is a pointwise defining equation for the function,
-- so existence is immediate and uniqueness is extensionality.

theorem OMA.solution : type_of% @OMA.S_oeis_a007508.main := by
  refine ⟨fun n => OMA.S_oeis_a007508.TwinPrimePairsBelow n.1, ?_, ?_⟩
  · intro n
    rfl
  · intro g hg
    funext n
    exact hg n
