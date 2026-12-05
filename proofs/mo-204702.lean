import OMAStatements.S_mo_204702

-- Problem: How is $ \sum_{x \in X(\mathbb{F}_q)} \dots $ a generalization of cardinality?
-- Upstream: formal-conjectures statements/mo-204702.lean:0 (declaration OMA.S_mo_204702.main)
-- Credit: @peva3 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_204702.main := by
        aesop
