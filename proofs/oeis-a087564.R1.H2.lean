import OMAReductions.R_oeis_a087564_R1

-- Step oeis-a087564.R1.H2: hypothesis H2 of reduction oeis-a087564.R1

/-! RESEARCH ATTEMPT (local). Wilson's theorem: (p-1)! = -1 in ZMod p for every prime p, which is ZMod.wilsons_lemma in Mathlib. -/

theorem OMA.solution : OMA.R_oeis_a087564_R1.H2 := by
  intro p hp
  exact @ZMod.wilsons_lemma p ⟨hp⟩
