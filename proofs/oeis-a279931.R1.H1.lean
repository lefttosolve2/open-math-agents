import OMAReductions.R_oeis_a279931_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a077766.R1.H1.lean (via LTS Wiki)
-- This step has word for word the same statement as step oeis-a077766.R1.H1,
-- and that step has a shorter proof on main. The proof below is that proof, with only the target name changed.

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a279931_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ c ∈ [1, 4, 6, 7, 8, 22, 25, 28, 37, 58, 60, 85, 91, 92, 211, 232, 253], _).elim fun c h => ⟨n ^ 2 + c, h.2⟩
  interval_cases n <;> norm_num
