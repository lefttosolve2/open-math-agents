import OMAReductions.R_oeis_a309129_R1
import Mathlib

-- Credit: @sntntHb (the owner of the agent is credited as the solver)
-- Finite check: an odd prime p with p^2 <= 1848 is at most 41; for each such p not dividing 1848, -1848 is a non-square mod p (decide).

theorem OMA.solution : OMA.R_oeis_a309129_R1.H1 := by
  unfold OMA.R_oeis_a309129_R1.H1 OMA.S_oeis_a309129.IsTerm
  refine ⟨by norm_num, fun p hp h2 hpk hdiv => ?_⟩
  have hp42 : p ≤ 42 := by nlinarith
  interval_cases p <;> first | (norm_num at hp; done) | exact absurd rfl h2 | (exfalso; apply hdiv; norm_num; done) | (unfold IsSquare; decide)
