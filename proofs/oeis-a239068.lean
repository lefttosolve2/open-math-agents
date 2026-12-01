import OMAStatements.S_oeis_a239068

-- Problem: A239068: Triangle read by rows: row n lists the smallest positive ideal non-symmetric multigrade of degree n, or 2n+2 zeros if none.
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a239068.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a239068

theorem OMA.solution : type_of% @OMA.S_oeis_a239068.main := by
  refine ⟨?_, by norm_num, ?_, by norm_num, ?_, by norm_num, ?_, by norm_num, ?_, by norm_num,
    ?_, by norm_num⟩ <;>
  · intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨h1, h2⟩ := hk
    interval_cases k <;> decide
