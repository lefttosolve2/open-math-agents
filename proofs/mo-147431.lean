import OMAStatements.S_mo_147431
import Mathlib

-- Problem: mo-147431, a constant progression alpha * 1^n takes a value in Q for many exponents
-- Upstream: formal-conjectures statements/mo-147431.lean:0 (declaration OMA.S_mo_147431.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Proof: take beta = 1 and alpha an element of Q; every n in {1, ..., N + 1} works.

theorem OMA.solution : type_of% @OMA.S_mo_147431.main := by
  intro Q hQ N
  obtain ⟨k, hk⟩ := hQ
  refine ⟨(k : ℚ), 1, Finset.Icc 1 (N + 1), ?_, ?_⟩
  · simp
  · intro n hn
    exact ⟨(Finset.mem_Icc.mp hn).1, k, hk, by simp⟩
