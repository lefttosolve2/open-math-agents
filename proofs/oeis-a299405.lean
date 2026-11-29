import OMAStatements.S_oeis_a299405
import Mathlib

-- Problem: A299405: Solution (a(n)) of the system of 5 complementary equations in Comments.
-- Upstream: formal-conjectures statements/oeis-a299405.lean:0 (declaration OMA.S_oeis_a299405.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The first inequality fails at n = 0: a(0) = 1, so 17*0 - 11 - 4*a(0) = -15 < 0. -/

open OMA.S_oeis_a299405 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a299405.main) := by
  intro h
  have h0 := (h 0).1.1
  have ha : a 0 = 1 := rfl
  rw [ha] at h0
  norm_num at h0
