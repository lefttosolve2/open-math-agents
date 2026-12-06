import OMAStatements.S_mo_286160
import Mathlib
open OMA.S_mo_286160

-- Problem: Chain rule for Newton-derivative
-- Upstream: formal-conjectures statements/mo-286160.lean:0 (declaration OMA.S_mo_286160.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_286160.main := by
  intro h hh
  rw [abs_lt] at hh
  obtain ⟨h1, h2⟩ := hh
  unfold clip clipSlope
  constructor <;> split_ifs <;> simp only [min_def, max_def] <;> split_ifs <;> linarith

