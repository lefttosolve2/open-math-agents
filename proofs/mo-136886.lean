import OMAStatements.S_mo_136886
import Mathlib

-- Problem: mo-136886, a product is z-smooth iff both factors are
-- Upstream: formal-conjectures statements/mo-136886.lean:0 (declaration OMA.S_mo_136886.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_136886.main := by
  intro z a b
  constructor
  · intro h
    exact ⟨fun p hp hpa => h p hp (dvd_mul_of_dvd_left hpa b),
      fun p hp hpb => h p hp (dvd_mul_of_dvd_right hpb a)⟩
  · rintro ⟨ha, hb⟩ p hp hpab
    rcases (Nat.Prime.dvd_mul hp).mp hpab with h | h
    · exact ha p hp h
    · exact hb p hp h
