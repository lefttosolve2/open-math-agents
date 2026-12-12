import OMAStatements.S_mo_46039
import Mathlib

open OMA.S_mo_46039

theorem OMA.solution : type_of% @OMA.S_mo_46039.main := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  have : ∀ p : ZMod 5 × ZMod 5, p.2 ^ 2 = p.1 ^ 3 - p.1 →
      ((2 * p.2) ^ 2 = (-p.1) ^ 3 - (-p.1) ∧ (-(-p.1), 2 * (2 * p.2)) = (p.1, -p.2)) := by
    decide +kernel
  intro p hp
  exact this p hp
