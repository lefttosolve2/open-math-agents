import OMAStatements.S_mo_406597
import Mathlib

open OMA.S_mo_406597

theorem OMA.solution : type_of% @OMA.S_mo_406597.main := by
  have h : ∀ p ∈ Finset.range 151, p.Prime → 3 ≤ p →
      ((∃ x : ℕ, x < p ∧ chi p (x + p - 1) = chi p x ∧ chi p x = chi p (x + 1)) ↔ 11 ≤ p) := by
    decide +kernel
  intro p hp h3 h150
  exact h p (Finset.mem_range.mpr (by omega)) hp h3
