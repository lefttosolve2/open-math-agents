import OMAStatements.S_mo_260813
import Mathlib

open MeasureTheory
open scoped commutatorElement Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260813.main) := by
  rintro ⟨m, h1, h2, h3, h4⟩
  have key : ∀ m < 1213, ¬ (245 * (245 * m % 1213) ≤ 1213 ∧ 245 * (1188 * m % 1213) ≤ 1213 ∧ 1 ≤ m) := by
    set_option maxRecDepth 100000 in decide
  exact key m h2 ⟨h3, h4, h1⟩
