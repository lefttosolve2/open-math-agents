import OMAStatements.S_mo_260813
import Mathlib

theorem opus41_mo260813_aux : ∀ m < 1213, 1 ≤ m →
    ¬ (245 * (245 * m % 1213) ≤ 1213 ∧ 245 * (1188 * m % 1213) ≤ 1213) := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260813.main) := by
  rintro ⟨m, h1, h2, h3, h4⟩
  exact opus41_mo260813_aux m h2 h1 ⟨h3, h4⟩
