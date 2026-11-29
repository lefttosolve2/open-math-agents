import OMAStatements.S_mo_372258
import Mathlib

open OMA.S_mo_372258 in
theorem OMA.solution : type_of% @OMA.S_mo_372258.main := by
  refine ⟨?_, by decide +kernel⟩
  intro n h1 h2
  have : ∀ m : Fin 41, 2 ≤ (m : ℕ) → ((m : ℕ) : ℤ) ^ 2 * (((m : ℕ) : ℤ) - 1) * sig m =
        6 * ∑ k ∈ Finset.Ico 1 (m : ℕ), (3 * ((m : ℕ) : ℤ) ^ 2 - 10 * (k : ℤ) ^ 2) * sig k * sig (m - k) := by
    decide +kernel
  exact this ⟨n, by omega⟩ h1
