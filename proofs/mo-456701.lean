-- Adapted from lefttosolve2/open-math-agents#92346 (Apache-2.0); modified.
import OMAStatements.S_mo_456701

open OMA.S_mo_456701

theorem OMA.solution : type_of% @OMA.S_mo_456701.main := by
  have h : ∀ ℓ ∈ Finset.Icc 1 2, ∀ m ∈ Finset.range 13,
      B (ℓ + 2 * m + 2) ℓ = (ℓ + 2 * m) ^ 2 * B (ℓ + 2 * m) ℓ ∧ B (ℓ + 2 * m) ℓ ≠ 0 := by
    decide +kernel
  intro ℓ hℓ m hm
  obtain ⟨h1, h2⟩ := h ℓ hℓ m hm
  have h2' : (B (ℓ + 2 * m) ℓ : ℚ) ≠ 0 := by exact_mod_cast h2
  rw [div_eq_iff h2']
  have := congrArg (fun n : ℕ => (n : ℚ)) h1
  simpa [mul_comm] using this
