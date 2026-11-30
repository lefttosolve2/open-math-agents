import OMAStatements.S_oeis_a294643
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a294643.main) := by
  intro h
  obtain ⟨k, hk⟩ := h 0 le_rfl
  have hz : ∀ j : ℕ, OMA.S_oeis_a294643.f^[j] 0 = 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih]; rfl
  rw [hz k] at hk
  exact absurd hk (by decide)
