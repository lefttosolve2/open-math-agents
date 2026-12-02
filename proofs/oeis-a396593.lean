import OMAStatements.S_oeis_a396593
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a396593.main := by
  intro h
  have step : ∀ k n, OMA.S_oeis_a396593.diff (k+1) n =
      (OMA.S_oeis_a396593.diff k n - OMA.S_oeis_a396593.diff k (n + 1)) +
      (OMA.S_oeis_a396593.diff k (n + 1) - OMA.S_oeis_a396593.diff k n) := fun k n => rfl
  refine ⟨?_, ?_⟩
  · intro k hk
    have h1 := h (k+1) (by omega)
    have h0 := h k hk
    rw [step, h0, zero_add] at h1
    omega
  · intro k n ha hb
    rw [step]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]

