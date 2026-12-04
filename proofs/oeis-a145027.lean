import OMAStatements.S_oeis_a145027
import Mathlib

open OMA.S_oeis_a145027

theorem OMA.solution : type_of% @OMA.S_oeis_a145027.main := by
  intro h n hn
  have key : ∀ k : ℕ,
      (a (k + 4) : ℤ) = A000382 (k + 6) - A000382 (k + 5) ∧
      (a (k + 5) : ℤ) = A000382 (k + 7) - A000382 (k + 6) ∧
      (a (k + 6) : ℤ) = A000382 (k + 8) - A000382 (k + 7) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩ <;> decide
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨by simpa using h2, by simpa using h3, ?_⟩
      have e8 : A000382 (k + 8) = A000382 (k + 7) + A000382 (k + 6) + A000382 (k + 5) - 2 := by
        have hh := h (k + 8) (by omega)
        rwa [show k + 8 - 1 = k + 7 from by omega, show k + 8 - 2 = k + 6 from by omega,
             show k + 8 - 3 = k + 5 from by omega] at hh
      have e9 : A000382 (k + 9) = A000382 (k + 8) + A000382 (k + 7) + A000382 (k + 6) - 2 := by
        have hh := h (k + 9) (by omega)
        rwa [show k + 9 - 1 = k + 8 from by omega, show k + 9 - 2 = k + 7 from by omega,
             show k + 9 - 3 = k + 6 from by omega] at hh
      have ea : (a (k + 7) : ℤ) = a (k + 6) + a (k + 5) + a (k + 4) := by
        have e : a (k + 7) = a (k + 6) + a (k + 5) + a (k + 4) := by
          have : a (k + 3 + 4) = a (k + 3 + 3) + a (k + 3 + 2) + a (k + 3 + 1) := rfl
          simpa using this
        exact_mod_cast e
      show (a (k + 7) : ℤ) = A000382 (k + 9) - A000382 (k + 8)
      linarith [h1, h2, h3, ea, e8, e9]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  exact (key k).1
