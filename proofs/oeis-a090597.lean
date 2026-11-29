import OMAStatements.S_oeis_a090597
import Mathlib

/-! Proof. For `n ≥ 10` write `n = k + 10`; the claimed recurrence is then the defining equation
of `a (k + 10)`. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a090597.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
  rw [show k + 10 - 1 = k + 9 by omega, show k + 10 - 2 = k + 8 by omega,
    show k + 10 - 3 = k + 7 by omega, show k + 10 - 4 = k + 6 by omega,
    show k + 10 - 5 = k + 5 by omega, show k + 10 - 6 = k + 4 by omega,
    show k + 10 - 7 = k + 3 by omega]
  rfl
