import OMAStatements.S_mo_268138
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_268138.main := by
  intro a h0 hs
  have key : ∀ n, a n = (Nat.centralBinom n : ℚ) := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ k ih =>
      rw [hs, ih]
      have h := Nat.succ_mul_centralBinom_succ k
      have h2 : ((k + 1 : ℕ) : ℚ) * (Nat.centralBinom (k + 1) : ℚ) = 2 * (2 * k + 1) * Nat.centralBinom k := by
        exact_mod_cast h
      push_cast at h2
      field_simp
      linarith
  exact ⟨key, fun n => ⟨Nat.centralBinom n, by rw [key]; simp⟩⟩
