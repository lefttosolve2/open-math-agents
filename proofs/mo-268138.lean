import OMAStatements.S_mo_268138
import Mathlib

/-!
Induction on n: the recurrence matches Nat.succ_mul_centralBinom_succ,
(n+1) * C(n+1) = 2(2n+1) * C(n), cast to the rationals.
Integrality follows since every term is a natural number.
-/

theorem OMA.solution : type_of% @OMA.S_mo_268138.main := by
  intro a h0 hs
  have key : ∀ n, a n = (Nat.centralBinom n : ℚ) := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [hs, ih]
      have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
      have h' : ((n : ℚ) + 1) * (Nat.centralBinom (n + 1) : ℚ) =
          2 * (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ n
      rw [div_mul_eq_mul_div, div_eq_iff hn]
      linear_combination -h'
  exact ⟨key, fun n => ⟨Nat.centralBinom n, by rw [key, Int.cast_natCast]⟩⟩
