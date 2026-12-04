import OMAStatements.S_mo_268138
import Mathlib

open MeasureTheory
open scoped commutatorElement Matrix

theorem OMA.solution : type_of% @OMA.S_mo_268138.main := by
  intro a h0 hs
  have key : ∀ n, a n = (Nat.centralBinom n : ℚ) := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [hs, ih]
      have h := Nat.succ_mul_centralBinom_succ n
      have h' : ((n:ℚ)+1) * (Nat.centralBinom (n+1) : ℚ) = 2*(2*(n:ℚ)+1) * Nat.centralBinom n := by
        exact_mod_cast h
      have hn : ((n:ℚ)+1) ≠ 0 := by positivity
      field_simp
      linarith [h']
  exact ⟨key, fun n => ⟨Nat.centralBinom n, by rw [key]; norm_cast⟩⟩
