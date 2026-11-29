import OMAStatements.S_mo_130195
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.NormNum

/-!
# Disproof of MathOverflow 130195

We refute the conjectured evaluation of the alternating sum with Barnes G functions
by specializing to `k = 1` and `n = 0`. Since `1 ≤ 1` and `1 ^ 2 - 1 = 0 ≤ 0`, the
hypotheses hold, the left-hand side reduces to `1`, and because `1` is odd the
right-hand side evaluates to `0 - 2 * 1 ^ 2 - 2 * 1 = -4`, yielding a contradiction.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130195.main) := by
  intro h
  have h10 := h 1 0 le_rfl (by norm_num)
  have hodd : Odd (1 : ℕ) := ⟨0, rfl⟩
  simp [OMA.S_mo_130195.barnesG, hodd] at h10
  norm_num at h10
