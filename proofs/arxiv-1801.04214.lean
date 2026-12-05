import OMAStatements.S_arxiv_1801_04214
import Mathlib

-- The statement is false as formalized: the right-hand side does not constrain Y.
-- Counterexample: p = 2, rho = 2, m = 2, X = 0, Y = 1. The right-hand side holds with
-- a = 0, b = 0, but the element 1 + 4 sqrt 2 has norm 1 - 2 * 16 = -31, so it is not a unit.
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_04214.main) := by
  intro h
  have h1 := (h 2 2 2 0 1 Nat.prime_two (le_refl 2) Int.prime_two.squarefree).mpr
    ⟨0, 0, by simp⟩
  rw [Zsqrtd.isUnit_iff_norm_isUnit, Zsqrtd.norm_def, Int.isUnit_iff] at h1
  norm_num at h1
