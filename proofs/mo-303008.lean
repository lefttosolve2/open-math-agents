import OMAStatements.S_mo_303008
import Mathlib

/-!
# Proof of mo-303008

Verifies both symplectic shear identities `(U a b c)ᵀ * J * U a b c = J` and
`U a b c * J * (U a b c)ᵀ = J` directly by `Fin 4` entry expansion and `ring`.
-/

open OMA.S_mo_303008

theorem OMA.solution : type_of% @OMA.S_mo_303008.main := by
  intro a b c
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, J, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
