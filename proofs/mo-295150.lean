import OMAStatements.S_mo_295150
import Mathlib

open MvPolynomial OMA.S_mo_295150

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_295150.main := by
  intro i j
  have hn (k : Fin 7) : pderiv k (2 : MvPolynomial (Fin 7) ℝ) = 0 :=
    (pderiv k).map_natCast 2
  fin_cases i <;> fin_cases j <;>
    simp [act, fields, invariants, Fin.sum_univ_succ, Derivation.leibniz, Derivation.leibniz_pow,
      pderiv_X, smul_eq_mul, hn] <;> ring
