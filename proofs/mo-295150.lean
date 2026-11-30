import OMAStatements.S_mo_295150
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

-- Direct computation of the 24 derivatives, e.g. B_x(r²) = wt · 2x + x(v · 2wu - (2wt + 2vwu)) = 0.

open MvPolynomial OMA.S_mo_295150 in
theorem OMA.solution : type_of% @OMA.S_mo_295150.main := by
  have h2 : ∀ k : Fin 7, pderiv k (2 : MvPolynomial (Fin 7) ℝ) = 0 := fun k => by
    have := Derivation.map_natCast (pderiv (R := ℝ) k) 2
    exact_mod_cast this
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [act, fields, invariants, Fin.sum_univ_succ, pderiv_X, Pi.single_apply,
      Derivation.leibniz, Derivation.leibniz_pow, map_add, h2] <;> ring
