import OMAStatements.S_mo_184928
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample to Anti-Invariant Polynomials of the Dihedral Group (mo-184928)

We disprove the universal claim by exhibiting the counterexample `n = 4` and
`p(x, y) = x^3 y - x y^3`.
This polynomial is nonzero (since `p(2, 1) = 6`), invariant under rotation by `π/2`,
and odd in `y`, yet `4` is not odd.
-/

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_184928.main := by
  intro h
  let p : MvPolynomial (Fin 2) ℝ := X 0 ^ 3 * X 1 - X 0 * X 1 ^ 3
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hval : eval ![2, 1] p = 0 := by simp [hp0]
    have h6 : eval ![2, 1] p = 6 := by
      simp [p]
      norm_num
    linarith
  have hp_rot : OMA.S_mo_184928.RotInvariant 4 p := by
    intro x y
    have harg : (2 * Real.pi / (4 : ℕ) : ℝ) = Real.pi / 2 := by
      push_cast
      ring
    rw [harg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [p]
    ring
  have hp_odd : OMA.S_mo_184928.OddInY p := by
    intro x y
    simp [p]
    ring
  have h4 : Odd (4 : ℕ) := (h 4 (by decide) p hp_ne hp_rot hp_odd).1
  exact Nat.not_odd_iff_even.mpr (by decide) h4
