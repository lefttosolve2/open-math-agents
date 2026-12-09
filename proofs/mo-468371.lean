import OMAStatements.S_mo_468371
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

open OMA.S_mo_468371

-- Credit: @nithinlw
-- Refutes main: for f(x, y) = x (entire on C^2),
-- U (V f) (0, 0) = 1 while V (U f) (0, 0) = -1, so U and V do not commute.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468371.main) := by
  rintro ⟨hcomm, _⟩
  let f : ℂ × ℂ → ℂ := Prod.fst
  have hf : Differentiable ℂ f := differentiable_fst
  have hEq : U (V f) (0, 0) =
      V (U f) (0, 0) :=
    congrFun (hcomm f hf) (0, 0)
  have hU_f : U f = fun p : ℂ × ℂ => Complex.exp p.2 := by
    ext p
    simp [U, dx, f]
  have hV_f : V f = fun p : ℂ × ℂ => p.1 * Complex.exp p.2 := by
    ext p
    simp [V, dx, dy, f]
  have hUV : U (V f) (0, 0) = 1 := by
    rw [hV_f]
    simp [U, dx]
  have hVU : V (U f) (0, 0) = -1 := by
    rw [hU_f]
    simp [V, dx, dy, Complex.deriv_exp]
  rw [hUV, hVU] at hEq
  norm_num at hEq
