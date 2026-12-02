import OMAStatements.S_mo_405292
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_405292.main := by
  intro p _
  let R := ZMod p
  let P := MvPolynomial (Fin 2) R
  let f (n : ℕ) (i : Fin 2) : P := if i = 0 then X 0 + X 1 ^ n else X i
  let g (n : ℕ) (i : Fin 2) : P := if i = 0 then X 0 - X 1 ^ n else X i
  have hf (n : ℕ) : (bind₁ (f n)).comp (bind₁ (g n)) = AlgHom.id R P := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [f, g, bind₁_X_right, AlgHom.comp_apply] <;> rfl
  have hg (n : ℕ) : (bind₁ (g n)).comp (bind₁ (f n)) = AlgHom.id R P := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [f, g, bind₁_X_right, AlgHom.comp_apply] <;> rfl
  let e (n : ℕ) : P ≃ₐ[R] P := AlgEquiv.ofAlgHom (bind₁ (f n)) (bind₁ (g n)) (hf n) (hg n)
  apply Infinite.of_injective e
  intro a b he
  have h := congrArg (fun v : P ≃ₐ[R] P => v (X 0)) he
  change bind₁ (f a) (X 0) = bind₁ (f b) (X 0) at h
  have hh : (X 0 : P) + X 1 ^ a = X 0 + X 1 ^ b := by
    simpa [bind₁_X_right, f] using h
  have hd := congrArg MvPolynomial.totalDegree (add_left_cancel hh)
  simpa only [totalDegree_X_pow] using hd
