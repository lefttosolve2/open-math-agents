import OMAStatements.S_mo_405292
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace D8Shears
open MvPolynomial
variable (R : Type*) [CommRing R]
noncomputable def up (n : ℕ) : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval (fun i => if i = 0 then X 0 + (X 1)^n else X 1)
noncomputable def down (n : ℕ) : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval (fun i => if i = 0 then X 0 - (X 1)^n else X 1)
lemma up_down (n : ℕ) : (up R n).comp (down R n) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [up, down]
lemma down_up (n : ℕ) : (down R n).comp (up R n) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [up, down]
noncomputable def shear (n : ℕ) : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  AlgEquiv.ofAlgHom (up R n) (down R n) (up_down R n) (down_up R n)
lemma shear_injective [Nontrivial R] : Function.Injective (shear R) := by
  intro n m h
  have hx := congrArg (fun e : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R =>
    e (X 0)) h
  change (up R n) (X 0) = (up R m) (X 0) at hx
  have hp : (X (1 : Fin 2) : MvPolynomial (Fin 2) R)^n = (X 1)^m := by
    apply add_left_cancel (a := (X (0 : Fin 2) : MvPolynomial (Fin 2) R))
    simpa [up] using hx
  have hd := congrArg MvPolynomial.totalDegree hp
  simpa only [MvPolynomial.totalDegree_X_pow] using hd
lemma whole : ∀ (p : ℕ) [Fact p.Prime],
    Infinite (MvPolynomial (Fin 2) (ZMod p) ≃ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p)) := by
  intro p hp
  exact Infinite.of_injective (shear (ZMod p)) (shear_injective (ZMod p))
end D8Shears

theorem OMA.solution : type_of% @OMA.S_mo_405292.main := D8Shears.whole
