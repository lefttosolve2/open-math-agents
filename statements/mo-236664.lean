import Mathlib

/-! # A Hartogs-type criterion for flatness
https://mathoverflow.net/questions/236664

We give the negative answer already for U and Y affine spaces of dimensions five
and three. The open V is the complement of the union of the coordinate planes
x₀=x₁=0 and x₀=x₂=0, each of codimension two. Smoothness on V is expressed
by the submersion criterion for maps between complex affine spaces.
-/
namespace OMA.S_mo_236664

abbrev R := MvPolynomial (Fin 3) ℂ
abbrev S := MvPolynomial (Fin 5) ℂ

def V (x : Fin 5 → ℂ) : Prop := x 0 ≠ 0 ∨ (x 1 ≠ 0 ∧ x 2 ≠ 0)

noncomputable def pt (p : Fin 3 → S) (x : Fin 5 → ℂ) : Fin 3 → ℂ := fun i => MvPolynomial.eval x (p i)

noncomputable def jac (p : Fin 3 → S) (x v : Fin 5 → ℂ) : Fin 3 → ℂ := fun i => ∑ j, MvPolynomial.eval x (MvPolynomial.pderiv j (p i)) * v j

theorem main : ∃ p : Fin 3 → S,
    (∀ y, ∃ x, V x ∧ pt p x = y) ∧
    (∀ x, V x → Function.Surjective (jac p x)) ∧
    (letI := (MvPolynomial.aeval p : R →ₐ[ℂ] S).toRingHom.toAlgebra; ¬ Module.Flat R S) := by sorry
end OMA.S_mo_236664
