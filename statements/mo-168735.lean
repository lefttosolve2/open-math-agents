import Mathlib

/-!
# Jacobian Conjecture, Cubic-Keller maps

Source: https://mathoverflow.net/questions/168735
Credit: @SirMacke

The question: let `f : X = 𝔸ⁿ → Y = 𝔸ⁿ` be a cubic-linear Keller map `f(x) = x + (Ax)³`
(Drużkowski form: `f_i = x_i + (∑_j A_ij x_j)³`, with Jacobian determinant `1`), let `T ⊂ Y`
be a (prime) divisor with valuation ring `𝒪 = 𝒪_{Y,T} ⊂ K(Y)`, and let `𝒪_1, …, 𝒪_m` be the
valuation rings of `K(X)` obtained by normalizing `𝒪` in `K(X)`. Is there an example of a
matrix `A` and a divisor `T` such that one of the `𝒪_i` is not contained in `X` (does not
contain `k[X]`), i.e. such that `f` is not finite over `T`?

Formalization notes:
* `main` states the affirmative alternative (such an example exists); no `answer(...)` is used.
* The ground field is `ℂ` (the setting of the Jacobian conjecture); `n` is arbitrary.
* The Keller condition (implicit in the title and in the reduction the post refers to) is
  `det (∂f_i/∂x_j) = 1` as a polynomial.
* A prime divisor `T` of `𝔸ⁿ` is the zero set of an irreducible polynomial `g` (the
  polynomial ring is a UFD), and `𝒪 = ℂ[y]_(g)`.
* The `𝒪_i` are the localizations of the integral closure `B` of `𝒪` in `K(X)` at its maximal
  ideals, so `B = ⋂ 𝒪_i`, and every `𝒪_i` contains `ℂ[x]` iff every coordinate `x_k` is
  integral over `𝒪` (via `f^* : ℂ[y] → ℂ[x]`). After clearing denominators, `x_k` is integral
  over `𝒪` iff there is a nonzero polynomial `P` over `ℂ[y]` whose leading coefficient is
  not divisible by `g` with `(f^* P)(x_k) = 0` in `ℂ[x]`. `IsFiniteOverDivisor` is this
  condition for every `k`: "`f` is finite over `T`" in the sense of the post.
-/

namespace OMA.S_mo_168735

open MvPolynomial

/-- The cubic-linear (Drużkowski) map `x ↦ x + (A x)^3`, cubes taken coordinatewise. -/
noncomputable def cubicLinearMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Fin n → MvPolynomial (Fin n) ℂ :=
  fun i => X i + (∑ j, C (A i j) * X j) ^ 3

/-- The Keller condition: the Jacobian determinant of `F` is `1`. -/
def IsKeller {n : ℕ} (F : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  (Matrix.of fun i j => pderiv j (F i)).det = 1

/-- `f = F : 𝔸ⁿ → 𝔸ⁿ` is finite over the prime divisor `T = {g = 0}` of the target: every
coordinate `x_k` of the source is integral over the local ring `ℂ[y]_(g)` via `f^*`. -/
def IsFiniteOverDivisor {n : ℕ} (F : Fin n → MvPolynomial (Fin n) ℂ)
    (g : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ k : Fin n, ∃ P : Polynomial (MvPolynomial (Fin n) ℂ),
    ¬ g ∣ P.leadingCoeff ∧
      (P.map (aeval F).toRingHom).eval (X k) = 0

theorem main : ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (g : MvPolynomial (Fin n) ℂ),
    IsKeller (cubicLinearMap A) ∧ Irreducible g ∧
      ¬ IsFiniteOverDivisor (cubicLinearMap A) g := by
  sorry

end OMA.S_mo_168735
