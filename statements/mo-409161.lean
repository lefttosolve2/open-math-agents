import Mathlib

/-!
# Is a linear vector field a geodesible vector field?

Source: https://mathoverflow.net/questions/409161
Credit: @myonlinecode1988

The source (Ali Taghavi) asks:

> Assume that `A ∈ M_n(ℝ)` is a non-singular matrix. Is the flow of linear vector field
> `X' = AX` a geodesible flow on `ℝ^n ∖ {0}`? Namely, is there a Riemannian metric on
> `ℝ^n ∖ {0}` such that the trajectories of the linear vector field are unparametrized geodesics?

The source proves the case `n = 2` and asks the question for general `n`. This is an open
yes/no QUESTION of the source, not a claim of it; it is stated here in its affirmative polarity
(for every `n` and every non-singular `A`). A proof of `main` answers the question YES, a
disproof (a counterexample `n`, `A`) answers it NO.

## Encoding

`ℝ^n ∖ {0}` is the open subset `U = {x | x ≠ 0}` of `Fin n → ℝ`, which carries the global
identity chart, so a Riemannian metric on it is exactly a smooth (`C^∞`) map `G` from `U` to
the symmetric positive definite `n × n` real matrices (`G x i j = g_x(e_i, e_j)`).

The vector field is `X x = A x` (`A *ᵥ x`), which does not vanish on `U` since `A` is
non-singular. For a nowhere vanishing vector field `X`, its trajectories are unparametrized
geodesics of `g` iff `∇_X X = λ X` for some function `λ` (`∇` the Levi-Civita connection);
`λ` is then automatically smooth (`λ = g(∇_X X, X) / g(X, X)`), so no regularity is imposed on it.
In coordinates, `(∇_X X)^k = X(X^k) + Γ^k_{ij} X^i X^j` with `X(X^k) = (A (A x))_k`.
Lowering the index with the (invertible) matrix `G x`, the condition `∇_X X = λ X` (`λ` is called `c` in Lean) becomes
`G x (A A x) + Σ_{ij} Γ_{l,ij} X^i X^j = λ x · (G x X)_l` for all `l`, where
`Γ_{l,ij} = ½ (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. Using the symmetry of `G` this is
`G x (A A x) + (D_X G) X - ½ (X ⬝ (∂_l G) X)_l = λ x • G x X`,
where `D_v G = fderiv ℝ G x v` and `∂_l G = fderiv ℝ G x (Pi.single l 1)`.
-/

namespace OMA.S_mo_409161

open Matrix
open scoped ContDiff

/-- `G` is a (smooth) Riemannian metric on the open set `U ⊆ ℝ^n`, written in the
standard coordinates: a `C^∞` field of symmetric positive definite matrices
(stored as arrays `Fin n → Fin n → ℝ`, which carry Mathlib's normed-space structure). -/
def IsRiemannianMetricOn {n : ℕ} (G : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (U : Set (Fin n → ℝ)) : Prop :=
  ContDiffOn ℝ ∞ G U ∧ ∀ x ∈ U, (Matrix.of (G x)).PosDef

/-- The lowered covariant derivative `g(∇_X X, ·)` at `x` of the linear vector field
`X y = A y` for the metric `G`, written via the Christoffel symbols of the first kind. -/
noncomputable def loweredCovDerivSelf {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (G : (Fin n → ℝ) → Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  Matrix.of (G x) *ᵥ (A *ᵥ (A *ᵥ x)) + Matrix.of (fderiv ℝ G x (A *ᵥ x)) *ᵥ (A *ᵥ x)
    - (1 / 2 : ℝ) • fun l => (A *ᵥ x) ⬝ᵥ (Matrix.of (fderiv ℝ G x (Pi.single l 1)) *ᵥ (A *ᵥ x))

/-- The linear vector field `x ↦ A x` is geodesible on `ℝ^n ∖ {0}`: there is a Riemannian
metric on `ℝ^n ∖ {0}` for which `∇_X X` is pointwise proportional to `X`, i.e. the trajectories
of `X' = A X` are unparametrized geodesics. -/
def LinearFieldGeodesible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ G : (Fin n → ℝ) → Fin n → Fin n → ℝ,
    IsRiemannianMetricOn G {x | x ≠ 0} ∧
    ∃ c : (Fin n → ℝ) → ℝ, ∀ x : Fin n → ℝ, x ≠ 0 →
      loweredCovDerivSelf A G x = c x • (Matrix.of (G x) *ᵥ (A *ᵥ x))

/-- Open question of the source, stated affirmatively: for every `n` and every non-singular
`A ∈ M_n(ℝ)`, the linear vector field `X' = A X` is geodesible on `ℝ^n ∖ {0}`. -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.det ≠ 0 →
    LinearFieldGeodesible A := by
  sorry

end OMA.S_mo_409161
