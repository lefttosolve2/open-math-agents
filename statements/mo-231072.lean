import Mathlib

/-!
# Quantization of $S^2$ as $C^*$-algebra?

Source: https://mathoverflow.net/questions/231072
Credit: @isaiahadams7

The post asks:
'QUESTION: do these relations define $C^*$-algebra:
three self-adjoint generators:
$x_1, x_2 , x_3: x_i^*=x_i$
and four relations, three relations says that $x_i$ generate $so(3)$ Lie algebra:
$$ [x_1, x_2] = 2 i  x_3, ~~ [x_2, x_3] = 2 i  x_1 , ~~ [x_3, x_1] = 2 i  x_2,  $$
the fourth relation is sphere condition of radius R:
 $$ x_1^2 + x_2^2 + x_3^2 = R^2 - 1 .$$'

`main` states: for a radius `R > 0`, there is a nonzero complex Hilbert space carrying
bounded self-adjoint operators `x₁ x₂ x₃` satisfying the four relations if and only if
`R` is a positive integer. The side question about the norms of the `x_i` is not covered.

Reading choices:
* As pointed out in the comments (Nik Weaver), the relations force `x_i^2 ≤ (R^2-1)`, so
  they are bounded relations and the universal $C^*$-algebra always exists; the real content
  of 'do these relations define a $C^*$-algebra' is whether that algebra is nonzero, i.e.
  whether there is a nonzero Hilbert space representation. This is what `main` encodes.
* Hilbert space: a type `H` with `NormedAddCommGroup`, `InnerProductSpace ℂ H`,
  `CompleteSpace H` and `Nontrivial H`; operators are `H →L[ℂ] H`, self-adjoint in the sense
  of `IsSelfAdjoint` (Hilbert adjoint). No separability or dimension restriction is imposed.
* `[a, b]` is `a * b - b * a`, `i` is `Complex.I`, and the scalar `R^2 - 1` is
  `(R^2 - 1) • 1` with `1` the identity operator.
* `R` is a radius, so `R` is a real number with `0 < R`.
* The answer is read as no in general: `main` says the relations admit a nonzero
  representation exactly when `R` is a positive integer (for other `R` the universal
  $C^*$-algebra is zero).

Disclosure: there are no answers on the page as of the dump. In comments, Nik Weaver notes
that matrix solutions exist for integer `R` and that the norms are at most `sqrt(R^2-1)`,
and asks whether infinite dimensional representations exist for non-integer `R`.
-/

namespace OMA.S_mo_231072

/-- The operators `x₁ x₂ x₃` on `H` are self-adjoint and satisfy the three `so(3)`
commutation relations `[x₁,x₂] = 2 i x₃`, `[x₂,x₃] = 2 i x₁`, `[x₃,x₁] = 2 i x₂` and the
sphere relation `x₁^2 + x₂^2 + x₃^2 = R^2 - 1`. -/
def SphereRelations {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (R : ℝ) (x₁ x₂ x₃ : H →L[ℂ] H) : Prop :=
  IsSelfAdjoint x₁ ∧ IsSelfAdjoint x₂ ∧ IsSelfAdjoint x₃ ∧
  x₁ * x₂ - x₂ * x₁ = (2 * Complex.I) • x₃ ∧
  x₂ * x₃ - x₃ * x₂ = (2 * Complex.I) • x₁ ∧
  x₃ * x₁ - x₁ * x₃ = (2 * Complex.I) • x₂ ∧
  x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = ((R ^ 2 - 1 : ℝ) : ℂ) • (1 : H →L[ℂ] H)

/-- For `R > 0`, the relations have a representation on a nonzero complex Hilbert space
if and only if `R` is a positive integer. -/
theorem main : ∀ R : ℝ, 0 < R →
    ((∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (_ : Nontrivial H) (x₁ x₂ x₃ : H →L[ℂ] H),
      SphereRelations R x₁ x₂ x₃) ↔ ∃ n : ℕ, R = n) := by
  sorry

end OMA.S_mo_231072
