import Mathlib

/-!
# Left-invariant Riemannian distance on SL_3(R) under right translation
Source: https://mathoverflow.net/questions/294677

The asker considers a left-invariant Riemannian distance d on SL_3(R) and asks whether
d(xy, y) < C * eps whenever d(x, e) < eps, for a constant C independent of y.

A left-invariant Riemannian metric is the same as an inner product on the Lie algebra, and we
encode it as an injective linear map `T` from matrices into Euclidean space R^9 (every inner
product on sl_3 is the restriction of such a pull-back). The Riemannian (extended) distance
`riemEDist T a b` is the infimum of the lengths `int_0^1 |T (gamma^{-1} gamma')| dt` over C^1
curves gamma in SL_3(R) from a to b (curves are C^1 maps R -> matrices with determinant 1; the
derivative is taken entrywise).

Claim: the answer is NO. For every left-invariant Riemannian metric, every eps > 0 and every
constant C, there are x, y in SL_3(R) with d(x, e) < eps and d(xy, y) >= C * eps.
-/

namespace OMA.S_mo_294677

/-- Riemannian length of a curve of matrices for the left-invariant metric given by `T`. -/
noncomputable def curveLength
    (T : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 9))
    (γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    ‖T ((γ t)⁻¹ * Matrix.of fun i j => deriv (fun s => γ s i j) t)‖

/-- Left-invariant Riemannian (extended) distance on SL_3(R), as an infimum of lengths of
C^1 curves in SL_3(R). -/
noncomputable def riemEDist
    (T : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 9))
    (a b : Matrix.SpecialLinearGroup (Fin 3) ℝ) : ENNReal :=
  ⨅ (γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (_ : (∀ i j, ContDiff ℝ 1 (fun t => γ t i j)) ∧ γ 0 = (a : Matrix (Fin 3) (Fin 3) ℝ) ∧
      γ 1 = (b : Matrix (Fin 3) (Fin 3) ℝ) ∧ ∀ t, (γ t).det = 1),
    ENNReal.ofReal (curveLength T γ)

theorem main :
    ∀ (T : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 9)), Function.Injective T →
    ∀ ε : ℝ, 0 < ε → ∀ C : ℝ,
      ∃ x y : Matrix.SpecialLinearGroup (Fin 3) ℝ,
        riemEDist T x 1 < ENNReal.ofReal ε ∧
        ENNReal.ofReal (C * ε) ≤ riemEDist T (x * y) y := by
  sorry

end OMA.S_mo_294677
