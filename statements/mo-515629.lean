import Mathlib

/-!
# Taylor expansion in one generator of the analytic quantum torus

The torus Hilbert space is represented on its Fourier side by square-summable complex sequences
on $\mathbb Z^2$. The two unitaries are specified on the Fourier basis by the shifts and phase
from the source. Laurent monomials use the order $U^m V^n$.

The ambient von Neumann algebra is the weak-operator closure of the complex span of these
monomials. Analyticity is vanishing of the Fourier coefficients outside the first quadrant.
A coefficient depending only on $U$ is in the weak-operator closure of the span of nonnegative
powers of $U$. The Taylor expansion is interpreted as convergence of the ordinary partial sums
in the weak operator topology used for Fourier expansions in the question.

Source [MathOverflow 515629](https://mathoverflow.net/questions/515629).
-/

namespace OMA.S_mo_515629

open ContinuousLinearMapWOT Filter
open scoped BigOperators InnerProductSpace lp Topology

noncomputable section

abbrev HilbertSpace := ℓ²(ℤ × ℤ, ℂ)
abbrev Operator := HilbertSpace →WOT[ℂ] HilbertSpace
abbrev UnitaryOperator := HilbertSpace ≃ₗᵢ[ℂ] HilbertSpace

def basisVector (m n : ℤ) : HilbertSpace :=
  lp.single 2 (m, n) 1

def toOperator (U : UnitaryOperator) : Operator :=
  ofCLM U.toContinuousLinearEquiv.toContinuousLinearMap

def quantumTorus (U V : UnitaryOperator) : Set Operator :=
  closure (Submodule.span ℂ (Set.range fun mn : ℤ × ℤ =>
    toOperator (U ^ mn.1) * toOperator (V ^ mn.2)) : Set Operator)

def analyticInFirstGenerator (U : UnitaryOperator) : Set Operator :=
  closure (Submodule.span ℂ (Set.range fun n : ℕ => toOperator U ^ n) : Set Operator)

def FourierCoeff (A : Operator) (m n : ℤ) : ℂ :=
  ⟪basisVector m n, A (basisVector 0 0)⟫_ℂ

theorem main :
    ∀ (θ : ℝ) (U V : UnitaryOperator),
      (∀ m n, U (basisVector m n) = basisVector (m + 1) n) →
      (∀ m n, V (basisVector m n) =
        Complex.exp (2 * (Real.pi : ℂ) * (θ : ℂ) * (m : ℂ) * Complex.I) •
          basisVector m (n + 1)) →
      ∀ A ∈ quantumTorus U V,
        (∀ m n, m < 0 ∨ n < 0 → FourierCoeff A m n = 0) →
        ∃ B : ℕ → Operator, (∀ n, B n ∈ analyticInFirstGenerator U) ∧
          Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, B n * toOperator V ^ n) atTop (𝓝 A) := by
  sorry

end

end OMA.S_mo_515629
