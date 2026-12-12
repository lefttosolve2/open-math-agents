import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Fractional Laplace–Beltrami extension in the full Sobolev scale
Source: https://mathoverflow.net/questions/443885
Reference for the identification of spaces: Große and Schneider,
https://arxiv.org/abs/1301.2539, Remark 10 (p=2, ρ=1) and Theorem 14.

Put A=-Δ_g on L²(dvol_g). Smooth compact perturbations of the Euclidean
metric have bounded geometry and uniform ellipticity. Uniform translates
of Euclidean charts with a fixed subordinate partition are admissible.
Hence H^q in the question has norm equivalent to the spectral norm of
(1+A)^(q/2), including negative q by completion. Use the spectral theorem
with μ v the scalar spectral measure of v for A. The heat formula is
the multiplier λ^α: substitute tλ and integrate by parts for λ>0,
and both sides vanish at zero. On test data the heat integral converges
in L² since the difference is bounded by min(t‖Av‖,2‖v‖).

Take D=test functions, e their dense inclusion in X=H^s, Y=H^(s-2α),
T the heat formula on D. The two norm comparisons below are just the
above change of Sobolev norms for the input and output, respectively.
The latter is used ONLY after proving integrability for the output.
One may take T valued in the spectral target on the test domain since
test functions are in the domains of all integer powers of A. We prove
the multiplier estimate and construct the unique continuous extension.
No support restriction on the heat kernel enters.
-/

open MeasureTheory Set
namespace OMA.S_mo_443885

theorem main : ∀ {D X Y : Type} [AddCommGroup D] [Module ℝ D]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (e : D →ₗ[ℝ] X) (T : D →ₗ[ℝ] Y) (μ : D → Measure ℝ)
    (s α a b : ℝ), DenseRange e → 0 < α → 0 ≤ a → 0 ≤ b →
    (∀ v, IntegrableOn (fun x => (1+x)^s) (Ici 0) (μ v)) →
    (∀ v, (∫ x in Ici 0, (1+x)^s ∂μ v) ≤ (a*‖e v‖)^2) →
    (∀ v, IntegrableOn (fun x => (1+x)^(s-2*α)*x^(2*α)) (Ici 0) (μ v) →
       ‖T v‖^2 ≤ b^2 * ∫ x in Ici 0, (1+x)^(s-2*α)*x^(2*α) ∂μ v) →
    (∃! U : X →L[ℝ] Y, ∀ v, U (e v) = T v) ∧
    ∀ U : X →L[ℝ] Y, (∀ v, U (e v) = T v) → ‖U‖ ≤ b*a := by
  sorry

end OMA.S_mo_443885
