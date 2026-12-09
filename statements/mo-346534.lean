import Mathlib

/-!
# The square root of an integral operator with continuous kernel need not have a continuous kernel
Source: https://mathoverflow.net/questions/346534

The asker takes a compact metric space `X`, a strictly positive Borel measure `μ`, and a
self-adjoint compact positive operator `T` on `L²(X, μ)` given by a continuous kernel `K`.
Question Q1: is the (unique positive) square root `T^{1/2}` again an integral operator with a
continuous kernel?  Q2: if not, give a counterexample.

The claim below answers Q1 negatively and gives the counterexample (Q2): there are a compact
metric space `X`, a finite strictly positive Borel measure `μ` (`IsOpenPosMeasure`), and a
symmetric continuous kernel `K` such that the integral operator `T` of `K` on `L²(X, μ)` is
positive and compact, `T` has a positive square root `S`, and no positive square root of `T`
(in fact the unique one, `S`) is an integral operator with a continuous kernel `K'`
(equality of operators is as elements of `L²`, i.e. almost everywhere).
-/

namespace OMA.S_mo_346534

open MeasureTheory

theorem main :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (μ : Measure X) (_ : IsFiniteMeasure μ) (_ : μ.IsOpenPosMeasure)
      (K : X → X → ℝ),
      Continuous (Function.uncurry K) ∧ (∀ x y, K x y = K y x) ∧
      ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
        (∀ f : Lp ℝ 2 μ, T f =ᵐ[μ] fun x => ∫ y, K x y * f y ∂μ) ∧
        T.IsPositive ∧ IsCompactOperator T ∧
        (∃ S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, S.IsPositive ∧ S * S = T) ∧
        ∀ S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, S.IsPositive → S * S = T →
          ¬ ∃ K' : X → X → ℝ, Continuous (Function.uncurry K') ∧
            ∀ f : Lp ℝ 2 μ, S f =ᵐ[μ] fun x => ∫ y, K' x y * f y ∂μ := by
  sorry

end OMA.S_mo_346534
