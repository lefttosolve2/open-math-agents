import Mathlib

/-!
# Signed Radon representation of a bilinear form on continuous functions

Source: https://mathoverflow.net/questions/293899

For compact Hausdorff X and Y, a real bounded bilinear form B on C(X)
and C(Y) admits a finite signed Radon measure on X × Y exactly when there
is a single constant M bounding every finite linear combination of its
values by M times the uniform norm of the corresponding sum of product
functions. The coefficients in a combination have finite support. The
signed measure is exhibited as a difference of finite regular positive
Borel measures. The product carries its Borel sigma algebra. Compact
subsets of Euclidean spaces are included.

This is the integral bilinear form criterion in the concrete uniform
norm on product functions. See Raymond A. Ryan, Introduction to Tensor
Products of Banach Spaces, Chapter 3, The Injective Tensor Product:
https://link.springer.com/book/10.1007/978-1-4471-3903-4

The proof uses Hahn–Banach to extend the prescribed values on sums
of product functions. To represent a general real functional L, extend
the functional (c + f, c - f) ↦ c‖L‖ + L(f) with the same norm.
Its value at the constant pair (1,1) equals its norm, which makes the
extension positive. Applying Riesz–Markov to the two coordinates gives
the two measures. The converse follows by integrating each finite sum.
-/

noncomputable section
open MeasureTheory Set
open scoped CompactlySupported
namespace OMA.S_mo_293899

def elementary {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X,ℝ) × C(Y,ℝ)) : C(X × Y,ℝ) :=
  (p.1.comp ContinuousMap.fst) * (p.2.comp ContinuousMap.snd)

theorem main : ∀ (X Y : Type*) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [MeasurableSpace (X × Y)] [BorelSpace (X × Y)]
    (B : C(X,ℝ) →L[ℝ] C(Y,ℝ) →L[ℝ] ℝ),
    (∃ M : ℝ, 0 ≤ M ∧ ∀ a : (C(X,ℝ) × C(Y,ℝ)) →₀ ℝ,
      ‖Finsupp.linearCombination ℝ (fun p : C(X,ℝ) × C(Y,ℝ) => B p.1 p.2) a‖ ≤
        M * ‖Finsupp.linearCombination ℝ elementary a‖) ↔
    ∃ μ ν : Measure (X × Y), μ.Regular ∧ ν.Regular ∧ IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      ∀ u v, B u v = (∫ z : X × Y, u z.1 * v z.2 ∂μ) - ∫ z : X × Y, u z.1 * v z.2 ∂ν := by
  sorry

end OMA.S_mo_293899
