import Mathlib

/-!
# A generalized Radon transform with zero kernel and lower-dimensional target

The question asks if a generalized Radon transform between compact smooth
manifolds must have a nontrivial kernel whenever the source dimension
exceeds the target dimension. Here X is the two-dimensional torus, Y the
circle, and Z their product. The maps from Z to X and Y are the coordinate
projections. Both are smooth submersions. A real function K on Z,
multiplied by the product of the normalized Haar measures, gives the
incidence density. Its strict positivity and smoothness in the standard
periodic coordinates are part of the assertion.

The generalized density on Y acts on a smooth test g by integrating
(f ∘ p)(g ∘ q)K against product Haar measure. The theorem gives K for
which vanishing of all those pairings forces the continuous input f to
vanish, hence also any smooth input. Smoothness on the torus is expressed
by smoothness of the lift to its Euclidean covering space, whose covering
map is a local diffeomorphism. Smooth circle tests are expressed the same way.

The proof assigns each input Fourier mode a distinct positive output
frequency. The conjugates at negative frequencies keep the weight real.
A positive constant and a bound on the size of the perturbation make the
density strictly positive. The positive mode weights control every fixed
order of derivative. Testing against the corresponding circle character
recovers each input coefficient up to its nonzero weight.

Source: https://mathoverflow.net/questions/202527/kernel-of-the-radon-transform
-/

noncomputable section
open Set Filter MeasureTheory AddCircle UnitAddTorus
open scoped Topology ComplexConjugate ContDiff
namespace OMA.S_mo_202527

abbrev Source := UnitAddTorus (Fin 2)

abbrev Target := UnitAddCircle

abbrev Cover := (Fin 2 → ℝ) × ℝ

def quotient (u : Cover) : Source × Target := (fun i => (u.1 i : Target), (u.2 : Target))

abbrev sourceHaar : Measure Source := Measure.pi (fun _ : Fin 2 => (haarAddCircle : Measure Target))

def pairing (K : Source × Target → ℝ) (f : C(Source,ℂ)) (g : C(Target,ℂ)) : ℂ :=
  ∫ z, f z.1 * (g z.2 * (K z:ℂ)) ∂sourceHaar.prod haarAddCircle

theorem main : ∃ K : Source × Target → ℝ,
    Continuous K ∧ (∀ z, 0 < K z) ∧ ContDiff ℝ ∞ (fun u : Cover => K (quotient u)) ∧
    ∀ f : C(Source,ℂ),
      (∀ g : C(Target,ℂ), ContDiff ℝ ∞ (fun y : ℝ => g (y:Target)) → pairing K f g = 0) →
      f = 0 := by
  sorry

end OMA.S_mo_202527
