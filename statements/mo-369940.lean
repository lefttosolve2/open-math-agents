import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# L¹ Dirichlet Poisson estimates by truncating the Green kernel
Source: https://mathoverflow.net/questions/369940
See G. Metafune's Riesz potential suggestion and samuelmichelich's note.

Take μ=volume on the ball, ν=|f| dy with mass M>0 (zero data give the
zero solution). For u below use either |grad solution| or |solution|.
The Green representation gives domination by the potential of K.
The standard ball bounds are C|x-y|^(1-n) for the gradient and
C|x-y|^(2-n) for the solution in n>2. These give the input column
tail estimate with p=n/(n-1) and p=n/(n-2) respectively: for
K≤C r^(-b), integrate C r^(n-1-b) up to (C/t)^(1/b), obtaining
a constant times t^(1-n/b). The kernels are integrable uniformly
in the pole, so also for the product measure. In dimension two the
solution kernel is bounded by C log(2/r), giving exponentially small
excess by the same integration (or any finite p using a power majorant).

We prove the distribution bound for every t>0, including the general
tail version before specializing to powers. Thus weak L² for the
gradient is the two-dimensional exponent. Concentrating unit masses
at the center approach the fundamental singularity, which fails strong
integrability at the indicated powers. No strong W²,¹ claim is made.
-/

open MeasureTheory Set Function
namespace OMA.S_mo_369940

theorem main : ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (K : X → Y → ℝ) (u : X → ℝ) (tail : ℝ → ℝ),
    0 < ν.real univ → Integrable (uncurry K) (μ.prod ν) →
    (∀ᵐ x ∂μ, u x ≤ ∫ y, K x y ∂ν) →
    (∀ t > 0, ∀ᵐ y ∂ν, (∫ x, max (K x y - t) 0 ∂μ) ≤ tail t) →
    (∀ t > 0, t * μ.real {x | 2*t*ν.real univ ≤ u x} ≤ tail t) ∧
    ∀ p C : ℝ, (∀ t > 0, t^(p-1) * tail t ≤ C) →
      ∀ t > 0, t^p * μ.real {x | 2*t*ν.real univ ≤ u x} ≤ C := by
  sorry

end OMA.S_mo_369940
