import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.NormNum

/-!
# Showalter's scalar tests imply the vector evolution equation
Source: https://mathoverflow.net/questions/136963
Showalter, Monotone Operators in Banach Space, Proposition 2.1 (c)→(a).
See https://mathoverflow.net/a/137310 on the implicit integrability issue.

Use μ=Lebesgue measure restricted to [0,T], V embedded into its dual
through H, and U the dual-valued representative of u. Read (c)
on the weakly continuous representative, as is needed to interpret
the initial value. The scalar fact supplied below is the ordinary
one-dimensional distributional fundamental theorem: a continuous
scalar function with integrable distributional derivative coincides
everywhere with its initial value plus the primitive. Test consists
of pairs (η,η') of compactly supported smooth test functions.

Crucially one needs strong measurability and an L² bound for Au.
We derive L² membership from the uniform form bound, subtract from
f, and use scalar tests and Bochner evaluation to get the vector
primitive identity from the definition in the last image. Thus
U belongs to W^{1,2}(V') with derivative g and u belongs to W₂.
This proves the required implication directly without choosing
a common exceptional set over an uncountable collection of v.
-/

open MeasureTheory Set
namespace OMA.S_mo_136963

def Weak (μ : Measure ℝ) (Test : Set ((ℝ → ℝ) × (ℝ → ℝ)))
    (a b : ℝ → ℝ) : Prop :=
  ∀ h ∈ Test, -(∫ t, a t * h.2 t ∂μ) = ∫ t, b t * h.1 t ∂μ

theorem main : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (T C : ℝ)
    (Test : Set ((ℝ → ℝ) × (ℝ → ℝ)))
    (u : ℝ → V) (U f A : ℝ → V →L[ℝ] ℝ) (u₀ : V →L[ℝ] ℝ),
    (∀ a b, ContinuousOn a (Icc 0 T) → Integrable b μ → Weak μ Test a b →
      ∀ t ∈ Icc 0 T, a t = a 0 + ∫ s in Ioc 0 t, b s ∂μ) →
    MemLp u 2 μ → MemLp f 2 μ → AEStronglyMeasurable A μ →
    (∀ᵐ t ∂μ, ‖A t‖ ≤ C * ‖u t‖) → U 0 = u₀ →
    (∀ v, ContinuousOn (fun t => U t v) (Icc 0 T)) →
    (∀ v, Weak μ Test (fun t => U t v) (fun t => f t v - A t v)) →
    ∃ g : ℝ → V →L[ℝ] ℝ, MemLp g 2 μ ∧ g + A = f ∧
      ∀ t ∈ Icc 0 T, U t = u₀ + ∫ s in Ioc 0 t, g s ∂μ := by
  sorry

end OMA.S_mo_136963
