import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# An analytic Beltrami coefficient with boundary degeneration
Source: https://mathoverflow.net/questions/74267
We answer the requested disk question 2 as written, even for an
orientation preserving homeomorphism of the disk onto itself. Pointwise
values in the open disk do not imply a uniform ellipticity gap.

Write u = 1 - |z|². Take f(z) = z h(u), μ(z) = z² b(u). The theorem
verifies the radial criteria below with p=3.
* Squared output radius R(u) decreases strictly from 1 to 0. Angles
  are unchanged. The two Wirtinger derivatives by the chain rule are
  h(u) - (1-u)h'(u) and -z² h'(u). The coefficient identity and the
  strict modulus bound thus give the equation and positive Jacobian.
* b is real analytic for 0 < u ≤ 1 and bounded by one. The derivatives
  of z² b(u) are bounded by a constant times 1+|b'(u)|. Polar area
  integration of a function of u is π times integration on (0,1).
  Hence the integral in the conclusion gives precisely the needed
  derivative control for W^(1,3). There is no singularity at the center.
* The antiholomorphic derivative is unbounded, ruling out C¹ on the
  closed disk. This example has |μ| tending to one at the boundary.

This boundary issue is distinct from question 1 about interior regularity
of a quasiconformal homeomorphism under a uniform gap. There one may use
the compact-support lemma locally: cut off μ outside each smaller ball,
take its local diffeomorphic solution, and use the holomorphic univalent
transition map for solutions of the same coefficient. This argument
does not impose a principal normalization at infinity.
-/

open Set MeasureTheory

namespace OMA.S_mo_74267

noncomputable def h (u : ℝ) := 1 - u^(1/4:ℝ) / 2
noncomputable def den (u : ℝ) := 1 + 8*u^(3/4:ℝ) - 5*u
noncomputable def b (u : ℝ) := (den u)⁻¹
noncomputable def R (u : ℝ) := (1-u)*(h u)^2

theorem main :
    StrictAntiOn R (Icc 0 1) ∧ R '' Icc 0 1 = Icc 0 1 ∧
    (∀ u ∈ Ioc 0 1, AnalyticAt ℝ b u ∧ 0 < h u ∧ 0 < b u ∧ b u ≤ 1 ∧
      (1-u)*b u < 1 ∧ 0 < h u - (1-u)*deriv h u ∧
      b u * (h u - (1-u)*deriv h u) = -deriv h u) ∧
    IntegrableOn (fun u => |deriv b u|^3) (Ioo 0 1) ∧
    ∀ C : ℝ, ∃ u ∈ Ioo 0 1, C < (1-u)*|deriv h u| := by
  sorry

end OMA.S_mo_74267
