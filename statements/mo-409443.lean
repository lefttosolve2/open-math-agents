import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Reverse growth with a frequency bound
Source: https://mathoverflow.net/questions/409443

The post asks for sufficient extra assumptions. Use the usual quadratic
ellipticity convention, identity principal matrix and constant c>0.
For a nonzero solution of Δu=cu use Almgren's frequency with
 F(t)=∫_{B_t} u², H(t)=∫_{∂B_t} u², D(t)=∫_{B_t} (|∇u|²+c u²),
 X(t)=∫_{∂B_t} (∂νu)².
The radial identities below are the inputs. Coarea gives F'=H.
Integrating by parts gives D=∫_{∂B_t} u ∂νu, hence D²≤HX and the
formula for H'. For D' integrate the divergence of
 x(|∇u|²+c u²)-2(x·∇u)∇u, which equals (d-2)|∇u|²+d c u².
These calculations apply on interior balls by regularity (or up to
R with the stated continuity). H is positive for nonzero solutions
by the energy identity and interior analyticity.

Prove frequency monotonicity and the ball inequality, with the exponent
depending only on d and an upper bound N on the frequency at R. A
frequency constraint is natural: in three dimensions the solutions
exp(√c z) Re((x+iy)^m) have mass on radius t between exp(±2√c t)
times t^(2m+3) times the unit-ball polynomial mass by scaling.
-/

open Set
namespace OMA.S_mo_409443

theorem main : ∀ (F H D X : ℝ → ℝ) (c d N r R : ℝ), 0 < c → 0 < r → r ≤ R →
    ContinuousOn F (Icc 0 R) → ContinuousOn H (Icc 0 R) →
    ContinuousOn D (Icc 0 R) → F 0 = 0 →
    (∀ t ∈ Ioc 0 R, 0 ≤ F t ∧ 0 < H t) →
    (∀ t ∈ Ioo 0 R, D t ^ 2 ≤ H t * X t ∧
      HasDerivAt F (H t) t ∧
      HasDerivAt H ((d-1)*H t/t+2*D t) t ∧
      HasDerivAt D (((d-2)*D t+2*c*F t)/t+2*X t) t) →
    R*D R/H R ≤ N →
    MonotoneOn (fun t => t*D t/H t) (Ioc 0 R) ∧
    F R ≤ (R/r)^(d+2*N)*F r := by
  sorry

end OMA.S_mo_409443
