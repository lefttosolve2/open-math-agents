import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The hypotheses of the proposed Itô–Wentzell formula need spatial regularity
Source: https://mathoverflow.net/questions/300231

Even with a continuous deterministic field, the two displayed
representations alone do not ensure a semimartingale composition.
On [0,1] take any nonzero real Hilbert space, a unit vector e,
X(t)=t e (constant drift, zero diffusion) and f(t,x)=F(x)
(both field coefficients zero). This works with any driving Wiener
process in the question. The absence of spatial smoothness is crucial.

We produce a continuous F and deterministic trading positions bounded
by 1 on consecutive disjoint intervals (tₙ₊₁,tₙ] in [0,1] whose
finite gains tend to infinity. In particular these deterministic gains
are not bounded in probability on *any* probability space. This violates
the necessary good integrator condition for a semimartingale (the easy
direction of Bichteler–Dellacherie). Thus one cannot in general obtain
an Itô process, even allowing a local martingale term. The positive
smooth-field versions require further hypotheses.
-/

open Filter Set

namespace OMA.S_mo_300231

theorem main : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : H), ‖e‖ = 1 →
    ∃ (F : H → ℝ) (t a : ℕ → ℝ), Continuous F ∧ F 0 = 0 ∧
      StrictAnti t ∧ (∀ n, t n ∈ Ioc (0:ℝ) 1 ∧ |a n| ≤ 1) ∧
      Tendsto (fun N => ∑ n ∈ Finset.range N,
        a n * (F (t n • e) - F (t (n+1) • e))) atTop atTop := by
  sorry

end OMA.S_mo_300231
