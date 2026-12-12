import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# An anisotropic deficit propagated to large balls
Source: https://mathoverflow.net/questions/325910

Take K<0 and Ric≥(n-1)K. Put ν=uniform probability on the unit tangent
sphere at the center, E(v)=Ric(v,v)-(n-1)K. Its average e equals
Scal/n-(n-1)K. If only a small fraction of directions are close to
the lower bound, even the simple estimate e≥δ ν{E≥δ} suffices.
Use the polar volume formula with μ the hyperbolic radial volume
measure truncated at any radius R, and q(t,v)=J(t,v)/J_K(t),
setting it to zero after the cut and to one for t≤0. Then μ(univ)
is the model volume, and integrating q gives the actual volume.

The two geometric inputs are ordinary raywise Bishop comparison
(q nonincreasing) and the uniform short-distance Jacobian expansion
 q(r,v) = 1 - E(v) r²/6 + O(r³).
Indeed the Jacobi matrix divided by r in parallel frames starts with
I-r²R_v/6, and the denominator uses R_v=KI. Use any r<R below the
injectivity radius with remainder bounded by B r³ and 12 B r ≤ e.
For e>0 this is always possible by smoothness and compactness of the
unit tangent sphere. Homogeneity makes the choice uniform in the center.
The resulting improvement at radius R subtracts a positive multiple
of the entire outer model annulus, even for arbitrarily large R. The
scale r can depend on the geometry beyond the Ricci lower bound.
-/

open MeasureTheory Set
namespace OMA.S_mo_325910

theorem main : ∀ {S : Type} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (q : ℝ → S → ℝ) (E : S → ℝ)
    (r B : ℝ), 0 < r → Integrable E ν → (∀ v, 0 ≤ E v) →
    (∀ t, Integrable (q t) ν) → Integrable (fun t => ∫ v, q t v ∂ν) μ →
    (∀ v, Antitone (fun t => q t v)) → (∀ t v, q t v ≤ 1) →
    (∀ v, q r v ≤ 1 - E v * r^2/6 + B*r^3) →
    let e := ∫ v, E v ∂ν
    (∀ D : Set S, MeasurableSet D → ∀ δ : ℝ, (∀ v ∈ D, δ ≤ E v) →
      ν.real D * δ ≤ e) ∧
    (12*B*r ≤ e →
      (∫ t, ∫ v, q t v ∂ν ∂μ) ≤ μ.real univ - μ.real (Ici r)*(e*r^2/12)) := by
  sorry

end OMA.S_mo_325910
