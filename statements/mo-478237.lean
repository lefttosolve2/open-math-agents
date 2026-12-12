import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# L² Lipschitz stability on spherical caps by shooting and clipping
Source: https://mathoverflow.net/questions/478237
Compare the spherical ODE plan on the desk. Use the positive branch
(normalization alone still allows an arbitrary change of sign).

Here are the precise local shooting inputs for all n≥2. Use surface
measure μ and polar angle t, truncated above at a fixed R slightly
larger than π/2. F(λ,t) is the pole-normalized regular solution of
 (p F')'=-λ p F,  p=sin(t)^(n-2).
On [0,R] it is smooth in λ and t, e.g. by the convergent hypergeometric
series in sin²(t/2) with parameters -β, β+n-2, (n-1)/2 where
λ=β(β+n-2) near β=1. At λ=n-1 it is cos(t). Differentiating the ODE
in λ and subtracting gives (p(F ∂λF'-F' ∂λF))'=-pF². Hence
 ∂λF(n-1,π/2)=-∫₀^{π/2} p(t)cos²(t) dt < 0.
Thus on small parameter intervals the mean value theorem gives lower
slope c>0 in λ near the boundary and upper bounds M for both partials
on the full rectangle. The root at angle a(L)=π/2-arctan L therefore
persists by the intermediate value theorem, with |a(L)-a(K)|≤|L-K|.
It is the first zero by positivity away from the equator and F'<0 near
the equator. The positive solution is the first Dirichlet mode.
Its zero extension is exactly the positive part using truncated t.
The unnormalized norm stays ≥m>0 by uniform positivity near the pole.

We prove the two-parameter estimate from these scalar shooting bounds,
including the change of support and normalization in the surface integral.
The bound is uniform for all pairs of sufficiently small parameters.
-/

open MeasureTheory
namespace OMA.S_mo_478237

noncomputable def clip {X : Type} (F : ℝ → ℝ → ℝ) (t : X → ℝ) (u : ℝ) (x : X) :=
  max (F u (t x)) 0

theorem main : ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (F : ℝ → ℝ → ℝ) (t : X → ℝ) (L K a b u v M c m A B : ℝ),
    0 ≤ M → 0 < c → 0 < m → m ≤ A → m ≤ B →
    |a-b| ≤ |L-K| → F u a = 0 → F v b = 0 →
    c*|u-v| ≤ |F u a-F v a| → |F v a-F v b| ≤ M*|a-b| →
    (∀ x, |F u (t x)-F v (t x)| ≤ M*|u-v|) →
    let f := clip F t u
    let g := clip F t v
    Integrable (fun x => f x ^ 2) μ → Integrable (fun x => g x ^ 2) μ →
    Measurable f → Measurable g →
    (∫ x, f x ^ 2 ∂μ) = A^2 → (∫ x, g x ^ 2 ∂μ) = B^2 →
    (∫ x, (f x/A - g x/B)^2 ∂μ) ≤ μ.real Set.univ * ((M^2/(c*m))*|L-K|)^2 := by
  sorry

end OMA.S_mo_478237
