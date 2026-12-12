import Mathlib

/-!
# Detecting order of contact by successive point blow-ups

Source: https://mathoverflow.net/questions/445241
Credit: @treybeathard-jpg

The source asks for a geometric construction distinguishing all finite orders
of contact with a line or circle. The construction works for any regular
analytic comparison curve F = 0, using its defining function F as the vertical
coordinate in a local chart. A nondegenerate line and a positive-radius circle
are regular comparison curves at every point on them.

For real analytic germs F and γ at the marked points and regular γ, contact
of order k means that F ∘ γ and its first k-1 derivatives vanish at the point,
while its k-th derivative does not. A suitable horizontal coordinate is a
linear functional u. The two components u and F have independent differentials,
and the centered u ∘ γ is a local parameter for the moving curve.

The first-coordinate chart of the real point blow-up sends the moving germ
(x, g) to its strict transform (x, g / x). The comparison germ remains the
horizontal axis. The functions gₘ are the vertical coordinates of the strict
transforms, extended analytically across the marked point. Each blow-up lowers
the contact order by one. The curves intersect transversely after k-1 blows
and no longer meet at the marked point after k blows.
-/

open Filter Function
open scoped Topology

namespace OMA.S_mo_445241

/-- Include the zeroth derivative to require that the two curves meet. Order zero
at a later stage means the lifted point no longer lies on the comparison curve. -/
def ExactOrder (f : ℝ → ℝ) (t : ℝ) (k : ℕ) : Prop :=
  (∀ j < k, iteratedDeriv j f t = 0) ∧ iteratedDeriv k f t ≠ 0

/-- The lifted germs have exactly the predicted finite derivative orders. -/
def AnalyticResolution : Prop :=
    ∀ (γ : ℝ → ℝ × ℝ) (F : ℝ × ℝ → ℝ) (t : ℝ) (k : ℕ),
      0 < k → AnalyticAt ℝ γ t → AnalyticAt ℝ F (γ t) →
      deriv γ t ≠ 0 → fderiv ℝ F (γ t) ≠ 0 → ExactOrder (F ∘ γ) t k →
      ∃ (u : (ℝ × ℝ) →L[ℝ] ℝ) (g : ℕ → ℝ → ℝ),
        Injective (fun w => (u w, fderiv ℝ F (γ t) w)) ∧
        deriv (fun s => u (γ s)) t ≠ 0 ∧
        g 0 =ᶠ[𝓝 t] F ∘ γ ∧
        (∀ m ≤ k, AnalyticAt ℝ (g m) t ∧ ExactOrder (g m) t (k - m)) ∧
        (∀ m < k, ∀ᶠ s in 𝓝 t, s ≠ t →
          g (m + 1) s = g m s / (u (γ s) - u (γ t))) ∧
        g (k - 1) t = 0 ∧ deriv (g (k - 1)) t ≠ 0 ∧ g k t ≠ 0

/-- The geometric count also works for smooth curves. A continuous nonvanishing
factor in the stated local coordinate fixes the precise order of approach. -/
def SmoothResolution : Prop :=
    ∀ (γ : ℝ → ℝ × ℝ) (F : ℝ × ℝ → ℝ) (t : ℝ) (k : ℕ),
      0 < k → DifferentiableAt ℝ γ t → DifferentiableAt ℝ F (γ t) →
      ContDiffAt ℝ k (F ∘ γ) t →
      deriv γ t ≠ 0 → fderiv ℝ F (γ t) ≠ 0 → ExactOrder (F ∘ γ) t k →
      ∃ (u : (ℝ × ℝ) →L[ℝ] ℝ) (g : ℕ → ℝ → ℝ),
        Injective (fun w => (u w, fderiv ℝ F (γ t) w)) ∧
        deriv (fun s => u (γ s)) t ≠ 0 ∧
        g 0 =ᶠ[𝓝 t] F ∘ γ ∧
        (∀ m ≤ k, ∃ U : ℝ → ℝ, ContinuousAt U t ∧ U t ≠ 0 ∧
          g m =ᶠ[𝓝 t] (fun s => (s - t)^(k - m) * U s)) ∧
        (∀ m < k, ∀ᶠ s in 𝓝 t, s ≠ t →
          g (m + 1) s = g m s / (u (γ s) - u (γ t))) ∧
        (∀ m < k, g m t = 0) ∧ deriv (g (k - 1)) t ≠ 0 ∧ g k t ≠ 0

theorem main : AnalyticResolution ∧ SmoothResolution := by
  sorry

end OMA.S_mo_445241
