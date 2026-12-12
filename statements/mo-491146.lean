import Mathlib.Analysis.Calculus.Taylor

/-!
# Weak order of the two-point Euler simulation
Source: https://mathoverflow.net/questions/491146

Interpret convergence in the weak sense used for pricing. For a terminal
test φ take u(t,x) to be its exact backward value, so u(T,·) = φ.
Writing r = √Δt, the recursion is precisely expectation on the binary
tree of independent fair increments ±r. Time and state dependence are
allowed in both coefficients.

The smooth backward equation is imposed in directional form. At a node,
put F(s) = u(t+s², x+f(t,x)s²+g(t,x)s). Then F''(0) = 2uₜ + 2f uₓ +
g² uₓₓ = 0. Assume C⁴ regularity along these curves (with an extension
at the endpoints) and a uniform bound M on their fourth derivatives
for |s| ≤ r. The explicit estimate is M N r⁴/24 = M T²/(24 N) for
N steps. This is weak order one for such tests. It does not assert strong
convergence for an unspecified coupling or smoothness of a call payoff.
-/

open Set

namespace OMA.S_mo_491146

noncomputable def step (f g : ℝ → ℝ → ℝ) (t x s : ℝ) : ℝ :=
  x + f t x * s^2 + g t x * s

noncomputable def tree (f g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (r : ℝ) :
    ℕ → ℝ → ℝ → ℝ
  | 0, _, x => φ x
  | n+1, t, x =>
    (tree f g φ r n (t+r^2) (step f g t x r) +
     tree f g φ r n (t+r^2) (step f g t x (-r))) / 2

theorem main : ∀ (f g u : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (r M T : ℝ), 0 < r →
    (∀ x, u T x = φ x) →
    (∀ t x : ℝ, 0 ≤ t → t+r^2 ≤ T →
      let F := fun s => u (t+s^2) (step f g t x s)
      ContDiff ℝ 4 F ∧ iteratedDeriv 2 F 0 = 0 ∧
        ∀ s ∈ Icc (-r) r, |iteratedDeriv 4 F s| ≤ M) →
    ∀ N : ℕ, (N : ℝ)*r^2 = T → ∀ x,
      |tree f g φ r N 0 x - u 0 x| ≤ N * (M*r^4/24) := by
  sorry

end OMA.S_mo_491146
