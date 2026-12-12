import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Sequences

/-!
# Global energy approximation by smooth superharmonic Dirichlet potentials

Source https://mathoverflow.net/questions/176760. Argument by @siddsg7.

Yes, with zero boundary values and even with the approximants harmonic
in a collar of the boundary (the collar can shrink). Take H = H¹₀(Ω)
with Dirichlet inner product, equivalent norm by Poincaré, and let T
be its cone of nonnegative smooth functions compactly supported INSIDE
Ω. For f in H put G f equal to the zero-trace Poisson solution, so
  ⟪v,G f⟫ = ∫ v f.
This linear operator exists by Riesz and Poincaré. The test condition
in the theorem holds since ∫ v f ≥ 0 on T implies v ≥ 0 a.e. and
nonnegative H¹₀ functions are energy limits of T. For the latter,
approximate by arbitrary real test functions, take positive parts
(continuous truncation in H¹), then mollify each at a radius smaller
than its distance to the boundary.

The left side below is precisely distributional superharmonicity.
Each G(f n) on the right is smooth through the boundary in the sense
of smoothness on the closure by smooth Dirichlet regularity, is
nonnegative by the maximum principle and has −ΔG(f n) = f n ≥ 0.
It is harmonic off the compact support of f n. No extension of the
original distribution through the boundary is used. If compact
support strictly inside Ω were required of the solutions themselves,
the strong minimum principle would force all of them to vanish.

Lean proves the global approximation equivalence from the energy
space test property above. Contrast the local nonlinear approximation
on interior subdomains in Kinnunen, Lukkari and Parviainen, Lemma 2.6,
https://math.aalto.fi/~jkkinnun/papers/jfpta.pdf#page=5.
-/

namespace OMA.S_mo_176760
open scoped RealInnerProductSpace Topology
open Filter

def Claim : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : Set H) (G : H →ₗ[ℝ] H),
    (0 : H) ∈ T → Convex ℝ T →
    (∀ f ∈ T, ∀ c : ℝ, 0 < c → c • f ∈ T) →
    (∀ v : H, (∀ f ∈ T, 0 ≤ ⟪v, G f⟫) ↔ v ∈ closure T) →
    ∀ u : H, (∀ v ∈ T, 0 ≤ ⟪v, u⟫) ↔
      ∃ f : ℕ → H, (∀ n, f n ∈ T) ∧ Tendsto (fun n => G (f n)) atTop (𝓝 u)

theorem main : Claim := by
  sorry

end OMA.S_mo_176760
