import Mathlib

/-!
# Neumann problem on a convex domain

Source: https://mathoverflow.net/questions/328319
Listed on the desk as https://lefttosolve.com/p/mo-328319

The question. Let `Ω` be a convex open bounded subset of `ℝⁿ` and let `u` be the solution of
`Δu = 1` in `Ω`, `∂u/∂ν = |Ω|ₙ / |∂Ω|ₙ₋₁` on `∂Ω`. Is it true that `u` is a convex function?
In the comments the asker confirms that `|Ω|ₙ` and `|∂Ω|ₙ₋₁` are the volume and the perimeter
of `Ω`, and that this boundary constant is the one forced by Green's formula (it is the
compatibility condition `∫_Ω Δu = ∫_∂Ω ∂u/∂ν`, which makes the problem solvable). The question
has no answer on the page; it is open there.

What is stated. `main` states the yes-answer in its natural universal reading: for every
dimension `n ≥ 1` and every nonempty bounded open convex `Ω ⊆ ℝⁿ`, every solution `u` of the
problem is convex on `Ω`. A proof answers the question yes; a counterexample (some `n`, some
such `Ω` whose solution is not convex) refutes it.

Why this reading of "the solution".
* A bounded convex open set can have corners (a polygon, a polytope), so there is in general
  no classical normal derivative on `∂Ω`; the standard meaning is the weak (variational)
  solution: `u ∈ H¹(Ω)` and, for every test function `v` smooth with compact support on
  `ℝⁿ` (so `v` may be nonzero on `∂Ω`),
  `∫_Ω ∇u · ∇v + ∫_Ω v = (|Ω| / |∂Ω|) · ∫_∂Ω v dσ`.
  This is Green's formula `∫_Ω (Δu) v = ∫_∂Ω (∂u/∂ν) v dσ − ∫_Ω ∇u · ∇v` with `Δu = 1` and
  `∂u/∂ν = |Ω|/|∂Ω|` (`ν` the outer normal). A convex bounded open set is a Lipschitz domain,
  so restrictions of such `v` are dense in `H¹(Ω)` and the trace is continuous: the identity
  for these `v` is the usual weak formulation. Taking `v = 1` near `closure Ω` shows the
  constant is the compatible one, and Lax–Milgram gives a solution, unique up to an additive
  constant (`Ω` is connected). So "the solution is convex" and "every solution is convex" say
  the same thing, and the hypothesis of `main` is satisfiable for every such `Ω`.
* Testing with `v` supported in `Ω` gives `Δu = 1` in the sense of distributions, so by
  Weyl's lemma `u` has a representative that is `C^∞` on `Ω`; convexity of `u` means convexity
  of this representative. Requiring `u` to be `C¹` on `Ω` therefore loses no solution, and it
  lets `∇u` be the classical gradient (`gradient`) on `Ω`. Membership in `H¹(Ω)` is
  `u ∈ L²(Ω)` and `∇u ∈ L²(Ω)`.

Conventions.
* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`; `|Ω|ₙ` is `volume Ω`; `∂Ω` is `frontier Ω`; the surface
  measure on `∂Ω` is the `(n-1)`-dimensional Hausdorff measure `μH[n-1]` restricted to
  `frontier Ω` (on a Lipschitz boundary it is the surface measure of the divergence theorem).
  Mathlib's `μH[d]` is not normalized, i.e. it is a fixed positive multiple of the normalized
  Hausdorff measure; the boundary term `(|Ω| / μH(∂Ω)) · ∫_∂Ω v dμH` is `|Ω|` times the mean
  of `v` over `∂Ω`, which does not change when the measure is multiplied by a constant, so the
  normalization does not matter.
* For such `Ω`, `0 < volume Ω < ∞` and `0 < μH[n-1] (frontier Ω) < ∞`, so the `toReal`s and
  the division are the real quantities (no junk value occurs). The integrals are of integrable
  functions: `∇u ∈ L²(Ω) ⊆ L¹(Ω)` (finite measure), `∇v` and `v` are bounded.
* The exponent `n - 1` is the real number `(n : ℝ) - 1` (no truncated subtraction).
* The source does not restrict `n`; `n = 0` is excluded since `ℝ⁰` is a point, `∂Ω = ∅` and the
  `(n-1)`-dimensional measure of the boundary is meaningless. For `n = 1` (`Ω` an interval,
  `μH[0]` counting measure on its two endpoints) the solution is an explicit convex quadratic;
  this case is kept since the source covers it.
* `Ω` is assumed nonempty, as in the source's setting (for `Ω = ∅` the conclusion holds
  trivially anyway).
-/

namespace OMA.S_mo_328319

open MeasureTheory
open scoped ContDiff

/-- Euclidean space `ℝⁿ`. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `u` is a (weak) solution of the Neumann problem `Δu = 1` in `Ω`,
`∂u/∂ν = |Ω|ₙ / |∂Ω|ₙ₋₁` on `∂Ω`: `u` is `C¹` on `Ω`, `u ∈ H¹(Ω)` (`u` and `∇u` are in
`L²(Ω)`), and for every smooth compactly supported `v : ℝⁿ → ℝ`
`∫_Ω ∇u · ∇v + ∫_Ω v = (|Ω| / H^{n-1}(∂Ω)) · ∫_∂Ω v dH^{n-1}`. -/
def IsNeumannSolution {n : ℕ} (Ω : Set (Space n)) (u : Space n → ℝ) : Prop :=
  ContDiffOn ℝ 1 u Ω ∧
  MemLp u 2 (volume.restrict Ω) ∧
  MemLp (fun x => gradient u x) 2 (volume.restrict Ω) ∧
  ∀ v : Space n → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
    (∫ x in Ω, inner ℝ (gradient u x) (gradient v x)) + (∫ x in Ω, v x) =
      (volume Ω).toReal / (μH[(n : ℝ) - 1] (frontier Ω)).toReal *
        ∫ x in frontier Ω, v x ∂μH[(n : ℝ) - 1]

/-- For every `n ≥ 1` and every nonempty bounded open convex `Ω ⊆ ℝⁿ`, the solution of
`Δu = 1` in `Ω`, `∂u/∂ν = |Ω|ₙ / |∂Ω|ₙ₋₁` on `∂Ω` (unique up to an additive constant) is a
convex function on `Ω`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ Ω : Set (Space n), Ω.Nonempty → IsOpen Ω → Convex ℝ Ω →
      Bornology.IsBounded Ω → ∀ u : Space n → ℝ, IsNeumannSolution Ω u → ConvexOn ℝ Ω u := by
  sorry

end OMA.S_mo_328319
