import Mathlib

/-!
# Number of critical points of a smooth function

Source: https://mathoverflow.net/questions/238034
Credit: @SirMacke

Are there closed manifolds for which the minimal number of critical points (possibly
degenerate) of a smooth function is strictly bigger than the stable Morse number?

The question is stated in its positive (existential) form: there is a closed smooth manifold
`M` with `stableMorseNumber M < critNumber M`.

Conventions.
* A closed manifold of dimension `n` is a compact, Hausdorff, second countable smooth (`C^∞`)
  manifold modelled on `EuclideanSpace ℝ (Fin n)` (no boundary). It need not be connected.
* `critNumber M` is the minimum, over smooth `f : M → ℝ`, of the number (in `ℕ∞`) of critical
  points of `f`, i.e. points where `mfderiv f = 0`. Degenerate critical points are allowed.
* A critical point `p` of a smooth function `g` is nondegenerate when the Hessian of `g` in the
  preferred chart at `p` (the second Fréchet derivative of `g ∘ (extChartAt p).symm` at the chart
  image of `p`) is a nondegenerate bilinear form, i.e. injective as a map `E → E →L ℝ`.
  At a critical point this does not depend on the chart. A Morse function is a smooth function
  all of whose critical points are nondegenerate.
* Stable Morse number (Pajitnov, "On the asymptotics of Morse numbers of finite covers of
  manifolds", arXiv math/9810136; Damian): the minimum, over all `k ≥ 0`, of the number of
  critical points of a Morse function `F` on `M × ℝ^k` which is quadratic at infinity: there is a
  nondegenerate quadratic form `Q` on `ℝ^k` (any signature) with `F (x, v) = Q v` outside a
  compact subset of `M × ℝ^k`. For `k = 0` the condition is empty, so the stable Morse number is
  at most the Morse number, as noted in the source. (Some later papers, e.g.
  Dimitroglou Rizell–Golovko, use the weaker "almost quadratic at infinity", `dF - dQ` bounded;
  this statement uses the classical definition.)
-/

open scoped Manifold ContDiff

noncomputable section

namespace OMA.S_mo_238034

/-- Euclidean space of dimension `d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Critical points of a real function on a manifold with model `I`. -/
def criticalSet {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    (I : ModelWithCorners ℝ F H) {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    (g : N → ℝ) : Set N :=
  {p | mfderiv I 𝓘(ℝ, ℝ) g p = 0}

/-- `p` is a nondegenerate critical point of `g`: a critical point whose Hessian in the chart at
`p` is nondegenerate. -/
def IsNondegCriticalPoint {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] (I : ModelWithCorners ℝ F H) {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] (g : N → ℝ) (p : N) : Prop :=
  p ∈ criticalSet I g ∧
    Function.Injective
      (fderiv ℝ (fderiv ℝ (g ∘ (extChartAt I p).symm)) (extChartAt I p p))

/-- A Morse function: smooth, with only nondegenerate critical points. -/
def IsMorse {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    (I : ModelWithCorners ℝ F H) {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    (g : N → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ ∀ p ∈ criticalSet I g, IsNondegCriticalPoint I g p

/-- The minimal number of critical points (possibly degenerate) of a smooth function on `M`. -/
def critNumber (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (E n) M] : ℕ∞ :=
  ⨅ (f : M → ℝ) (_ : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ f), (criticalSet 𝓘(ℝ, E n) f).encard

/-- `F : M × ℝ^k → ℝ` is quadratic at infinity: `F (x, v) = Q v` outside a compact set, for
some nondegenerate quadratic form `Q` on `ℝ^k`. -/
def IsQuadraticAtInfinity (k : ℕ) {M : Type} [TopologicalSpace M] (F : M × E k → ℝ) : Prop :=
  ∃ Q : QuadraticForm ℝ (E k), (QuadraticMap.associated Q).Nondegenerate ∧
    ∃ K : Set (M × E k), IsCompact K ∧ ∀ z ∉ K, F z = Q z.2

/-- The stable Morse number of `M`. -/
def stableMorseNumber (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (E n) M] : ℕ∞ :=
  ⨅ (k : ℕ) (F : M × E k → ℝ)
    (_ : IsMorse (𝓘(ℝ, E n).prod 𝓘(ℝ, E k)) F ∧ IsQuadraticAtInfinity k F),
    (criticalSet (𝓘(ℝ, E n).prod 𝓘(ℝ, E k)) F).encard

theorem main :
    ∃ (n : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (E n) M)
      (_ : IsManifold 𝓘(ℝ, E n) ∞ M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : CompactSpace M),
      stableMorseNumber n M < critNumber n M := by
  sorry

end OMA.S_mo_238034
