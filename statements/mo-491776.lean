import Mathlib

/-!
# MathOverflow 491776: How to apply Kolmogorov's continuity criterion to a Karhunen–Loève expansion

Source: https://mathoverflow.net/questions/491776
Credit: @YevhenDiachenko0

The edited question: let `F_k(ω,x) = ∑_{i ≤ k} f_i(x) η_i(ω)` be the partial sums, let `F` be such
that for a.e. `ω` the partial sums `F_k(ω,·)` converge to `F(ω,·)` in `L²([0,1])`, and let `G` be a
process with a.s. continuous trajectories such that `F_k(·,x) → G(·,x)` a.s. for every `x ∈ [0,1]`.
Show that a.s. `F(ω,·)` has a continuous representative in its equivalence class.
Conventions: `[0,1]` carries Lebesgue measure `volume.restrict (Icc 0 1)`; partial sums run over the
indices `0, …, k-1`; the `f_i : ℝ → ℝ` are Lipschitz on `[0,1]` as in the post; the process `G` has
measurable sections `G(·,x)`. The Gaussian, independence and summability hypotheses of the post are
only used to produce `G` (Kolmogorov's theorem), which the question takes as given, so the statement
drops them (the `η_i` are arbitrary real random variables): this only makes it more general. The
convergence `F_k → F` in `L²(Ω, L²([0,1]))` is not needed either and is omitted.
-/

open MeasureTheory Filter Topology

namespace OMA.S_mo_491776

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (η : ℕ → Ω → ℝ) (f : ℕ → ℝ → ℝ) (F G : Ω → ℝ → ℝ),
      (∀ i, Measurable (η i)) →
      (∀ i, ∃ L : NNReal, LipschitzOnWith L (f i) (Set.Icc 0 1)) →
      (∀ᵐ ω ∂P, MemLp (F ω) 2 (volume.restrict (Set.Icc (0:ℝ) 1)) ∧
        Tendsto (fun k => eLpNorm (fun x => (∑ i ∈ Finset.range k, f i x * η i ω) - F ω x) 2
          (volume.restrict (Set.Icc (0:ℝ) 1))) atTop (𝓝 0)) →
      (∀ x ∈ Set.Icc (0:ℝ) 1, Measurable fun ω => G ω x) →
      (∀ᵐ ω ∂P, ContinuousOn (G ω) (Set.Icc 0 1)) →
      (∀ x ∈ Set.Icc (0:ℝ) 1, ∀ᵐ ω ∂P,
        Tendsto (fun k => ∑ i ∈ Finset.range k, f i x * η i ω) atTop (𝓝 (G ω x))) →
      ∀ᵐ ω ∂P, ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 1) ∧
        F ω =ᵐ[volume.restrict (Set.Icc (0:ℝ) 1)] g := by
  sorry

end OMA.S_mo_491776
