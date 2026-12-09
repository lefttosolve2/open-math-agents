import Mathlib

/-!
# Quadratic characteristic and constancy

Source: https://mathoverflow.net/questions/237843
Credit: @SirMacke

The source asks for a justification of the claim made below equation (5.12) of Küchler–Sørensen,
"Exponential families of stochastic processes and Lévy processes": the score
`l̇_t = A_t - κ̇(θ) S_t` is a square integrable martingale with mean zero whose quadratic
characteristic (predictable quadratic variation) is `κ̈(θ) S_t`, where `S` is continuous and
non-decreasing with `S_0 = 0`; hence on every interval where `S` (so the quadratic
characteristic) is constant, `l̇` is constant.

We state this claim for a general square integrable càdlàg martingale `M` with mean zero, indexed
by `ℝ≥0`, whose quadratic characteristic `Q` is continuous (as `κ̈(θ) S` is in the source).
`Q` is the quadratic characteristic of `M` in the usual sense: an adapted process with continuous,
non-decreasing paths, `Q 0 = 0`, and `M² - Q` a martingale (a continuous adapted process is
predictable, so by Doob–Meyer uniqueness this is `⟨M⟩`). Conclusion: almost surely, whenever
`Q s = Q t` with `s ≤ t`, the path of `M` is constant on `[s, t]`.
-/

namespace OMA.S_mo_237843

open MeasureTheory Filter Topology
open scoped NNReal

theorem main :
    ∀ {Ω : Type} {m : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
      (𝓕 : Filtration ℝ≥0 m) (M Q : ℝ≥0 → Ω → ℝ),
      Martingale M 𝓕 μ →
      (∀ t, MemLp (M t) 2 μ) →
      (∀ t, ∫ ω, M t ω ∂μ = 0) →
      -- càdlàg paths
      (∀ ω t, ContinuousWithinAt (fun u => M u ω) (Set.Ici t) t) →
      (∀ ω t, ∃ l : ℝ, Tendsto (fun u => M u ω) (𝓝[<] t) (𝓝 l)) →
      -- `Q` is the (continuous) quadratic characteristic of `M`
      StronglyAdapted 𝓕 Q →
      (∀ ω, Continuous (fun t => Q t ω)) →
      (∀ ω, Monotone (fun t => Q t ω)) →
      (∀ ω, Q 0 ω = 0) →
      Martingale (fun t ω => M t ω ^ 2 - Q t ω) 𝓕 μ →
      ∀ᵐ ω ∂μ, ∀ s t : ℝ≥0, s ≤ t → Q s ω = Q t ω → ∀ u ∈ Set.Icc s t, M u ω = M s ω := by
  sorry

end OMA.S_mo_237843
