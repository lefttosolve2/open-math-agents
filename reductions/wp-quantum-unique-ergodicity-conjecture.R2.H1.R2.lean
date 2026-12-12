import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R2

-- Credit: @yilinma9680-cmyk
-- A fixed interval (1,2) of physical frequency differences suffices. Both
-- factors are fixed real eigenfunctions, with the lower frequency above one.
namespace OMA.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R2

open Filter Manifold MeasureTheory OMA.S_wp_quantum_unique_ergodicity_conjecture
open scoped ContDiff Manifold

noncomputable section

/-- The products determine volume among all probability measures. A route to
this purely geometric statement uses Schubert, Theorem 5(ii), on sphere fibers.
For a centered smooth test a its spherical means decay exponentially uniformly
in the base point. If a finite signed measure annihilates all band-filtered
means, its centered correlation has analytic Fourier transform vanishing on
(1,2), hence vanishes also at time zero. Hahn–Banach gives uniform density.
For each smooth even filter supported in the two reflected gap intervals, a
smoothed dyadic spectral cutoff on both sides of the propagated multiplier
has a finite diagonal kernel made from just these products. Fixed-time Egorov
and the diagonal local Weyl law give the filtered spherical mean uniformly
after rescaling. This argument places no quantum-limit hypothesis on m. -/
def H1 : Prop :=
    ∀ (d e : ℕ), 2 ≤ d →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
      [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M],
    ∀ F : M → Ambient e,
      IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F →
      NegativelyCurved (d := d) F →
    ∀ μ : Measure M, IsInducedVolume (d := d) F μ →
      0 < μ Set.univ → μ Set.univ < ⊤ →
    ∀ m : Measure M, IsProbabilityMeasure m →
      (∀ (p q : M → ℝ) (Ep Eq : ℝ),
        IsLaplaceEigenfunction (d := d) F p Ep → IsLaplaceEigenfunction (d := d) F q Eq →
        1 < Real.sqrt Eq → 1 < Real.sqrt Ep - Real.sqrt Eq → Real.sqrt Ep - Real.sqrt Eq < 2 →
        (∫ x, p x*q x ∂m) = 0) →
      m = (μ Set.univ)⁻¹ • μ

/-- The individual spectral estimate: mixed fourth-order coefficients against
two fixed eigenfunctions in this prescribed gap go to zero. No arbitrary
position observables or weak limit measures occur in this hypothesis. -/
def H2 : Prop :=
    ∀ (d e : ℕ), 2 ≤ d →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
      [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M],
    ∀ F : M → Ambient e,
      IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F →
      NegativelyCurved (d := d) F →
    ∀ μ : Measure M, IsInducedVolume (d := d) F μ →
      0 < μ Set.univ → μ Set.univ < ⊤ →
    ∀ (f : ℕ → M → ℝ) (energy : ℕ → ℝ),
      (∀ n, IsLaplaceEigenfunction (d := d) F (f n) (energy n)) →
      Tendsto energy atTop atTop →
      (∀ n, (∫ x, (f n x)^2 ∂((μ Set.univ)⁻¹ • μ)) = 1) →
    ∀ (p q : M → ℝ) (Ep Eq : ℝ),
      IsLaplaceEigenfunction (d := d) F p Ep → IsLaplaceEigenfunction (d := d) F q Eq →
      1 < Real.sqrt Eq → 1 < Real.sqrt Ep - Real.sqrt Eq → Real.sqrt Ep - Real.sqrt Eq < 2 →
      Tendsto (fun n => ∫ x, (p x*q x)*(f n x)^2 ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds 0)

theorem main : H1 → H2 → OMA.R_wp_quantum_unique_ergodicity_conjecture_R2.H1 := by
  intro determine gaps d e hd M _ _ _ _ _ _ _ _ _ F hF hneg μ hμ hpos hfin f E hf hE hn m hm hlim
  apply determine d e hd M F hF hneg μ hμ hpos hfin m hm
  intro p q Ep Eq hp hq hfloor hlo hhi
  exact tendsto_nhds_unique
    (hlim (fun x => p x*q x) (hp.1.continuous.mul hq.1.continuous))
    (gaps d e hd M F hF hneg μ hμ hpos hfin f E hf hE hn p q Ep Eq hp hq hfloor hlo hhi)

end
end OMA.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R2
