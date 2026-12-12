import OMAStatements.S_mo_485585

-- Reduction mo-485585.R1 of Dissipation of the heat kernel on a Riemannian manifolds
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_485585_R1

open Bundle MeasureTheory Set OMA.S_mo_485585
open scoped ContDiff Manifold

/-- The heat-kernel composition law, integrated over a ball whose center and pole
    may differ. The mixed integral averages the time-`s` ball masses with the
    distribution of the time-`t` point started at `a`. -/
def H1 : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (M : Type) [MetricSpace M] [CompleteSpace M]
    [SecondCountableTopology M] [ConnectedSpace M] [ChartedSpace (Space d) M]
    [IsManifold (𝓘(ℝ, Space d)) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ, Space d)) x)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, Space d)) ∞ (Space d)
      (fun x : M => TangentSpace (𝓘(ℝ, Space d)) x)]
    [IsRiemannianManifold (𝓘(ℝ, Space d)) M] [MeasurableSpace M] [BorelSpace M],
    ¬ IsCompact (univ : Set M) → boundedGeometry (d := d) (M := M) →
    ∀ p : ℝ → M → M → ℝ, isHeatKernel (d := d) p →
      ∀ (a y : M) (r s t : ℝ), 0 < s → 0 < t →
        let μ := volumeMeasure (d := d) (M := M)
        let mass := fun (u : ℝ) (z : M) => ∫ x in Metric.ball y r, p u z x ∂μ
        Integrable (fun z => p t a z * mass s z) μ ∧
          mass (s + t) a = ∫ z, p t a z * mass s z ∂μ

/-- For every center and every sufficiently large ball, the center maximizes the
    ball's heat mass among all initial poles at each positive time. -/
def H2 : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (M : Type) [MetricSpace M] [CompleteSpace M]
    [SecondCountableTopology M] [ConnectedSpace M] [ChartedSpace (Space d) M]
    [IsManifold (𝓘(ℝ, Space d)) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ, Space d)) x)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, Space d)) ∞ (Space d)
      (fun x : M => TangentSpace (𝓘(ℝ, Space d)) x)]
    [IsRiemannianManifold (𝓘(ℝ, Space d)) M] [MeasurableSpace M] [BorelSpace M],
    ¬ IsCompact (univ : Set M) → boundedGeometry (d := d) (M := M) →
    ∀ p : ℝ → M → M → ℝ, isHeatKernel (d := d) p → ∀ y : M,
      ∃ R : ℝ, 0 < R ∧ ∀ r ≥ R, ∀ s > 0, ∀ z : M,
        let μ := volumeMeasure (d := d) (M := M)
        (∫ x in Metric.ball y r, p s z x ∂μ) ≤ ∫ x in Metric.ball y r, p s y x ∂μ

theorem main : H1 → H2 → type_of% @OMA.S_mo_485585.main := by
  intro hcompose hmax d hd M _ _ _ _ _ _ _ _ _ _ _ hnoncompact hgeometry p hp y
  obtain ⟨R, hR, hmass⟩ := hmax d hd M hnoncompact hgeometry p hp y
  refine ⟨R, hR, ?_⟩
  intro r hr s hs t ht hst
  have hs0 : 0 < s := hs
  rcases eq_or_lt_of_le hst with hst | hst
  · subst t
    exact le_rfl
  let μ := volumeMeasure (d := d) (M := M)
  let mass := fun (u : ℝ) (z : M) => ∫ x in Metric.ball y r, p u z x ∂μ
  change mass t y ≤ mass s y
  have hdt : 0 < t - s := sub_pos.mpr hst
  obtain ⟨hmix, hcomp⟩ := hcompose d hd M hnoncompact hgeometry p hp y y r s (t - s) hs0 hdt
  change Integrable (fun z => p (t - s) y z * mass s z) μ at hmix
  change mass (s + (t - s)) y = ∫ z, p (t - s) y z * mass s z ∂μ at hcomp
  have htime : s + (t - s) = t := by ring
  rw [htime] at hcomp
  obtain ⟨_, hpos, hint, hone⟩ := hp.1 (t - s) hdt y
  calc
    mass t y = ∫ z, p (t - s) y z * mass s z ∂μ := hcomp
    _ ≤ ∫ z, p (t - s) y z * mass s y ∂μ :=
      integral_mono hmix (hint.mul_const _) fun z =>
        mul_le_mul_of_nonneg_left (hmass r hr s hs0 z) (hpos z)
    _ = mass s y := by rw [integral_mul_const, hone, one_mul]

end OMA.R_mo_485585_R1
