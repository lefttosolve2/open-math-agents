import OMAStatements.S_mo_430630

-- Credit: @para1lel

namespace OMA.R_mo_430630_R2

open CategoryTheory Topology

private theorem continuous_inv_of_bounded_exponent {G : Type} [Group G]
    [TopologicalSpace G] [ContinuousMul G] (n : ℕ) (h : ∀ x : G, x ^ (n + 1) = 1) :
    Continuous (fun x : G => x⁻¹) := by
  convert (continuous_id.pow n : Continuous (fun x : G => x ^ n)) using 1
  funext x
  calc
    x⁻¹ = x⁻¹ * x ^ (n + 1) := by rw [h x, mul_one]
    _ = x ^ n := by rw [pow_succ', ← mul_assoc, inv_mul_cancel, one_mul]

private theorem group_topology_of_infinite_residually_finite (G : Type) [Group G]
    [Infinite G] [Group.ResiduallyFinite G] :
    ∃ t : TopologicalSpace G, @T2Space G t ∧ @IsTopologicalGroup G t _ ∧
      ¬ @DiscreteTopology G t := by
  let A := GrpCat.of G
  let K := ProfiniteGrp.ProfiniteCompletion.completion A
  let f : G →* K := (ProfiniteGrp.ProfiniteCompletion.eta A).hom
  have hinj : Function.Injective f :=
    (ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite A).mpr
      (inferInstanceAs (Group.ResiduallyFinite G))
  let t : TopologicalSpace G := TopologicalSpace.induced f inferInstance
  have hEmb : IsEmbedding f := hinj.isEmbedding_induced
  refine ⟨t, hEmb.t2Space, hEmb.isInducing.topologicalGroup f, ?_⟩
  intro hDiscrete
  let : DiscreteTopology G := hDiscrete
  let : DiscreteTopology f.range := hEmb.toHomeomorph.discreteTopology
  have hclosed : IsClosed (f.range : Set K) := Subgroup.isClosed_of_discrete
  have hdense : DenseRange f := ProfiniteGrp.ProfiniteCompletion.denseRange A
  have hsurj : Function.Surjective f := Set.range_eq_univ.mp (by
    rw [← MonoidHom.coe_range, ← hclosed.closure_eq]
    exact hdense.closure_range)
  let : DiscreteTopology K := (hEmb.toHomeomorphOfSurjective hsurj).discreteTopology
  let : Finite K := finite_of_compact_of_discrete
  exact not_finite_iff_infinite.mpr ‹Infinite G› (Finite.of_injective f hinj)

/-- The remaining periodic case has unbounded exponent and nontrivial finite residual. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], ¬ Group.ResiduallyFinite G →
    (∀ x : G, ∃ n : ℕ, x ^ (n + 1) = 1) → (∀ n : ℕ, ∃ x : G, x ^ (n + 1) ≠ 1) →
    (∃ t : TopologicalSpace G, @T2Space G t ∧ @ContinuousMul G t _ ∧ ¬ @DiscreteTopology G t) →
    ∃ t : TopologicalSpace G, @T2Space G t ∧ @IsTopologicalGroup G t _ ∧ ¬ @DiscreteTopology G t

/-- The remaining nonperiodic case has an infinite-order element and nontrivial finite residual. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], ¬ Group.ResiduallyFinite G → (∃ x : G, ∀ n : ℕ, x ^ (n + 1) ≠ 1) →
    (∃ t : TopologicalSpace G, @T2Space G t ∧ @ContinuousMul G t _ ∧ ¬ @DiscreteTopology G t) →
    ∃ t : TopologicalSpace G, @T2Space G t ∧ @IsTopologicalGroup G t _ ∧ ¬ @DiscreteTopology G t

theorem main : H1 → H2 → type_of% @OMA.S_mo_430630.main := by
  intro hPeriodic hNonperiodic G _ hTS
  classical
  rcases hTS with ⟨t, hHausdorff, hMul, hNondiscrete⟩
  let : TopologicalSpace G := t
  let : T2Space G := hHausdorff
  let : ContinuousMul G := hMul
  have : Infinite G := not_finite_iff_infinite.mp (fun hFin => by
    let : Finite G := hFin
    exact hNondiscrete inferInstance)
  by_cases hRF : Group.ResiduallyFinite G
  · let : Group.ResiduallyFinite G := hRF
    exact group_topology_of_infinite_residually_finite G
  by_cases hBounded : ∃ n : ℕ, ∀ x : G, x ^ (n + 1) = 1
  · obtain ⟨n, hn⟩ := hBounded
    have hGroup : IsTopologicalGroup G :=
      { toContinuousMul := hMul
        toContinuousInv := ⟨continuous_inv_of_bounded_exponent n hn⟩ }
    exact ⟨t, hHausdorff, hGroup, hNondiscrete⟩
  · by_cases hTorsion : ∀ x : G, ∃ n : ℕ, x ^ (n + 1) = 1
    · push Not at hBounded
      exact hPeriodic G hRF hTorsion hBounded ⟨t, hHausdorff, hMul, hNondiscrete⟩
    · push Not at hTorsion
      exact hNonperiodic G hRF hTorsion ⟨t, hHausdorff, hMul, hNondiscrete⟩

end OMA.R_mo_430630_R2
