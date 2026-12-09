import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

/-!
# Galois descent for profinite groups acting on local fields

Source: https://mathoverflow.net/questions/321792

Suppose that a profinite group `G` acts faithfully and continuously (by ring automorphisms) on a
complete discrete valuation ring `R` with finite residue field `R / 𝔪`, equipped with its `𝔪`-adic
(profinite) topology, so that the action extends to a continuous action on the fraction field
`K = Frac(R)`. The question asks whether the category of finite-dimensional `K`-vector spaces
equipped with a compatible continuous (semilinear) `G`-action is necessarily semisimple.
-/

namespace OMA.S_mo_321792

/-- For every profinite group `G` acting faithfully and continuously by ring automorphisms on a
complete discrete valuation ring `R` with finite residue field (equipped with its maximal-ideal
adic topology), with the induced continuous action on its fraction field `K`, the category of
finite-dimensional `K`-vector spaces with compatible continuous `G`-action is semisimple: every
`G`-stable `K`-subspace of such a representation `V` admits a `G`-stable `K`-linear complement. -/
theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      (R : Type) [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R]
      [MulSemiringAction G R] [ContinuousSMul G R] [FaithfulSMul G R]
      (_ : IsDiscreteValuationRing R),
      Finite (IsLocalRing.ResidueField R) →
      IsAdic (IsLocalRing.maximalIdeal R) →
      IsAdicComplete (IsLocalRing.maximalIdeal R) R →
      ∀ (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
        [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
        [MulSemiringAction G K] [ContinuousSMul G K],
        Topology.IsOpenEmbedding (algebraMap R K) →
        (∀ (g : G) (r : R), g • algebraMap R K r = algebraMap R K (g • r)) →
        ∀ (V : Type) [AddCommGroup V] [Module K V] [Module.Finite K V]
          [TopologicalSpace V] [IsModuleTopology K V]
          [DistribMulAction G V] [ContinuousSMul G V],
          (∀ (g : G) (c : K) (v : V), g • (c • v) = (g • c) • (g • v)) →
          ∀ W : Submodule K V,
            (∀ (g : G), ∀ w ∈ W, g • w ∈ W) →
            ∃ W' : Submodule K V,
              (∀ (g : G), ∀ w ∈ W', g • w ∈ W') ∧ IsCompl W W' := by
  sorry

end OMA.S_mo_321792
