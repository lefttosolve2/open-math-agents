import OMAStatements.S_mo_410547

-- Reduction mo-410547.R1 of Exact condition for smooth homogeneous to imply Riemannian homogeneous for compact manifolds
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_410547_R1

open scoped Manifold ContDiff
open OMA.S_mo_410547

/-- The topology and action step: find a compact transitive Lie group action on the
manifold. This group can differ from the one witnessing smooth homogeneity. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [CompactSpace M] (p : M),
    SmoothHomogeneous n M → Finite ↥(commutator (FundamentalGroup M p)) →
    ∃ (d : ℕ) (G : Type) (group : Group G) (topology : TopologicalSpace G),
      letI := group
      letI := topology
      ∃ (_ : T2Space G) (_ : SecondCountableTopology G)
        (charts : ChartedSpace (EuclideanSpace ℝ (Fin d)) G),
        letI := charts
        ∃ (_ : LieGroup (𝓡 d) ∞ G) (_ : CompactSpace G) (action : MulAction G M),
          letI := action
          ContMDiffSMul (𝓡 d) (𝓡 n) ∞ G M ∧ MulAction.IsPretransitive G M

/-- The averaging step: an arbitrary smooth action of a compact Lie group preserves a
smooth Riemannian metric. Averaging a background metric uses neither transitivity nor
the fundamental group of the manifold. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (M G : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G] [CompactSpace G]
    [MulAction G M] [ContMDiffSMul (𝓡 d) (𝓡 n) ∞ G M],
    ∃ metric : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) (M := M)),
      ∀ (g : G) (z : M) (u v : TangentSpace (𝓡 n) z),
        metric.inner (g • z) (mfderiv (𝓡 n) (𝓡 n) (fun w : M => g • w) z u)
          (mfderiv (𝓡 n) (𝓡 n) (fun w : M => g • w) z v) = metric.inner z u v

theorem main : H1 → H2 → type_of% @OMA.S_mo_410547.main := by
  intro hcompact hmetric n M _ _ _ _ _ _ p hsmooth hcomm
  obtain ⟨d, G, group, topology, hT2, hSecond, charts, hLie, hCompact, action,
    hAction, hTrans⟩ := hcompact n M p hsmooth hcomm
  letI := group
  letI := topology
  letI := hT2
  letI := hSecond
  letI := charts
  letI := hLie
  letI := hCompact
  letI := action
  letI := hAction
  obtain ⟨metric, hinv⟩ := hmetric n d M G
  refine ⟨metric, ?_⟩
  intro x y
  obtain ⟨g, hg⟩ := hTrans.exists_smul_eq x y
  have hs (a : G) : ContMDiff (𝓡 n) (𝓡 n) ∞ (fun z : M => a • z) := by
    have ha : ContMDiff (𝓡 n) (𝓡 d) ∞ (fun _ : M => a) := contMDiff_const
    exact ha.smul contMDiff_id
  let f : Diffeomorph (𝓡 n) (𝓡 n) M M ∞ :=
    { toEquiv :=
        { toFun := fun z => g • z
          invFun := fun z => g⁻¹ • z
          left_inv := inv_smul_smul g
          right_inv := smul_inv_smul g }
      contMDiff_toFun := hs g
      contMDiff_invFun := hs g⁻¹ }
  exact ⟨f, hg, hinv g⟩

end OMA.R_mo_410547_R1
