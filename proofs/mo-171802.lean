import OMAStatements.S_mo_171802

open OMA.S_mo_171802
open scoped BigOperators

open Filter Set Topology
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_171802.main := by
  intro X Y E _ _ _ _ _ _ _ _ _ _ A B T C hT hBAP
  classical
  subst T
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  let err (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < err n := by dsimp [err]; positivity
  choose R hfin hnorm hclose using fun n : ℕ =>
    hBAP ((Finset.range (n + 1)).image d) (err n) (he n)
  have hl (n : ℕ) : LipschitzWith C (R n) := by
    intro x y
    refine ((R n).lipschitz x y).trans ?_
    gcongr
    exact hnorm n
  have heq : Equicontinuous fun n (x : E) => R n x :=
    (LipschitzWith.uniformEquicontinuous _ C hl).equicontinuous
  have hclosed := heq.isClosed_setOfPred_tendsto (l := atTop) (f := id) continuous_id
  have hpoint (x : E) : Tendsto (fun n => R n x) atTop (𝓝 x) := by
    apply closure_minimal _ hclosed (hd x)
    rintro _ ⟨j, rfl⟩
    apply Metric.tendsto_nhds.2
    intro ε hε
    have herr : Tendsto err atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop j, herr.eventually (gt_mem_nhds hε)] with n hn hεn
    exact (hclose n (d j) (Finset.mem_image.mpr ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hn), rfl⟩)).trans hεn
  refine ⟨fun n => (B.comp (R n)).comp A, ?_, ?_⟩
  · intro n
    constructor
    · let := hfin n
      apply Module.rank_lt_aleph0_iff.1
      exact ((LinearMap.rank_comp_le_left A.toLinearMap _).trans
        (LinearMap.rank_comp_le_right (R n).toLinearMap B.toLinearMap)).trans_lt
        (Module.rank_lt_aleph0 ℝ (R n).toLinearMap.range)
    · apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
      gcongr
      apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
      gcongr
      exact hnorm n
  · intro x
    exact (B.continuous.tendsto _).comp (hpoint (A x))
