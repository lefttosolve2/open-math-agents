import OMAStatements.S_mo_344840

open OMA.S_mo_344840
open scoped BigOperators

open Filter Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_344840.main := by
  intro D _ samples f interp hmono hd hf he hsample K hK
  let converges : Set D := {x | Tendsto (fun n => interp n x) atTop (𝓝 (f x))}
  have hclosed : IsClosed converges := he.isClosed_setOfPred_tendsto hf
  have hsub : (⋃ n, (samples n : Set D)) ⊆ converges := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    have hev : Filter.EventuallyEq atTop (fun m => interp m x) (fun _ => f x) := by
      filter_upwards [eventually_ge_atTop n] with m hm
      exact hsample m x (hmono hm hn)
    exact tendsto_const_nhds.congr' hev.symm
  have hall : ∀ x, x ∈ converges := by
    intro x
    exact closure_minimal hsub hclosed (hd x)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hre : Equicontinuous (fun n (x : K) => interp n x) :=
    (equicontinuous_restrict_iff interp).2 (he.equicontinuousOn K)
  apply tendstoUniformlyOn_iff_restrict.2
  apply UniformFun.tendsto_iff_tendstoUniformly.mp
  exact (hre.tendsto_uniformFun_iff_pi _ _).2 (tendsto_pi_nhds.mpr fun x => hall x)
