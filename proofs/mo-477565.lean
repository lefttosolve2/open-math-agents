import OMAStatements.S_mo_477565
open MeasureTheory Set Filter
open scoped Topology ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_477565.main := by
  intro I M E _ _ _ _ _ _ _ _ μ ν U φ g f S q op chart meas jac mem support rep
  let a := fun i => (U i).indicator (g i ∘ φ i)
  constructor
  · intro euclidean
    have piece (i) : MemLp (a i) q μ := by
      obtain ⟨c,hc,le⟩ := jac i
      apply (memLp_indicator_iff_restrict (op i).measurableSet).mpr
      exact ((euclidean _ (mem i)).of_measure_le_smul hc le).comp_of_map (meas i)
    exact (memLp_finsetSum Finset.univ (fun i _ => piece i)).ae_eq rep.symm
  · intro euclidean
    have piece (i) : Continuous (a i) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases h : x ∈ U i
      · have hh : ContinuousAt (g i ∘ φ i) x :=
          (euclidean _ (mem i)).continuousAt.comp
            ((chart i).continuousAt ((op i).mem_nhds h))
        apply hh.congr_of_eventuallyEq
        filter_upwards [(op i).mem_nhds h] with y hy
        exact indicator_of_mem hy _
      · exact continuousAt_const.congr_of_eventuallyEq (support i x h)
    have c : Continuous (fun x => ∑ i, a i x) := continuous_finsetSum _ (fun i _ => piece i)
    exact ⟨⟨_,c,rep⟩,(c.memLp_top_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) μ).ae_eq rep.symm⟩
