import OMAStatements.S_mo_390972

open Filter Topology TopologicalSpace OMA.S_mo_390972

private noncomputable def falseSetEMetric {X : Type*} [MetricSpace X] :
    PseudoEMetricSpace C(X, Prop) :=
  PseudoEMetricSpace.ofEDist
    (fun f g => Metric.hausdorffEDist {x | ¬ f x} {x | ¬ g x})
    (fun _ => Metric.hausdorffEDist_self)
    (fun _ _ => Metric.hausdorffEDist_comm)
    (fun _ _ _ => Metric.hausdorffEDist_triangle)

private theorem falseSet_indicator {X : Type*} [MetricSpace X] (K : Compacts X) :
    {x | ¬ complementIndicator K x} = (K : Set X) := by
  ext x
  change (¬ x ∉ (K : Set X)) ↔ x ∈ (K : Set X)
  simp

/-- Extended Hausdorff distance between the false sets induces a topology on all maps. -/
theorem OMA.solution : type_of% @OMA.S_mo_390972.main := by
  intro X _
  let E := falseSetEMetric (X := X)
  refine ⟨E.toUniformSpace.toTopologicalSpace, fun K L => ?_⟩
  rw [@tendsto_iff_edist_tendsto_0 _ _ E]
  change Tendsto (fun n => Metric.hausdorffEDist
      {x | ¬ complementIndicator (K n) x} {x | ¬ complementIndicator L x}) atTop (𝓝 0) ↔ _
  simp only [falseSet_indicator]
