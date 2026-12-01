import OMAStatements.S_wp_for_which_dimensions_of_sphere_differential_poincare_conjecture_is_true

open OMA.S_wp_for_which_dimensions_of_sphere_differential_poincare_conjecture_is_true

private theorem discreteEndpoints {X : Type} [TopologicalSpace X] [DiscreteTopology X] {a b : X} (p : Path a b) : a = b := by
  have h := (isPreconnected_univ.image p p.continuous.continuousOn).subsingleton
  exact h (by simp) (by simp)

private theorem zero_case : DifferentialPoincareConjecture 0 := by
  intro M t c m e
  letI : DiscreteTopology M := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) M
  letI : DiscreteTopology (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0+1))) 1) := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) _
  refine ⟨⟨⟨e.toFun, e.invFun, ?_, ?_⟩, contMDiff_of_discreteTopology, contMDiff_of_discreteTopology⟩⟩
  · intro x
    exact discreteEndpoints (e.left_inv.some.evalAt x)
  · intro x
    exact discreteEndpoints (e.right_inv.some.evalAt x)

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_for_which_dimensions_of_sphere_differential_poincare_conjecture_is_true.main) := by
  intro h
  have hz : 0 ∈ {n : ℕ | DifferentialPoincareConjecture n} := zero_case
  rcases h with h | h <;> rw [h] at hz <;> norm_num at hz
