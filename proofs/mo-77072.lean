import OMAStatements.S_mo_77072

open OMA.S_mo_77072

theorem OMA.solution : type_of% @OMA.S_mo_77072.main := by
  intro p _ n hn
  simp only
  rintro ⟨f, hf, hfZ⟩
  haveI : NeZero n := ⟨by omega⟩
  haveI : Nontrivial (Fin n → ℚ_[p]) := inferInstance
  haveI := Module.punctured_nhds_neBot ℚ_[p] (Fin n → ℚ_[p]) 0
  have hK : IsCompact (Metric.closedBall (0 : Fin n → ℚ_[p]) 1) := isCompact_closedBall _ _
  have hS : IsClosed (Metric.closedBall (0 : Fin n → ℚ_[p]) 1 \ {0}) := by
    rw [← hfZ]
    exact (hK.image_of_continuousOn hf).isClosed
  have h1 : (Metric.closedBall (0 : Fin n → ℚ_[p]) 1 \ {0})ᶜ ∈ nhds (0 : Fin n → ℚ_[p]) :=
    hS.isOpen_compl.mem_nhds (by simp)
  have h2 : Metric.closedBall (0 : Fin n → ℚ_[p]) 1 ∈ nhds (0 : Fin n → ℚ_[p]) :=
    Metric.closedBall_mem_nhds _ one_pos
  have h3 : ({0} : Set (Fin n → ℚ_[p])) ∈ nhds (0 : Fin n → ℚ_[p]) := by
    apply Filter.mem_of_superset (Filter.inter_mem h1 h2)
    intro x ⟨hx1, hx2⟩
    by_contra hx
    exact hx1 ⟨hx2, hx⟩
  apply not_isOpen_singleton (0 : Fin n → ℚ_[p])
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact h3
