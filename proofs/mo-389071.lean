import OMAStatements.S_mo_389071

theorem OMA.solution : type_of% @OMA.S_mo_389071.main := by
  intro m a b v hv
  have hU : IsOpen (⋂ i ∈ {i | inner ℝ (a i) v < b i},
      {x : EuclideanSpace ℝ (Fin 3) | inner ℝ (a i) x < b i}) :=
    Set.Finite.isOpen_biInter (Set.toFinite _)
      (fun i _ => isOpen_lt (by fun_prop) continuous_const)
  have hvU : v ∈ ⋂ i ∈ {i | inner ℝ (a i) v < b i},
      {x : EuclideanSpace ℝ (Fin 3) | inner ℝ (a i) x < b i} := by
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact fun i hi => hi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU v hvU
  refine ⟨ε, hε, fun r _ hrε => ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Metric.mem_sphere]
  constructor
  · rintro ⟨hx, hd⟩
    refine ⟨hd, fun i hi => ?_⟩
    rw [inner_sub_right]
    linarith [hx i]
  · rintro ⟨hd, hx⟩
    refine ⟨fun i => ?_, hd⟩
    have hxU : x ∈ Metric.ball v ε := by
      rw [Metric.mem_ball, hd]; exact hrε
    by_cases hi : inner ℝ (a i) v = b i
    · have := hx i hi
      rw [inner_sub_right] at this
      linarith
    · have hlt : inner ℝ (a i) v < b i := lt_of_le_of_ne (hv i) hi
      have := hball hxU
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at this
      exact (this i hlt).le
