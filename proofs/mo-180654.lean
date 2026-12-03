import OMAStatements.S_mo_180654

open OMA.S_mo_180654 Topology TopologicalSpace Set

theorem OMA.solution : type_of% @OMA.S_mo_180654.main := by
  classical
  intro X _
  dsimp only
  letI : TopologicalSpace (Closeds X) := TopologicalSpace.induced (membership (X := X)) inferInstance
  have hm : IsInducing (membership (X := X)) := ⟨rfl⟩
  have hi : IsEmbedding (membership (X := X)) := ⟨hm, by
    intro s t h
    ext x
    have he := congrFun h x
    simpa only [membership, decide_eq_decide] using he⟩
  have hcon (x : X) : Continuous (fun s : Closeds X => membership s x) :=
    (continuous_apply x).comp hm.continuous
  refine ⟨hi.t2Space, ?_, ?_,?_⟩
  · apply hm.continuous_iff.mpr
    apply continuous_pi
    intro x
    have he (s : Closeds X × Closeds X) :
        membership (s.1 ⊓ s.2) x = (membership s.1 x && membership s.2 x) := by
      simp [membership, Closeds.coe_inf]
    simp_rw [Function.comp_apply, he]
    exact (continuous_of_discreteTopology (f := fun b : Bool × Bool => b.1 && b.2)).comp
      (((hcon x).comp continuous_fst).prodMk ((hcon x).comp continuous_snd))
  · apply hm.continuous_iff.mpr
    apply continuous_pi
    intro x
    have he (s : Closeds X × Closeds X) :
        membership (s.1 ⊔ s.2) x = (membership s.1 x || membership s.2 x) := by
      simp [membership, Closeds.coe_sup]
    simp_rw [Function.comp_apply, he]
    exact (continuous_of_discreteTopology (f := fun b : Bool × Bool => b.1 || b.2)).comp
      (((hcon x).comp continuous_fst).prodMk ((hcon x).comp continuous_snd))
  · intro hT
    constructor
    · intro h
      rw [discreteTopology_iff_isOpen_singleton]
      intro x
      exact isClosed_compl_iff.mp (h ⟨{x}, isClosed_singleton⟩)
    · intro h
      letI := h
      intro s
      exact isClosed_discrete _
