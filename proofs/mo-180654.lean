import OMAStatements.S_mo_180654

open OMA.S_mo_180654 TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_180654.main := by
  intro X _
  classical
  let : TopologicalSpace (Closeds X) := TopologicalSpace.induced membership inferInstance
  have hm : Continuous (membership (X := X)) := continuous_induced_dom
  have hinj : Function.Injective (membership (X := X)) := by
    intro s t h
    apply SetLike.coe_injective
    ext x
    have hx := congrFun h x
    simpa [membership] using hx
  have hcoord (x : X) : Continuous fun s : Closeds X => membership s x :=
    (continuous_apply x).comp hm
  refine ⟨(Topology.IsEmbedding.mk ⟨rfl⟩ hinj).t2Space, ?_, ?_, ?_⟩
  · apply continuous_induced_rng.mpr
    apply continuous_pi
    intro x
    have h : Continuous fun p : Bool × Bool => p.1 && p.2 := continuous_of_discreteTopology
    convert h.comp (((hcoord x).comp continuous_fst).prodMk ((hcoord x).comp continuous_snd)) using 1
    ext st
    simp [membership, Closeds.coe_inf]
  · apply continuous_induced_rng.mpr
    apply continuous_pi
    intro x
    have h : Continuous fun p : Bool × Bool => p.1 || p.2 := continuous_of_discreteTopology
    convert h.comp (((hcoord x).comp continuous_fst).prodMk ((hcoord x).comp continuous_snd)) using 1
    ext st
    simp [membership, Closeds.coe_sup]
  · intro hT1
    let : T1Space X := hT1
    constructor
    · intro h
      apply discreteTopology_iff_isOpen_singleton.mpr
      intro x
      exact isClosed_compl_iff.mp (h ⟨{x}, isClosed_singleton⟩)
    · intro h
      let : DiscreteTopology X := h
      exact fun _ => isClosed_discrete _
