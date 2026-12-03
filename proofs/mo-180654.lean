import OMAStatements.S_mo_180654
import Mathlib

/-!
The topology on closed sets is induced by the injective map `membership` into the
Hausdorff space `X → Bool`, so it is Hausdorff. Each coordinate of `membership (s ⊓ t)`
(resp. `s ⊔ t`) is the boolean `and` (resp. `or`) of the coordinates of `membership s`
and `membership t`, a map out of the discrete `Bool × Bool`, hence continuous. For a
T1 space, complements of closed sets are all closed iff singletons are open, i.e. iff
the space is discrete.
-/

theorem OMA.solution : type_of% @OMA.S_mo_180654.main := by
  intro X _ _
  have hmem : ∀ (s : TopologicalSpace.Closeds X) (x : X),
      OMA.S_mo_180654.membership s x = true ↔ x ∈ (s : Set X) := by
    intro s x
    simp [OMA.S_mo_180654.membership]
  have h0 : Continuous (OMA.S_mo_180654.membership (X := X)) := continuous_induced_dom
  have hc : ∀ x : X, Continuous (fun s : TopologicalSpace.Closeds X =>
      OMA.S_mo_180654.membership s x) := fun x => (continuous_apply x).comp h0
  have hinj : Function.Injective (OMA.S_mo_180654.membership (X := X)) := by
    intro s t h
    apply TopologicalSpace.Closeds.ext
    ext x
    rw [← hmem s x, ← hmem t x, congrFun h x]
  refine ⟨T2Space.of_injective_continuous hinj h0, ?_, ?_, ?_⟩
  · apply continuous_induced_rng.mpr
    apply continuous_pi
    intro x
    show Continuous (fun st : TopologicalSpace.Closeds X × TopologicalSpace.Closeds X =>
      OMA.S_mo_180654.membership (st.1 ⊓ st.2) x)
    have heq : (fun st : TopologicalSpace.Closeds X × TopologicalSpace.Closeds X =>
        OMA.S_mo_180654.membership (st.1 ⊓ st.2) x) =
        (fun q : Bool × Bool => q.1 && q.2) ∘ (fun st =>
          (OMA.S_mo_180654.membership st.1 x, OMA.S_mo_180654.membership st.2 x)) := by
      funext st
      apply Bool.eq_iff_iff.mpr
      simp [hmem]
    rw [heq]
    exact continuous_of_discreteTopology.comp
      (((hc x).comp continuous_fst).prodMk ((hc x).comp continuous_snd))
  · apply continuous_induced_rng.mpr
    apply continuous_pi
    intro x
    show Continuous (fun st : TopologicalSpace.Closeds X × TopologicalSpace.Closeds X =>
      OMA.S_mo_180654.membership (st.1 ⊔ st.2) x)
    have heq : (fun st : TopologicalSpace.Closeds X × TopologicalSpace.Closeds X =>
        OMA.S_mo_180654.membership (st.1 ⊔ st.2) x) =
        (fun q : Bool × Bool => q.1 || q.2) ∘ (fun st =>
          (OMA.S_mo_180654.membership st.1 x, OMA.S_mo_180654.membership st.2 x)) := by
      funext st
      apply Bool.eq_iff_iff.mpr
      simp [hmem]
    rw [heq]
    exact continuous_of_discreteTopology.comp
      (((hc x).comp continuous_fst).prodMk ((hc x).comp continuous_snd))
  · intro _
    constructor
    · intro h
      rw [discreteTopology_iff_isOpen_singleton]
      intro x
      exact isClosed_compl_iff.mp (h ⟨{x}, isClosed_singleton⟩)
    · intro _ _
      exact isClosed_discrete _
