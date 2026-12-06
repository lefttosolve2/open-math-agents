import OMAStatements.S_mo_180654

namespace OMA.P_mo_180654

open OMA.S_mo_180654

private lemma membership_eq_true {X : Type*} [TopologicalSpace X]
    (s : TopologicalSpace.Closeds X) (x : X) :
    membership s x = true ↔ x ∈ (s : Set X) := by
  unfold membership
  simp

private lemma membership_injective {X : Type*} [TopologicalSpace X] :
    Function.Injective (membership (X := X)) := by
  intro s t hst
  ext x
  have hx := congrFun hst x
  rw [← membership_eq_true, ← membership_eq_true, hx]

private lemma continuous_bool_op {X : Type*} [TopologicalSpace X]
    (hτ : TopologicalSpace (TopologicalSpace.Closeds X))
    (heq : hτ = TopologicalSpace.induced (membership (X := X)) inferInstance)
    (op : TopologicalSpace.Closeds X → TopologicalSpace.Closeds X → TopologicalSpace.Closeds X)
    (bop : Bool → Bool → Bool)
    (hop : ∀ s t x, membership (op s t) x = bop (membership s x) (membership t x)) :
    @Continuous (TopologicalSpace.Closeds X × TopologicalSpace.Closeds X)
      (TopologicalSpace.Closeds X) (@instTopologicalSpaceProd _ _ hτ hτ) hτ
      (fun st => op st.1 st.2) := by
  subst heq
  let _ : TopologicalSpace (TopologicalSpace.Closeds X) :=
    TopologicalSpace.induced (membership (X := X)) inferInstance
  rw [continuous_induced_rng]
  refine continuous_pi fun x => ?_
  have hfun : (fun st : TopologicalSpace.Closeds X × TopologicalSpace.Closeds X =>
      membership (op st.1 st.2) x) =
      (fun p : Bool × Bool => bop p.1 p.2) ∘
        (fun st : TopologicalSpace.Closeds X × TopologicalSpace.Closeds X =>
          (membership st.1 x, membership st.2 x)) := by
    ext st
    exact hop st.1 st.2 x
  change Continuous (fun st : TopologicalSpace.Closeds X × TopologicalSpace.Closeds X =>
    membership (op st.1 st.2) x)
  rw [hfun]
  refine continuous_of_discreteTopology.comp (Continuous.prodMk ?_ ?_)
  · exact (continuous_apply x).comp
      ((continuous_induced_dom (f := membership (X := X))).comp continuous_fst)
  · exact (continuous_apply x).comp
      ((continuous_induced_dom (f := membership (X := X))).comp continuous_snd)

/-- Proves that the topology of pointwise convergence of membership indicators makes `Closeds X`
a Hausdorff topological lattice, and characterizes closedness of complements in `T₁` spaces as
discreteness. -/
theorem solution_main : type_of% @OMA.S_mo_180654.main := by
  intro X _
  dsimp only
  let τ := TopologicalSpace.induced (membership (X := X)) inferInstance
  let _ : TopologicalSpace (TopologicalSpace.Closeds X) := τ
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Topology.IsEmbedding.t2Space ⟨⟨rfl⟩, membership_injective⟩
  · refine continuous_bool_op τ rfl (· ⊓ ·) (· && ·) fun s t x => ?_
    rw [Bool.eq_iff_iff, Bool.and_eq_true, membership_eq_true, membership_eq_true,
      membership_eq_true]
    rfl
  · refine continuous_bool_op τ rfl (· ⊔ ·) (· || ·) fun s t x => ?_
    rw [Bool.eq_iff_iff, Bool.or_eq_true, membership_eq_true, membership_eq_true,
      membership_eq_true]
    rfl
  · intro hT1
    constructor
    · intro hcomp
      rw [discreteTopology_iff_isOpen_singleton]
      intro x
      have hcl : IsClosed ({x} : Set X)ᶜ :=
        hcomp ⟨{x}, isClosed_singleton⟩
      exact isClosed_compl_iff.mp hcl
    · intro _ s
      exact isClosed_discrete _

end OMA.P_mo_180654

theorem OMA.solution : type_of% @OMA.S_mo_180654.main :=
  OMA.P_mo_180654.solution_main
