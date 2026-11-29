import OMAStatements.S_mo_332191

namespace OMA.P332191

open scoped BoundedContinuousFunction

variable {X : Type} [MetricSpace X] [CompactSpace X]

noncomputable def mk (f : ℤ → X) : ℤ →ᵇ X :=
  BoundedContinuousFunction.mkOfDiscrete f (Metric.diam (Set.univ : Set X))
    (fun x y => Metric.dist_le_diam_of_mem isCompact_univ.isBounded trivial trivial)

lemma mk_apply (f : ℤ → X) (n : ℤ) : mk f n = f n := rfl

lemma cont_phi {ι : Type} [Fintype ι] (p : ℤ → ι) :
    Continuous (fun x : ι → X => mk (fun n => x (p n))) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul]
  apply (BoundedContinuousFunction.dist_le dist_nonneg).2
  intro n
  exact dist_le_pi_dist x y (p n)

lemma mem_comp [ConnectedSpace X] (x0 : X) (b : ℤ → X) (hb : (Set.range b).Finite) :
    mk b ∈ connectedComponent (mk (fun _ => x0)) := by
  haveI : Fintype (Set.range b) := hb.fintype
  let p : ℤ → Set.range b := fun n => ⟨b n, Set.mem_range_self n⟩
  have hc : Continuous (fun x : Set.range b → X => mk (fun n => x (p n))) := cont_phi p
  have hT : IsPreconnected (Set.range (fun x : Set.range b → X => mk (fun n => x (p n)))) :=
    (isConnected_range hc).isPreconnected
  have h1 : mk (fun _ => x0) ∈ Set.range (fun x : Set.range b → X => mk (fun n => x (p n))) :=
    ⟨fun _ => x0, rfl⟩
  have h2 : mk b ∈ Set.range (fun x : Set.range b → X => mk (fun n => x (p n))) :=
    ⟨fun s => s.1, rfl⟩
  exact hT.subset_connectedComponent h1 h2

lemma conn_of [ConnectedSpace X] : ConnectedSpace (ℤ →ᵇ X) := by
  obtain ⟨x0⟩ := (inferInstance : Nonempty X)
  haveI : Nonempty (ℤ →ᵇ X) := ⟨mk (fun _ => x0)⟩
  have hcl : ∀ a : ℤ →ᵇ X, a ∈ connectedComponent (mk (fun _ => x0)) := by
    intro a
    have hmem : a ∈ closure (connectedComponent (mk (fun _ => x0))) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) (half_pos hε)
      have : ∀ n : ℤ, ∃ s ∈ t, dist (a n) s < ε / 2 := by
        intro n
        have := hcov (Set.mem_univ (a n))
        simp only [Set.mem_iUnion, Metric.mem_ball] at this
        obtain ⟨s, hs, hd⟩ := this
        exact ⟨s, hs, hd⟩
      choose s hs hd using this
      refine ⟨mk s, mem_comp x0 s (ht.subset ?_), ?_⟩
      · rintro _ ⟨n, rfl⟩
        exact hs n
      · rw [dist_comm]
        have : dist (mk s) a ≤ ε / 2 := by
          apply (BoundedContinuousFunction.dist_le (half_pos hε).le).2
          intro n
          rw [mk_apply, dist_comm]
          exact (hd n).le
        linarith
    rwa [isClosed_connectedComponent.closure_eq] at hmem
  have : connectedComponent (mk (fun _ => x0)) = Set.univ :=
    Set.eq_univ_of_forall hcl
  exact connectedSpace_iff_connectedComponent.2 ⟨_, this⟩

end OMA.P332191

open scoped BoundedContinuousFunction in
theorem OMA.solution : type_of% @OMA.S_mo_332191.main := by
  intro X _ _
  constructor
  · intro h
    haveI : Nonempty X := by
      obtain ⟨f⟩ := (inferInstance : Nonempty (ℤ →ᵇ X))
      exact ⟨f 0⟩
    have hs : Function.Surjective (fun f : ℤ →ᵇ X => f 0) :=
      fun x => ⟨OMA.P332191.mk (fun _ => x), rfl⟩
    exact (hs.connectedSpace (by fun_prop))
  · intro h
    exact OMA.P332191.conn_of
