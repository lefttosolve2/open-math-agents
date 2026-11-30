import OMAStatements.S_arxiv_2408_01461

open Set Filter Topology

private theorem closed_eval_range (X : Type) [TopologicalSpace X] [LindelofSpace X] :
    IsClosed (range (fun (x : X) (f : C(X, ℕ)) => f x)) := by
  let e (x : X) (f : C(X, ℕ)) := f x
  change IsClosed (range e)
  apply closure_subset_iff_isClosed.mp
  intro p hp
  by_contra h
  let U (f : C(X, ℕ)) : Set X := {x | f x ≠ p f}
  have hU (f : C(X, ℕ)) : IsOpen (U f) := isOpen_ne_fun f.continuous continuous_const
  have hcover : (univ : Set X) ⊆ ⋃ f, U f := by
    intro x _
    by_contra hx
    apply h
    refine ⟨x, funext fun f => ?_⟩
    have hnot : x ∉ U f := fun hf => hx (mem_iUnion.mpr ⟨f, hf⟩)
    exact not_not.mp hnot
  obtain ⟨g, hg⟩ := isLindelof_univ.indexed_countable_subcover U hU hcover
  have hex (x : X) : ∃ n, g n x ≠ p (g n) := mem_iUnion.mp (hg (mem_univ x))
  let k (x : X) := Nat.find (hex x)
  have hk : Continuous k := by
    rw [continuous_discrete_rng]
    intro n
    have hfiber : k ⁻¹' {n} =
        U (g n) ∩ ⋂ j : Fin n, (g j : X → ℕ) ⁻¹' {p (g j)} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, k, U,
        mem_setOf_eq, Nat.find_eq_iff, not_not, Fin.forall_iff]
    rw [hfiber]
    exact (hU _).inter (isOpen_iInter_of_finite fun j =>
      (isOpen_discrete _).preimage (g j).continuous)
  let f : C(X, ℕ) := ⟨k, hk⟩
  let n := p f
  let V : Set (C(X, ℕ) → ℕ) :=
    ((fun q => q f) ⁻¹' {n}) ∩ ((fun q => q (g n)) ⁻¹' {p (g n)})
  have hvo : IsOpen V := ((isOpen_discrete _).preimage (continuous_apply f)).inter
    ((isOpen_discrete _).preimage (continuous_apply (g n)))
  obtain ⟨_, ⟨hv₁, hv₂⟩, ⟨x, rfl⟩⟩ := mem_closure_iff.mp hp V hvo ⟨rfl, rfl⟩
  have heq : k x = n := hv₁
  have hmatch : g n x = p (g n) := hv₂
  have hmis := Nat.find_spec (hex x)
  change g (k x) x ≠ p (g (k x)) at hmis
  exact hmis (by rwa [heq])

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_01461.main := by
  intro X _ _ _ hB
  classical
  let e (x : X) (f : C(X, ℕ)) := f x
  have he : Continuous e := continuous_pi fun f => f.continuous
  have hi : IsInducing e := by
    apply isInducing_iff_nhds.mpr
    intro x
    refine le_antisymm (he.continuousAt.le_comap) ?_
    intro U hU
    obtain ⟨s, hs, hx, hsub⟩ := hB.mem_nhds_iff.mp hU
    let f : C(X, ℕ) := ⟨s.indicator (fun _ => 1), hs.continuous_indicator continuous_const⟩
    have hpre : e ⁻¹' ((fun q : C(X, ℕ) → ℕ => q f) ⁻¹' {1}) = s := by
      ext y
      by_cases hy : y ∈ s <;> simp [e, f, hy]
    have ho : IsOpen ((fun q : C(X, ℕ) → ℕ => q f) ⁻¹' {1}) :=
      (isOpen_discrete _).preimage (continuous_apply f)
    apply mem_of_superset (preimage_mem_comap (ho.mem_nhds ?_))
    · rwa [hpre]
    · simpa [e, f, hx]
  exact ⟨isEmbedding_iff_isInducing.mpr hi, closed_eval_range X⟩
