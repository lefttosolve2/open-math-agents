import OMAStatements.S_mo_268857

open Set OMA.S_mo_268857

namespace OMA.X_mo_268857

private theorem exponential (X : Type*) [TopologicalSpace X] [IrreducibleSpace X] :
    HausdorffExponentials X := by
  intro Y _ _
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  refine ⟨⟨Prod.fst,continuous_fst⟩,?_⟩
  intro Z _ f
  let g : C(Z,Y) := ⟨fun z => f (z,x₀),f.continuous.comp (continuous_id.prodMk continuous_const)⟩
  refine ⟨g,?_,?_⟩
  · intro z x
    let h : X → Y := fun x => f (z,x)
    have hc : Continuous h := f.continuous.comp (continuous_const.prodMk continuous_id)
    have hs := (PreirreducibleSpace.isPreirreducible_univ (X := X)).image h hc.continuousOn
    exact hs.subsingleton (mem_image_of_mem h (mem_univ x₀)) (mem_image_of_mem h (mem_univ x))
  · intro g' he
    ext z
    exact he z x₀

end OMA.X_mo_268857

open OMA.X_mo_268857 in
theorem OMA.solution : type_of% @OMA.S_mo_268857.main := by
  constructor
  · intros
    apply exponential
  letI : TopologicalSpace ℝ := cocountable ℝ
  letI : IrreducibleSpace ℝ :=
    { toNonempty := inferInstance
      isPreirreducible_univ := by
        intro U V hU hV hnu hnv
        have hu : Uᶜ.Countable := hU.resolve_left (fun h => by simpa [h] using hnu)
        have hv : Vᶜ.Countable := hV.resolve_left (fun h => by simpa [h] using hnv)
        have hn : (U∩V).Nonempty := by
          by_contra! hn
          have h := hu.union hv
          rw [← compl_inter,hn,compl_empty] at h
          exact Set.not_countable_univ h
        simpa using hn }
  refine ⟨exponential ℝ,?_⟩
  intro hc
  obtain ⟨V,hV,hv,hfinite⟩ := hc univ isOpen_univ 0 (mem_univ _)
  have hVc := hV.resolve_left (fun h => by simpa [h] using hv)
  have hVi : V.Infinite := by
    intro hVf
    have h := hVf.countable.union hVc
    rw [union_compl_self] at h
    exact Set.not_countable_univ h
  let a := hVi.natEmbedding V
  let W (n : ℕ) := (Subtype.val '' (a '' Ici n))ᶜ
  have hdir : Directed (· ⊆ ·) W := by
    intro i j
    refine ⟨max i j, ?_,?_⟩
    · exact compl_subset_compl.mpr (image_mono (image_mono (Ici_subset_Ici.mpr (le_max_left ..))))
    · exact compl_subset_compl.mpr (image_mono (image_mono (Ici_subset_Ici.mpr (le_max_right ..))))
  have hopen (n : ℕ) : IsOpen (W n) := by
    right
    simpa [W] using ((to_countable (Ici n)).image a).image Subtype.val
  have hcov : (univ : Set ℝ) ⊆ ⋃ n, W n := by
    intro x _
    by_cases he : ∃ k, (a k).val=x
    · obtain ⟨k,rfl⟩ := he
      refine mem_iUnion.mpr ⟨k+1,?_⟩
      rintro ⟨y,⟨j,hj,rfl⟩,hj'⟩
      have h : j=k := a.injective (Subtype.ext hj')
      subst j
      exact (Nat.not_succ_le_self k) hj
    · refine mem_iUnion.mpr ⟨0,?_⟩
      rintro ⟨y,⟨j,_,rfl⟩,hj⟩
      exact he ⟨j,hj⟩
  obtain ⟨n,hn⟩ := hfinite ℕ W hdir hopen hcov
  exact hn (a n).property ⟨a n,⟨n,show n ∈ Ici n by simp,rfl⟩,rfl⟩
