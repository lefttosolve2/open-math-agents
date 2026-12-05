import OMAStatements.S_mo_268857

-- Problem: mo-268857
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.aux268857 (X : Type*) [TopologicalSpace X] [IrreducibleSpace X] :
    OMA.S_mo_268857.HausdorffExponentials X := by
  intro Y _ _
  obtain ⟨x0⟩ := (inferInstance : Nonempty X)
  refine ⟨⟨Prod.fst, continuous_fst⟩, ?_⟩
  intro Z _ f
  have hconst : ∀ (z : Z) (x : X), f (z, x) = f (z, x0) := by
    intro z x
    have hcont : Continuous (fun x : X => f (z, x)) := by fun_prop
    have hpre : IsPreirreducible ((fun x : X => f (z, x)) '' Set.univ) :=
      (PreirreducibleSpace.isPreirreducible_univ).image _ hcont.continuousOn
    rw [isPreirreducible_iff_subsingleton] at hpre
    exact hpre ⟨x, trivial, rfl⟩ ⟨x0, trivial, rfl⟩
  refine ⟨⟨fun z => f (z, x0), by fun_prop⟩, ?_, ?_⟩
  · intro z x
    exact (hconst z x).symm
  · intro g hg
    ext z
    exact hg z x0

theorem OMA.irr268857 : @IrreducibleSpace ℝ (OMA.S_mo_268857.cocountable ℝ) := by
  refine @IrreducibleSpace.mk ℝ (OMA.S_mo_268857.cocountable ℝ)
    (@PreirreducibleSpace.mk ℝ (OMA.S_mo_268857.cocountable ℝ) ?_) inferInstance
  intro u v hu hv hnu hnv
  have hu' : u = ∅ ∨ uᶜ.Countable := hu
  have hv' : v = ∅ ∨ vᶜ.Countable := hv
  obtain ⟨x, _, hxu⟩ := hnu
  obtain ⟨y, _, hyv⟩ := hnv
  have hcu : uᶜ.Countable := by
    rcases hu' with h1 | h1
    · rw [h1] at hxu
      exact absurd hxu (Set.notMem_empty _)
    · exact h1
  have hcv : vᶜ.Countable := by
    rcases hv' with h1 | h1
    · rw [h1] at hyv
      exact absurd hyv (Set.notMem_empty _)
    · exact h1
  by_contra hne
  rw [Set.univ_inter, Set.not_nonempty_iff_eq_empty] at hne
  have huniv : (Set.univ : Set ℝ) = uᶜ ∪ vᶜ := by
    rw [← Set.compl_inter, hne, Set.compl_empty]
  exact Cardinal.not_countable_real (huniv ▸ hcu.union hcv)

theorem OMA.ncc268857 :
    ¬ @OMA.S_mo_268857.CoreCompact ℝ (OMA.S_mo_268857.cocountable ℝ) := by
  intro h
  have hopen : ∀ s : Set ℝ, (s = ∅ ∨ sᶜ.Countable) →
      @IsOpen ℝ (OMA.S_mo_268857.cocountable ℝ) s := fun s hs => hs
  obtain ⟨V, hV, h0V, hVW⟩ := h Set.univ (hopen _ (Or.inr (by simp))) 0 (Set.mem_univ _)
  have hV' : V = ∅ ∨ Vᶜ.Countable := hV
  have hVc : Vᶜ.Countable := by
    rcases hV' with h1 | h1
    · rw [h1] at h0V
      exact absurd h0V (Set.notMem_empty _)
    · exact h1
  have hVinf : V.Infinite := by
    intro hfin
    have h1 : (Set.univ : Set ℝ).Countable := by
      rw [← Set.union_compl_self V]
      exact hfin.countable.union hVc
    exact Cardinal.not_countable_real h1
  have hdir : Directed (· ⊆ ·)
      (fun n : ℕ => ((fun k => ((hVinf.natEmbedding V) k : ℝ)) '' Set.Ici n)ᶜ) := by
    intro n m
    refine ⟨max n m, ?_, ?_⟩
    · exact Set.compl_subset_compl.mpr
        (Set.image_mono (Set.Ici_subset_Ici.mpr (le_max_left _ _)))
    · exact Set.compl_subset_compl.mpr
        (Set.image_mono (Set.Ici_subset_Ici.mpr (le_max_right _ _)))
  have hop : ∀ n : ℕ, @IsOpen ℝ (OMA.S_mo_268857.cocountable ℝ)
      (((fun k => ((hVinf.natEmbedding V) k : ℝ)) '' Set.Ici n)ᶜ) := by
    intro n
    refine hopen _ (Or.inr ?_)
    rw [compl_compl]
    exact (Set.to_countable _).image _
  have hcov : (Set.univ : Set ℝ) ⊆
      ⋃ n : ℕ, ((fun k => ((hVinf.natEmbedding V) k : ℝ)) '' Set.Ici n)ᶜ := by
    intro x _
    by_cases hx : ∃ k, ((hVinf.natEmbedding V) k : ℝ) = x
    · obtain ⟨k, rfl⟩ := hx
      refine Set.mem_iUnion.mpr ⟨k + 1, ?_⟩
      rintro ⟨j, hj, hjk⟩
      have h1 : j = k := (hVinf.natEmbedding V).injective (Subtype.ext hjk)
      have h2 := Set.mem_Ici.mp hj
      omega
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      rintro ⟨j, _, hjk⟩
      exact hx ⟨j, hjk⟩
  obtain ⟨n, hn⟩ := hVW ℕ _ hdir hop hcov
  exact hn ((hVinf.natEmbedding V) n).2 ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_268857.main :=
  ⟨fun X _ _ => OMA.aux268857 X,
    @OMA.aux268857 ℝ (OMA.S_mo_268857.cocountable ℝ) OMA.irr268857, OMA.ncc268857⟩
