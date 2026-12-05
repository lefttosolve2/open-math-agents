import OMAStatements.S_mo_268857

open Set OMA.S_mo_268857

private theorem exp_irreducible (X : Type*) [TopologicalSpace X] [IrreducibleSpace X] :
    HausdorffExponentials X := by
  intro Y _ _
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  refine ⟨ContinuousMap.fst, fun Z _ f => ?_⟩
  let g : C(Z, Y) := ⟨fun z => f (z, x₀), f.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have h : ∀ z x, g z = f (z, x) := by
    intro z x
    let slice : X → Y := fun t => f (z, t)
    have hc : Continuous slice := f.continuous.comp (continuous_const.prodMk continuous_id)
    exact ((PreirreducibleSpace.isPreirreducible_univ (X := X)).image slice hc.continuousOn).subsingleton
      ⟨x₀, trivial, rfl⟩ ⟨x, trivial, rfl⟩
  exact ⟨g, h, fun g' hg' => ContinuousMap.ext fun z => hg' z x₀⟩

theorem OMA.solution : type_of% @OMA.S_mo_268857.main := by
  classical
  refine ⟨fun X _ _ => exp_irreducible X, ?_⟩
  let _ := cocountable ℝ
  have : IrreducibleSpace ℝ := by
    refine { toPreirreducibleSpace := ⟨?_⟩, toNonempty := ⟨0⟩ }
    intro s t hs ht hsne htne
    rw [univ_inter] at hsne htne
    rw [univ_inter]
    have hsc : sᶜ.Countable := hs.resolve_left (by rintro rfl; simp at hsne)
    have htc : tᶜ.Countable := ht.resolve_left (by rintro rfl; simp at htne)
    have hnt : (sᶜ ∪ tᶜ : Set ℝ) ≠ univ := by
      intro h
      exact not_countable_univ (h ▸ hsc.union htc)
    obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr hnt
    exact ⟨x, by simpa using hx⟩
  refine ⟨exp_irreducible ℝ, ?_⟩
  intro h
  obtain ⟨V, hV, h0, hcover⟩ := h univ isOpen_univ 0 (mem_univ 0)
  have hc : Vᶜ.Countable := hV.resolve_left (by rintro rfl; simp at h0)
  have hi : V.Infinite := by
    intro hf
    have hU : (V ∪ Vᶜ).Countable := hf.countable.union hc
    rw [union_compl_self] at hU
    exact not_countable_univ hU
  let e := hi.natEmbedding V
  let W (n : ℕ) : Set ℝ := (Set.range fun k : ℕ => ((e (n + k) : V) : ℝ))ᶜ
  have hm : Monotone W := by
    intro i j hij
    apply compl_subset_compl.mpr
    rintro _ ⟨k, rfl⟩
    exact ⟨j - i + k, by
      change ((e (i + (j - i + k)) : V) : ℝ) = (e (j + k) : V)
      congr 2
      omega⟩
  have ho (n : ℕ) : IsOpen (W n) := Or.inr (by simpa only [W, compl_compl] using
    (Set.countable_range (fun k : ℕ => ((e (n + k) : V) : ℝ))))
  have hu : (univ : Set ℝ) ⊆ ⋃ n, W n := by
    intro x _
    by_cases hx : x ∈ Set.range (fun k : ℕ => ((e k : V) : ℝ))
    · obtain ⟨k, rfl⟩ := hx
      refine mem_iUnion.mpr ⟨k + 1, ?_⟩
      rintro ⟨j, hj⟩
      have he := e.injective (Subtype.ext hj)
      omega
    · exact mem_iUnion.mpr ⟨0, by simpa [W] using hx⟩
  obtain ⟨n, hn⟩ := hcover ℕ W (fun i j => ⟨max i j, hm (le_max_left ..), hm (le_max_right ..)⟩) ho hu
  exact (hn (e n).property) ⟨0, by simp⟩
