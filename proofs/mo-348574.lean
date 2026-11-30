import OMAStatements.S_mo_348574

namespace OMA.P_mo_348574

private lemma cofinite_of_generateOpen {X : Type} {U : Set X}
    (hU : TopologicalSpace.GenerateOpen {V : Set X | @IsCompact X ⊥ Vᶜ} U) :
    U = ∅ ∨ Uᶜ.Finite := by
  induction hU with
  | basic V hV =>
    right
    let _ : TopologicalSpace X := ⊥
    have : DiscreteTopology X := ⟨rfl⟩
    exact hV.finite_of_discrete
  | univ =>
    right
    simp
  | inter U V _ _ ihU ihV =>
    rcases ihU with rfl | hU
    · left; simp
    · rcases ihV with rfl | hV
      · left; simp
      · right; rw [Set.compl_inter]; exact hU.union hV
  | sUnion S _ ih =>
    by_cases hne : ∃ U ∈ S, U ≠ ∅
    · obtain ⟨U, hUS, hUne⟩ := hne
      right
      have hUf : Uᶜ.Finite := (ih U hUS).resolve_left hUne
      exact hUf.subset (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hUS))
    · left
      ext x
      simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro U hUS hx
      exact hne ⟨U, hUS, fun h => by rw [h] at hx; exact hx⟩

end OMA.P_mo_348574

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348574.main) := by
  intro hmain
  let X := ℕ → Bool
  let τξ : TopologicalSpace X := inferInstance
  have hbeta : OMA.S_mo_348574.IsBetaStructure (⊥ : TopologicalSpace X) τξ := by
    refine ⟨⟨inferInstance, inferInstance⟩, bot_le, fun x U _ hx => ?_⟩
    refine ⟨{x}, ?_, Set.mem_singleton x, ?_⟩
    · let _ : TopologicalSpace X := ⊥
      have : DiscreteTopology X := ⟨rfl⟩
      exact isOpen_discrete _
    · rw [isClosed_singleton.closure_eq]
      exact Set.singleton_subset_iff.mpr hx
  have hcp := hmain X ⊥ ⟨τξ, hbeta⟩
  let τc : TopologicalSpace X := TopologicalSpace.generateFrom {U : Set X | @IsCompact X ⊥ Uᶜ}
  have ht2c : @T2Space X τc := hcp.1.2
  let _ : TopologicalSpace X := τc
  have : T2Space X := ht2c
  let x0 : X := fun _ => false
  let x1 : X := fun _ => true
  have hne : x0 ≠ x1 := fun h => by have := congrFun h 0; simp [x0, x1] at this
  obtain ⟨U, V, hUo, hVo, h0U, h1V, hdisj⟩ := t2_separation hne
  have hUf : Uᶜ.Finite := (OMA.P_mo_348574.cofinite_of_generateOpen hUo).resolve_left
    (Set.nonempty_iff_ne_empty.mp ⟨x0, h0U⟩)
  have hVf : Vᶜ.Finite := (OMA.P_mo_348574.cofinite_of_generateOpen hVo).resolve_left
    (Set.nonempty_iff_ne_empty.mp ⟨x1, h1V⟩)
  have huniv : (Set.univ : Set X) ⊆ Uᶜ ∪ Vᶜ := by
    intro x _
    by_cases hx : x ∈ U
    · right; exact Set.disjoint_left.mp hdisj hx
    · left; exact hx
  have hinf : Infinite X := Infinite.of_injective (fun n : ℕ => fun m : ℕ => decide (m = n)) (by
    intro a b h
    have := congrFun h a
    simpa using this.symm)
  exact Set.infinite_univ ((hUf.union hVf).subset huniv)
