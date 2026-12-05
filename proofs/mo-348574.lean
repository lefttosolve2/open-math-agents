import OMAStatements.S_mo_348574
open OMA.S_mo_348574
namespace OMAAux_S_mo_348574

theorem main_aux : ¬ (∀ (X : Type) (τ : TopologicalSpace X),
    (∃ τξ : TopologicalSpace X, IsBetaStructure τ τξ) →
    IsBetaStructure τ
      (TopologicalSpace.generateFrom {U : Set X | @IsCompact X τ Uᶜ})) := by
  intro h
  let τξ : TopologicalSpace (OnePoint ℕ) := inferInstance
  have base : IsBetaStructure (⊥ : TopologicalSpace (OnePoint ℕ)) τξ := by
    refine ⟨⟨inferInstance, inferInstance⟩, bot_le, fun x U _ hx => ?_⟩
    refine ⟨{x}, trivial, rfl, ?_⟩
    rw [isClosed_singleton.closure_eq]
    exact Set.singleton_subset_iff.mpr hx
  have key := h (OnePoint ℕ) ⊥ ⟨τξ, base⟩
  have t2 := key.1.2
  let S : Set (Set (OnePoint ℕ)) := {U | @IsCompact (OnePoint ℕ) ⊥ Uᶜ}
  have fin : ∀ K : Set (OnePoint ℕ), @IsCompact (OnePoint ℕ) ⊥ K → K.Finite := by
    intro K hK
    letI : TopologicalSpace (OnePoint ℕ) := ⊥
    have : DiscreteTopology (OnePoint ℕ) := ⟨rfl⟩
    exact hK.finite_of_discrete
  have opens : ∀ U, TopologicalSpace.GenerateOpen S U → U.Nonempty → Uᶜ.Finite := by
    intro U hU
    induction hU with
    | basic U hU => exact fun _ => fin _ hU
    | univ => intro _; simp
    | inter a b _ _ iha ihb =>
      intro ⟨x, hx⟩
      rw [Set.compl_inter]
      exact (iha ⟨x, hx.1⟩).union (ihb ⟨x, hx.2⟩)
    | sUnion T _ ih =>
      rintro ⟨x, V, hV, hx⟩
      exact (ih V hV ⟨x, hx⟩).subset (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hV))
  have : Infinite (OnePoint ℕ) := inferInstanceAs (Infinite (Option ℕ))
  obtain ⟨U, V, hU, hV, ha, hb, hd⟩ := @t2_separation (OnePoint ℕ)
    (TopologicalSpace.generateFrom S) t2 ((0:ℕ) : OnePoint ℕ) ((1:ℕ) : OnePoint ℕ)
    (fun e => by
      have := OnePoint.coe_injective e
      omega)
  have h1 := opens U hU ⟨_, ha⟩
  have h2 := opens V hV ⟨_, hb⟩
  have : (Set.univ : Set (OnePoint ℕ)).Finite := by
    refine (h1.union h2).subset (fun x _ => ?_)
    by_cases hx : x ∈ U
    · exact Or.inr (Set.disjoint_left.mp hd hx)
    · exact Or.inl hx
  exact Set.infinite_univ this
end OMAAux_S_mo_348574

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348574.main) := by exact @OMAAux_S_mo_348574.main_aux
