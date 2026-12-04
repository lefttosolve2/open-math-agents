import OMAStatements.S_arxiv_2512_23478

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_23478.main := by
  classical
  intro V _ _ _ roots S hNested α _ hNonzero hCover
  let members : Set (Submodule ℂ V) := {P | P ∈ S ∧ α ∈ P}
  change IsChain (· ≤ ·) members ∧ ∃! P, IsLeast members P
  have hChain : IsChain (· ≤ ·) members := by
    intro P hP Q hQ hNe
    by_contra hIncomparable
    have hPQ : ¬ P ≤ Q := fun h => hIncomparable (Or.inl h)
    have hQP : ¬ Q ≤ P := fun h => hIncomparable (Or.inr h)
    have hSubset : ({P, Q} : Finset (Submodule ℂ V)) ⊆ S := by
      intro A hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl
      · exact hP.1
      · exact hQ.1
    have hAntichain : ∀ A ∈ ({P, Q} : Finset (Submodule ℂ V)),
        ∀ B ∈ ({P, Q} : Finset (Submodule ℂ V)), A ≠ B → ¬ A ≤ B ∧ ¬ B ≤ A := by
      intro A hA B hB hAB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact (hAB rfl).elim
      · exact ⟨hPQ, hQP⟩
      · exact ⟨hQP, hPQ⟩
      · exact (hAB rfl).elim
    have hDisjoint : Disjoint P Q :=
      (Finset.supIndep_pair hNe).mp (hNested {P, Q} hSubset hAntichain).1
    have hBot : α ∈ (⊥ : Submodule ℂ V) :=
      hDisjoint inf_le_left inf_le_right (show α ∈ P ⊓ Q from ⟨hP.2, hQ.2⟩)
    exact hNonzero (by simpa using hBot)
  have hFinite : members.Finite := S.finite_toSet.subset fun _ hP => hP.1
  obtain ⟨P, hP⟩ := hFinite.isPWO.exists_minimal (show members.Nonempty from hCover)
  have hLeast : IsLeast members P := by
    refine ⟨hP.1, ?_⟩
    intro Q hQ
    by_cases hEq : P = Q
    · exact hEq.le
    · exact (hChain hP.1 hQ hEq).elim id (hP.2 hQ)
  exact ⟨hChain, P, hLeast, fun Q hQ => hQ.unique hLeast⟩
