import OMAStatements.S_mo_379654

open OMA.S_mo_379654

lemma treeOnUnivOfIsTree {V : Type} {T : SimpleGraph V} (hT : T.IsTree) :
    IsTreeOn T Set.univ := by
  refine ⟨?_, hT.isAcyclic, ?_, ?_⟩
  · obtain ⟨v⟩ := hT.connected.nonempty
    exact ⟨v, Set.mem_univ v⟩
  · intro u v huv
    exact ⟨Set.mem_univ _, Set.mem_univ _⟩
  · intro u hu v hv
    exact hT.connected.preconnected u v

theorem OMA.solution : type_of% @OMA.S_mo_379654.main := by
  intro V _ G hG hcover
  constructor
  · rcases hcover with ⟨m, T₁, T₂, T₃, S₁, S₂, S₃, h₁, h₂, h₃, hcov,
      ht₁, ht₂, ht₃, hm⟩
    obtain ⟨U₁, h₁U, hU₁, htU₁⟩ :=
      hG.exists_isTree_le_of_le_of_isAcyclic h₁ ht₁.2.1
    obtain ⟨U₂, h₂U, hU₂, htU₂⟩ :=
      hG.exists_isTree_le_of_le_of_isAcyclic h₂ ht₂.2.1
    obtain ⟨U₃, h₃U, hU₃, htU₃⟩ :=
      hG.exists_isTree_le_of_le_of_isAcyclic h₃ ht₃.2.1
    refine ⟨U₁, U₂, U₃, Set.univ, Set.univ, Set.univ, hU₁, hU₂, hU₃,
      hcov.trans (sup_le_sup (sup_le_sup h₁U h₂U) h₃U),
      treeOnUnivOfIsTree htU₁, treeOnUnivOfIsTree htU₂, treeOnUnivOfIsTree htU₃, ?_⟩
    simp only [Set.ncard_univ]
    omega
  · have hsize (S : Set V) : S.ncard ≤ Nat.card V := by
      simpa only [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ S)
    rintro m ⟨T₁, T₂, T₃, S₁, S₂, S₃, h₁, h₂, h₃, hcov, ht₁, ht₂, ht₃, rfl⟩
    have hS₁ := hsize S₁
    have hS₂ := hsize S₂
    have hS₃ := hsize S₃
    omega
