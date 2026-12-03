import OMAStatements.S_mo_330466

namespace OMA.P_mo_330466

open OMA.S_mo_330466 Function

theorem solution : ∀ (V I : Type*) (G : SimpleGraph V) (C : I → Set V),
    Pairwise (Disjoint on C) → (∀ i, (C i).Pairwise G.Adj) →
    ((∀ i j, i ≠ j → ∀ u ∈ C i, ∀ v ∈ C j, ¬ G.Adj u v) ↔
      (∀ i j u v, u ∈ C i → v ∈ C j → u ≠ v → (G.Adj u v ↔ i = j))) := by
  intro V I G C _ hclq
  constructor
  · intro hno i j u v hu hv huv
    constructor
    · intro hadj
      by_contra hne
      exact hno i j hne u hu v hv hadj
    · rintro rfl
      exact hclq i hu hv huv
  · intro hiff i j hij u hu v hv hadj
    have huv : u ≠ v := G.ne_of_adj hadj
    exact hij ((hiff i j u v hu hv huv).mp hadj)

end OMA.P_mo_330466

theorem OMA.solution : type_of% @OMA.S_mo_330466.main := OMA.P_mo_330466.solution
