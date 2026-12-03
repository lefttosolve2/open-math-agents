import OMAStatements.S_mo_124337

namespace OMA.P_mo_124337

open OMA.S_mo_124337

theorem solution : type_of% @OMA.S_mo_124337.main := by
  constructor
  · intro S hS
    have hsub : S ⊆ {((0 : ZMod 2), (0 : ZMod 2)), (1, 0), (0, 1)} := by
      intro u hu
      have h0 := hS.1 u hu
      rcases u with ⟨a, b⟩
      have hdec : ∀ x y : ZMod 2, x * y = 0 →
          (x, y) ∈ ({((0 : ZMod 2), (0 : ZMod 2)), (1, 0), (0, 1)} : Finset (ZMod 2 × ZMod 2)) := by
        decide
      exact hdec a b h0
    by_cases h00 : ((0 : ZMod 2), (0 : ZMod 2)) ∈ S
    · have hsub1 : S ⊆ {((0 : ZMod 2), (0 : ZMod 2))} := by
        intro u hu
        by_contra hne
        have hne' : u ≠ ((0 : ZMod 2), (0 : ZMod 2)) := by simpa using hne
        have hpair := hS.2 u hu ((0 : ZMod 2), (0 : ZMod 2)) h00 hne'
        simp at hpair
      exact (Finset.card_le_card hsub1).trans (by norm_num)
    · have hsub2 : S ⊆ {((1 : ZMod 2), (0 : ZMod 2)), (0, 1)} := by
        intro u hu
        have := hsub hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | h1 | h2
        · exact absurd hu h00
        · exact Or.inl h1
        · exact Or.inr h2
      exact (Finset.card_le_card hsub2).trans (by decide)
  · refine ⟨{((1 : ZMod 2), (0 : ZMod 2)), (0, 1)}, ?_, by decide⟩
    constructor
    · intro u hu; revert u hu; decide
    · intro u hu v hv huv; revert u hu v hv huv; decide

end OMA.P_mo_124337

theorem OMA.solution : type_of% @OMA.S_mo_124337.main :=
  OMA.P_mo_124337.solution
