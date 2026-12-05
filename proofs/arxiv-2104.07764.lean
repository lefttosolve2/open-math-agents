import OMAStatements.S_arxiv_2104_07764

namespace OMA.S_arxiv_2104_07764

/-- The irreflexive signed graph with one purple edge. -/
private def edge : PrGraph 2 where
  red x y := x ≠ y
  purple x y := x ≠ y
  redSymm := fun _ _ h => Ne.symm h
  purpleSymm := fun _ _ h => Ne.symm h
  purpleRed := fun _ _ h => h

private def maj {α : Type} [DecidableEq α] (a b c : α) : α :=
  if a = b ∨ a = c then a else b

private def majority (w : Fin 3 → SwitchVertex 2) : SwitchVertex 2 :=
  (maj (w 0).1 (w 1).1 (w 2).1, maj (w 0).2 (w 1).2 (w 2).2)

private theorem majority_neq :
    ∀ (a b c A B C : Fin 2), a ≠ A → b ≠ B → c ≠ C →
      maj a b c ≠ maj A B C := by
  decide

private theorem majority_red (s t : Fin 3 → SwitchVertex 2)
    (h : ∀ i, edge.switchRed (s i) (t i)) : edge.switchRed (majority s) (majority t) := by
  simp only [PrGraph.switchRed, edge, ite_self] at h ⊢
  exact majority_neq _ _ _ _ _ _ (h 0) (h 1) (h 2)

private theorem majority_blue (s t : Fin 3 → SwitchVertex 2)
    (h : ∀ i, edge.switchBlue (s i) (t i)) : edge.switchBlue (majority s) (majority t) := by
  simp only [PrGraph.switchBlue, edge, ite_self] at h ⊢
  exact majority_neq _ _ _ _ _ _ (h 0) (h 1) (h 2)

private theorem edge_has_wnu : edge.HasSemiConservativeWNU := by
  refine ⟨3, majority, le_rfl, majority_red, majority_blue, ?_, ?_, ?_⟩
  · intro s
    by_cases h : (s 0).1 = (s 1).1 ∨ (s 0).1 = (s 2).1
    · exact ⟨0, by simp [majority, maj, h]⟩
    · exact ⟨1, by simp [majority, maj, h]⟩
  · intro x
    simp [majority, maj]
  · decide

private theorem no_parity_min : ¬ edge.ParitySpecialMin := by
  rintro ⟨rank, hrank, hmin, _⟩
  have bad (a b : Fin 2) (hne : a ≠ b) (h : rank false a ≤ rank false b) : False := by
    have h' : rank true a ≤ rank true b := by rw [← hrank]; exact h
    have hd : edge.red a a := hmin a b a b h h' hne hne.symm
    exact hd rfl
  rcases le_total (rank false 0) (rank false 1) with h | h
  · exact bad 0 1 (by decide) h
  · exact bad 1 0 (by decide) h

end OMA.S_arxiv_2104_07764

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2104_07764.main) := by
  intro h
  exact OMA.S_arxiv_2104_07764.no_parity_min
    ((h 2 OMA.S_arxiv_2104_07764.edge).2.mpr OMA.S_arxiv_2104_07764.edge_has_wnu)
