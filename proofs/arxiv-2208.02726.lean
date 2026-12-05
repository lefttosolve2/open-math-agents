import OMAStatements.S_arxiv_2208_02726
import Mathlib

open OMA.S_arxiv_2208_02726 in
lemma OMA.exists_minset_aux {p n : ℕ} (V : Finset (Fin n → ZMod p))
    (T : (Fin n → ZMod p) → ZMod p) :
    ∀ S : Finset (Fin n), Fits V T S → ∃ S' ⊆ S, IsMinset V T S' := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    by_cases h : ∃ S' : Finset (Fin n), S' ⊂ S ∧ Fits V T S'
    · obtain ⟨S', hS', hF⟩ := h
      obtain ⟨S'', hsub, hmin⟩ := ih S' hS' hF
      exact ⟨S'', hsub.trans hS'.subset, hmin⟩
    · push Not at h
      exact ⟨S, Finset.Subset.refl S, hS, h⟩

open OMA.S_arxiv_2208_02726 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_02726.main := by
  intro p _ n V hV ⟨a, haV, hdiag⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (show 1 < V.card by omega)
  obtain ⟨b, hbV, hba⟩ : ∃ b ∈ V, b ≠ a := by
    by_cases h1 : x = a
    · exact ⟨y, hy, fun h => hxy (h1.trans h.symm)⟩
    · exact ⟨x, hx, h1⟩
  let T : (Fin n → ZMod p) → ZMod p := fun x => if x = a then 1 else 0
  have hTa : T a = 1 := if_pos rfl
  have hTb : ∀ c, c ≠ a → T c = 0 := fun c hc => if_neg hc
  have huniv : Fits V T Finset.univ :=
    ⟨T, fun x y hxy => by rw [show x = y from funext fun i => hxy i (Finset.mem_univ i)],
      fun v _ => rfl⟩
  obtain ⟨S₁, -, hS₁⟩ := OMA.exists_minset_aux V T _ huniv
  have hne : S₁.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨f, hf, hfV⟩ := hS₁.1
    have h1 : f a = f b := hf a b (by simp [hemp])
    rw [hfV a haV, hfV b hbV, hTa, hTb b hba] at h1
    exact one_ne_zero h1
  obtain ⟨i, hi⟩ := hne
  have hfit2 : Fits V T (Finset.univ.erase i) := by
    refine ⟨fun x => if ∀ j, j ≠ i → x j = a j then 1 else 0, ?_, ?_⟩
    · intro x y hxy
      have hiff : (∀ j, j ≠ i → x j = a j) ↔ (∀ j, j ≠ i → y j = a j) := by
        constructor
        · intro h j hj
          rw [← hxy j (by simp [hj])]
          exact h j hj
        · intro h j hj
          rw [hxy j (by simp [hj])]
          exact h j hj
      exact if_congr hiff rfl rfl
    · intro v hv
      by_cases hva : v = a
      · rw [hva, hTa]
        exact if_pos (fun j _ => rfl)
      · rw [hTb v hva]
        have h2 := hdiag v hv hva
        obtain ⟨j1, hj1, j2, hj2, hne⟩ := Finset.one_lt_card.1 (lt_of_lt_of_le one_lt_two h2)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        have hex : ∃ j, j ≠ i ∧ a j ≠ v j := by
          by_cases h1 : j1 = i
          · exact ⟨j2, fun h => hne (h1.trans h.symm), hj2⟩
          · exact ⟨j1, h1, hj1⟩
        obtain ⟨j, hji, hj⟩ := hex
        exact if_neg (fun hall => hj (hall j hji).symm)
  obtain ⟨S₂, hsub, hS₂⟩ := OMA.exists_minset_aux V T _ hfit2
  refine ⟨T, S₁, S₂, ?_, hS₁, hS₂⟩
  intro heq
  have := hsub (heq ▸ hi)
  simp at this
