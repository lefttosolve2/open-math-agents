import OMAReductions.R_arxiv_2203_16658_R1

namespace OMA

theorem arxiv2203_seq3 {G : Type} [AddCommGroup G] (a b c : G) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (h1 : a + b ≠ 0) (h2 : b + c ≠ 0) :
    ∀ i j : ℕ, i < j → j ≤ [a, b, c].length →
      ([a, b, c].take i).sum = ([a, b, c].take j).sum → i = 0 ∧ j = [a, b, c].length := by
  intro i j hij hj h
  simp only [List.length_cons, List.length_nil] at hj ⊢
  interval_cases j <;> interval_cases i
  · simp at h
    exact absurd h.symm ha
  · simp at h
    exact absurd h.symm h1
  · simp at h
    exact absurd h hb
  · exact ⟨rfl, rfl⟩
  · simp at h
    exact absurd h h2
  · simp at h
    exact absurd h hc

theorem arxiv2203_of {G : Type} [AddCommGroup G] (S : Finset G) (a b c : G) (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h1 : a + b ≠ 0)
    (h2 : b + c ≠ 0) (hS : ∀ x, x ∈ S ↔ x = a ∨ x = b ∨ x = c) :
    OMA.S_arxiv_2203_16658.Sequenceable S := by
  refine ⟨[a, b, c], ?_, ?_, arxiv2203_seq3 a b c ha hb hc h1 h2⟩
  · simp [hab, hac, hbc]
  · intro x
    rw [hS]
    simp

end OMA

theorem OMA.solution : OMA.R_arxiv_2203_16658_R1.H1 := by
  intro G _ S h0 h3
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 h3
  have hx : x ≠ 0 := fun h => h0 (by simp [h])
  have hy : y ≠ 0 := fun h => h0 (by simp [h])
  have hz : z ≠ 0 := fun h => h0 (by simp [h])
  have hmem : ∀ w, w ∈ ({x, y, z} : Finset G) ↔ w = x ∨ w = y ∨ w = z := by
    intro w
    simp
  by_cases e1 : x + y = 0
  · have e2 : x + z ≠ 0 := fun h => hyz (by
      have := e1.trans h.symm
      exact add_left_cancel this)
    have e3 : z + y ≠ 0 := fun h => hxz (by
      have := e1.trans h.symm
      exact add_right_cancel this)
    exact OMA.arxiv2203_of _ x z y hx hz hy hxz hxy (Ne.symm hyz) e2 e3
      (fun w => by rw [hmem]; tauto)
  · by_cases e2 : y + z = 0
    · have e3 : x + z ≠ 0 := fun h => hxy (by
        have := h.trans e2.symm
        exact add_right_cancel this)
      exact OMA.arxiv2203_of _ y x z hy hx hz (Ne.symm hxy) hyz hxz
        (by rwa [add_comm] at e1) e3 (fun w => by rw [hmem]; tauto)
    · exact OMA.arxiv2203_of _ x y z hx hy hz hxy hxz hyz e1 e2 (fun w => by rw [hmem])
