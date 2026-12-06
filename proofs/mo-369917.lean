import OMAStatements.S_mo_369917

open scoped Pointwise

namespace OMA.S_mo_369917

lemma P_swap {G : Type*} [Group G] {m n : ℕ} (h : P G m n) : P G n m := by
  obtain ⟨A, x, y, hne, hd, hu, hx, hy⟩ := h
  refine ⟨fun k => A (Equiv.sumComm _ _ k), y, x, fun k => hne _, ?_, ?_, hy, hx⟩
  · intro i _ j _ hij
    exact hd (Set.mem_univ _) (Set.mem_univ _) (fun h => hij ((Equiv.sumComm _ _).injective h))
  · rw [(Equiv.sumComm _ _).surjective.iUnion_comp A]; exact hu

lemma P_pos {G : Type*} [Group G] {m n : ℕ} (h : P G m n) : 0 < n := by
  obtain ⟨A, x, y, hne, hd, hu, hx, hy⟩ := h
  rcases Nat.eq_zero_or_pos n with rfl | h
  · have : (1 : G) ∈ ⋃ j : Fin 0, y j • A (Sum.inr j) := by rw [hy]; trivial
    simp at this
  · exact h

lemma P_two {G : Type*} [Group G] {m n : ℕ} (h : P G m n) : 2 ≤ m := by
  have hn := P_pos h
  have hm := P_pos (P_swap h)
  obtain ⟨A, x, y, hne, hd, hu, hx, hy⟩ := h
  by_contra hc
  obtain rfl : m = 1 := by omega
  obtain ⟨a, ha⟩ := hne (Sum.inr ⟨0, hn⟩)
  have : x 0 • a ∈ ⋃ i : Fin 1, x i • A (Sum.inl i) := by rw [hx]; trivial
  simp only [Set.mem_iUnion] at this
  obtain ⟨i, hi⟩ := this
  have hi0 : i = 0 := Subsingleton.elim _ _
  subst hi0
  rw [Set.smul_mem_smul_set_iff] at hi
  have hdis := hd (Set.mem_univ (Sum.inl (0 : Fin 1))) (Set.mem_univ (Sum.inr ⟨0, hn⟩))
    (by simp)
  exact Set.disjoint_left.mp hdis hi ha

end OMA.S_mo_369917

theorem OMA.solution : type_of% @OMA.S_mo_369917.main := by
  intro G _ h
  obtain ⟨⟨m, n, hmn, hP⟩, -⟩ := h
  have h1 := OMA.S_mo_369917.P_two hP
  have h2 := OMA.S_mo_369917.P_two (OMA.S_mo_369917.P_swap hP)
  have hm : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hm with rfl | rfl | rfl | rfl
  · obtain rfl : n = 5 := by omega
    exact Or.inl hP
  · obtain rfl : n = 4 := by omega
    exact Or.inr hP
  · obtain rfl : n = 3 := by omega
    exact Or.inr (OMA.S_mo_369917.P_swap hP)
  · obtain rfl : n = 2 := by omega
    exact Or.inl (OMA.S_mo_369917.P_swap hP)
