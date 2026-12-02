import OMAStatements.S_mo_333608
import Mathlib

open SimpleGraph in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333608.main) := by
  intro h
  obtain ⟨M, hM, h0, hc⟩ := h 3 le_rfl 1
  have hadj : ∀ (i : Fin 6) (v w : Fin 3 ⊕ Fin 3), (M i).Adj v w →
      (((cycleGraph 3).sum (cycleGraph 3)) ⊔ fromEdgeSet
        {e | ∃ k : Fin 3, e = s(Sum.inl k, Sum.inr ((1 : Equiv.Perm (Fin 3)) k))}).Adj v w :=
    fun i v w hvw => (M i).adj_sub hvw
  have h0' : (M 0).edgeSet =
      {e | ∃ k : Fin 3, e = s(Sum.inl k, Sum.inr ((1 : Equiv.Perm (Fin 3)) k))} := h0
  have key : ∀ i : Fin 6, (M i).Adj (Sum.inl 1) (Sum.inl 2) →
      i ≠ 0 ∧ (M i).Adj (Sum.inl 0) (Sum.inr 0) := by
    intro i hi
    refine ⟨?_, ?_⟩
    · rintro rfl
      have : s(Sum.inl (1 : Fin 3), Sum.inl (2 : Fin 3)) ∈ (M 0).edgeSet := hi
      rw [h0'] at this
      obtain ⟨k, hk⟩ := this
      simp at hk
    · have hm := (hM i).1
      have hs := (hM i).2
      obtain ⟨w, hw, huniq⟩ := hm (hs (Sum.inl 0))
      have hw' := hadj i _ _ hw
      rcases w with k | k
      · fin_cases k
        · exact (hw.ne rfl).elim
        · obtain ⟨u, -, hu⟩ := hm (hs (Sum.inl 1))
          have e1 := hu _ hw.symm
          have e2 := hu _ hi
          have := e1.trans e2.symm
          simp at this
        · obtain ⟨u, -, hu⟩ := hm (hs (Sum.inl 2))
          have e1 := hu _ hw.symm
          have e2 := hu _ hi.symm
          have := e1.trans e2.symm
          simp at this
      · fin_cases k
        · exact hw
        · simp [fromEdgeSet_adj] at hw'
        · simp [fromEdgeSet_adj] at hw'
  have he : s(Sum.inl (1 : Fin 3), Sum.inl (2 : Fin 3)) ∈ (((cycleGraph 3).sum (cycleGraph 3)) ⊔ fromEdgeSet
        {e | ∃ k : Fin 3, e = s(Sum.inl k, Sum.inr ((1 : Equiv.Perm (Fin 3)) k))}).edgeSet := by
    simp [cycleGraph_adj]
  have hr : s(Sum.inl (0 : Fin 3), Sum.inr (0 : Fin 3)) ∈ (((cycleGraph 3).sum (cycleGraph 3)) ⊔ fromEdgeSet
        {e | ∃ k : Fin 3, e = s(Sum.inl k, Sum.inr ((1 : Equiv.Perm (Fin 3)) k))}).edgeSet := by
    simp
  have c1 := hc _ he
  have c2 := hc _ hr
  rw [Set.ncard_eq_two] at c1 c2
  obtain ⟨i, j, hij, hset⟩ := c1
  obtain ⟨x, y, hxy, hset2⟩ := c2
  have hi : (M i).Adj (Sum.inl 1) (Sum.inl 2) := by
    have : i ∈ ({i, j} : Set (Fin 6)) := by simp
    rw [← hset] at this
    exact this
  have hj : (M j).Adj (Sum.inl 1) (Sum.inl 2) := by
    have : j ∈ ({i, j} : Set (Fin 6)) := by simp
    rw [← hset] at this
    exact this
  obtain ⟨hi0, hir⟩ := key i hi
  obtain ⟨hj0, hjr⟩ := key j hj
  have m0 : (0 : Fin 6) ∈ ({x, y} : Set (Fin 6)) := by
    rw [← hset2]
    show s(Sum.inl (0 : Fin 3), Sum.inr (0 : Fin 3)) ∈ (M 0).edgeSet
    rw [h0']
    exact ⟨0, rfl⟩
  have mi : i ∈ ({x, y} : Set (Fin 6)) := by
    rw [← hset2]; exact hir
  have mj : j ∈ ({x, y} : Set (Fin 6)) := by
    rw [← hset2]; exact hjr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m0 mi mj
  rcases m0 with rfl | rfl <;> rcases mi with rfl | rfl <;> rcases mj with rfl | rfl <;>
    simp_all
