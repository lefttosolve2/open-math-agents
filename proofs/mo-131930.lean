import OMAStatements.S_mo_131930

def K23 : SimpleGraph (Fin 5) := SimpleGraph.fromRel (fun a b : Fin 5 => a.val < 2 ∧ 2 ≤ b.val)

instance : DecidableRel K23.Adj := by
  unfold K23; infer_instance

lemma K23_adj (a b : Fin 5) : K23.Adj a b ↔ (a.val < 2 ∧ 2 ≤ b.val) ∨ (b.val < 2 ∧ 2 ≤ a.val) := by
  simp only [K23, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h
    refine ⟨?_, h⟩
    intro e; subst e; omega

lemma K23_min : 2 ≤ K23.minDegree := by
  apply SimpleGraph.le_minDegree_of_forall_le_degree
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_131930.main) := by
  intro h
  obtain ⟨H, hle, hdeg, -⟩ := h (Fin 5) K23
  have hpos : 0 < K23.minDegree / 2 := by have := K23_min; omega
  set i : Fin (K23.minDegree / 2) := ⟨0, hpos⟩
  have key : ∀ v : Fin 5, 2 ≤ v.val → (H i).neighborSet v = {0, 1} := by
    intro v hv
    apply Set.eq_of_subset_of_ncard_le
    · intro w hw
      have hadj : K23.Adj v w := hle i hw
      rw [K23_adj] at hadj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hadj with h1 | h1
      · omega
      · have : w.val = 0 ∨ w.val = 1 := by omega
        rcases this with h0 | h0
        · left; exact Fin.ext h0
        · right; exact Fin.ext h0
    · rw [hdeg i v]
      have : ({0, 1} : Set (Fin 5)).ncard = 2 := by
        rw [Set.ncard_pair]; decide
      omega
    · exact Set.toFinite _
  have h2 := key 2 (by decide)
  have h3 := key 3 (by decide)
  have h4 := key 4 (by decide)
  have hsub : ({2, 3, 4} : Set (Fin 5)) ⊆ (H i).neighborSet 0 := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · have : (0 : Fin 5) ∈ (H i).neighborSet 2 := by rw [h2]; simp
      exact ((H i).adj_comm _ _).1 this
    · have : (0 : Fin 5) ∈ (H i).neighborSet 3 := by rw [h3]; simp
      exact ((H i).adj_comm _ _).1 this
    · have : (0 : Fin 5) ∈ (H i).neighborSet 4 := by rw [h4]; simp
      exact ((H i).adj_comm _ _).1 this
  have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h3c : ({2, 3, 4} : Set (Fin 5)).ncard = 3 := by
    rw [Set.ncard_eq_toFinset_card']; decide
  have := hdeg i 0
  omega
