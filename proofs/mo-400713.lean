import OMAStatements.S_mo_400713

open OMA.S_mo_400713 in
theorem OMA.solution : type_of% @OMA.S_mo_400713.main := by
  intro α _ n p
  have key : ∀ t : ℝ, (0 < ((adjacency p t) * (adjacency p t) * (adjacency p t)).trace ↔
      ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ t ≤ candidate p i j k) := by
    intro t
    have htr : ((adjacency p t) * (adjacency p t) * (adjacency p t)).trace =
        ∑ i, ∑ k, ∑ j, adjacency p t i j * adjacency p t j k * adjacency p t k i := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
    rw [htr]
    simp only [Finset.sum_pos_iff, Finset.mem_univ, true_and, Nat.pos_iff_ne_zero, ne_eq,
      mul_eq_zero, not_or, adjacency, candidate, le_min_iff]
    constructor
    · rintro ⟨i, k, j, h⟩
      refine ⟨i, j, k, ?_⟩
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      split_ifs at h1 h2 h3 with e1 e2 e3 <;> simp at h1 h2 h3
      exact ⟨e1.1, e2.1, e3.1, e1.2, e2.2, e3.2⟩
    · rintro ⟨i, j, k, h1, h2, h3, h4, h5, h6⟩
      refine ⟨i, k, j, ?_⟩
      simp [*]
  refine ⟨fun t => key t, fun hn => ?_⟩
  classical
  let S : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter (fun x => x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2 ∧ x.2.2 ≠ x.1)
  have hS : S.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), ?_⟩
    simp [S, Fin.ext_iff]
  obtain ⟨⟨a, b, c⟩, hm, hmax⟩ := Finset.exists_max_image S
    (fun x => candidate p x.1 x.2.1 x.2.2) hS
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  have hb : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → candidate p i j k ≤ candidate p a b c := by
    intro i j k h1 h2 h3
    exact hmax (i, j, k) (by simp [S, h1, h2, h3])
  have gen : ∀ i j, i ≠ j → candidate p a b c = dist (p i) (p j) →
      ∃ (i j : Fin n), i ≠ j ∧ (∀ t : ℝ, let A := adjacency p t
        0 < (A * A * A).trace ↔ t ≤ dist (p i) (p j)) := by
    intro i j hij he
    refine ⟨i, j, hij, fun t => ?_⟩
    show _ ↔ _
    rw [key t, ← he]
    constructor
    · rintro ⟨x, y, z, h1, h2, h3, h4⟩
      exact h4.trans (hb x y z h1 h2 h3)
    · intro h
      exact ⟨a, b, c, hm.1, hm.2.1, hm.2.2, h⟩
  unfold candidate at gen
  rcases min_choice (dist (p a) (p b)) (min (dist (p b) (p c)) (dist (p c) (p a))) with h | h
  · exact gen a b hm.1 h
  · rw [h] at gen
    rcases min_choice (dist (p b) (p c)) (dist (p c) (p a)) with h' | h'
    · exact gen b c hm.2.1 h'
    · exact gen c a hm.2.2 h'
