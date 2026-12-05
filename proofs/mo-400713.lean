import OMAStatements.S_mo_400713
open OMA.S_mo_400713
universe u
namespace OMAAux_S_mo_400713

theorem main_aux : ∀ (α : Type u) [MetricSpace α] (n : ℕ) (p : Fin n → α),
    (∀ t : ℝ, let A := adjacency p t
      0 < (A * A * A).trace ↔
        ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ t ≤ candidate p i j k) ∧
    (3 ≤ n → ∃ (i j : Fin n), i ≠ j ∧
      (∀ t : ℝ, let A := adjacency p t
        0 < (A * A * A).trace ↔ t ≤ dist (p i) (p j)))  := by
  intro α _ n p
  have hadj : ∀ (t : ℝ) (i j : Fin n), adjacency p t i j ≠ 0 ↔ i ≠ j ∧ t ≤ dist (p i) (p j) := by
    intro t i j
    unfold adjacency
    by_cases h : i ≠ j ∧ t ≤ dist (p i) (p j)
    · simp [if_pos h, h]
    · simp [if_neg h, h]
  have first : ∀ t : ℝ, 0 < (adjacency p t * adjacency p t * adjacency p t).trace ↔
      ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ t ≤ candidate p i j k := by
    intro t
    set A := adjacency p t with hA
    rw [pos_iff_ne_zero]
    have : (A * A * A).trace ≠ 0 ↔ ∃ i k j, A i j ≠ 0 ∧ A j k ≠ 0 ∧ A k i ≠ 0 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul, ne_eq,
        Finset.sum_eq_zero_iff, Finset.mem_univ, forall_const, not_forall, mul_eq_zero, not_or,
        and_assoc]
    rw [this]
    simp only [hA, hadj, candidate, le_min_iff]
    constructor
    · rintro ⟨i, k, j, ⟨h1, d1⟩, ⟨h2, d2⟩, ⟨h3, d3⟩⟩
      exact ⟨i, j, k, h1, h2, h3, d1, d2, d3⟩
    · rintro ⟨i, j, k, h1, h2, h3, d1, d2, d3⟩
      exact ⟨i, k, j, ⟨h1, d1⟩, ⟨h2, d2⟩, ⟨h3, d3⟩⟩
  refine ⟨first, fun hn => ?_⟩
  set S : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter (fun q => q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.2.2 ≠ q.1) with hS
  have hne : S.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), ?_⟩
    simp [hS]
  obtain ⟨⟨i, j, k⟩, hq, hmax⟩ := S.exists_max_image (fun q => candidate p q.1 q.2.1 q.2.2) hne
  simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  have main : ∀ a b : Fin n, a ≠ b → dist (p a) (p b) = candidate p i j k →
      ∃ (i j : Fin n), i ≠ j ∧ (∀ t : ℝ, let A := adjacency p t
          0 < (A * A * A).trace ↔ t ≤ dist (p i) (p j)) := by
    intro a b hab he
    refine ⟨a, b, hab, fun t => ?_⟩
    show 0 < (adjacency p t * adjacency p t * adjacency p t).trace ↔ _
    rw [first, he]
    constructor
    · rintro ⟨x, y, z, h1, h2, h3, h⟩
      exact h.trans (hmax (x, y, z) (by simp [hS, h1, h2, h3]))
    · intro h
      exact ⟨i, j, k, hq.1, hq.2.1, hq.2.2, h⟩
  have : candidate p i j k = dist (p i) (p j) ∨ candidate p i j k = dist (p j) (p k) ∨
      candidate p i j k = dist (p k) (p i) := by
    unfold candidate
    rcases min_choice (dist (p i) (p j)) (min (dist (p j) (p k)) (dist (p k) (p i))) with h | h
    · exact Or.inl h
    · rcases min_choice (dist (p j) (p k)) (dist (p k) (p i)) with h' | h'
      · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr (h.trans h'))
  rcases this with h | h | h
  · exact main i j hq.1 h.symm
  · exact main j k hq.2.1 h.symm
  · exact main k i hq.2.2 h.symm
end OMAAux_S_mo_400713

theorem OMA.solution : type_of% @OMA.S_mo_400713.main := by exact @OMAAux_S_mo_400713.main_aux
