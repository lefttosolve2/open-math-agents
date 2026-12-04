import OMAStatements.S_mo_400713
import Mathlib

open OMA.S_mo_400713

namespace OMA.X_mo_400713

theorem part1 {α : Type*} [MetricSpace α] {n : ℕ} (p : Fin n → α) (t : ℝ) :
    0 < (adjacency p t * adjacency p t * adjacency p t).trace ↔
      ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ t ≤ candidate p i j k := by
  classical
  have hA : ∀ i j, 0 < adjacency p t i j ↔ i ≠ j ∧ t ≤ dist (p i) (p j) := by
    intro i j
    unfold adjacency
    split_ifs with h <;> simp [h]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_pos_iff]
  simp only [Finset.mem_univ, true_and, Finset.sum_pos_iff,
    candidate, le_min_iff]
  constructor
  · rintro ⟨i, k, j, h⟩
    rw [Nat.pos_iff_ne_zero, mul_ne_zero_iff, mul_ne_zero_iff] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨a1, b1⟩ := (hA i j).mp (Nat.pos_of_ne_zero h1)
    obtain ⟨a2, b2⟩ := (hA j k).mp (Nat.pos_of_ne_zero h2)
    obtain ⟨a3, b3⟩ := (hA k i).mp (Nat.pos_of_ne_zero h3)
    exact ⟨i, j, k, a1, a2, a3, b1, b2, b3⟩
  · rintro ⟨i, j, k, a1, a2, a3, b1, b2, b3⟩
    refine ⟨i, k, j, ?_⟩
    exact Nat.mul_pos (Nat.mul_pos ((hA i j).mpr ⟨a1, b1⟩) ((hA j k).mpr ⟨a2, b2⟩))
      ((hA k i).mpr ⟨a3, b3⟩)

end OMA.X_mo_400713

open OMA.X_mo_400713 in
theorem OMA.solution : type_of% @OMA.S_mo_400713.main := by
  intro α _ n p
  refine ⟨fun t => part1 p t, fun hn => ?_⟩
  classical
  set T := (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
    fun x => x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2 ∧ x.2.2 ≠ x.1 with hT
  have hne : T.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), ?_⟩
    simp [hT, Fin.ext_iff]
  obtain ⟨⟨i, j, k⟩, hmem, hmax⟩ := Finset.exists_max_image T
    (fun x => candidate p x.1 x.2.1 x.2.2) hne
  simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  obtain ⟨hij, hjk, hki⟩ := hmem
  have hm : ∀ t, (∃ a b c, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ t ≤ candidate p a b c) ↔
      t ≤ candidate p i j k := by
    intro t
    constructor
    · rintro ⟨a, b, c, h1, h2, h3, h⟩
      exact h.trans (hmax (a, b, c) (by simp [hT, h1, h2, h3]))
    · intro h; exact ⟨i, j, k, hij, hjk, hki, h⟩
  -- the minimum of three distances is one of them
  have hpair : ∃ a b : Fin n, a ≠ b ∧ candidate p i j k = dist (p a) (p b) := by
    unfold candidate
    rcases min_choice (dist (p i) (p j)) (min (dist (p j) (p k)) (dist (p k) (p i))) with h | h
    · exact ⟨i, j, hij, h⟩
    · rw [h]
      rcases min_choice (dist (p j) (p k)) (dist (p k) (p i)) with h' | h'
      · exact ⟨j, k, hjk, h'⟩
      · exact ⟨k, i, hki, h'⟩
  obtain ⟨a, b, hab, hc⟩ := hpair
  refine ⟨a, b, hab, fun t => ?_⟩
  show 0 < (adjacency p t * adjacency p t * adjacency p t).trace ↔ _
  rw [part1, hm, hc]
