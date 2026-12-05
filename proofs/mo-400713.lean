import OMAStatements.S_mo_400713
import Mathlib

universe u

theorem OMA.adj_ne_zero_400713 {α : Type u} [MetricSpace α] {n : ℕ} (p : Fin n → α) (t : ℝ)
    (a b : Fin n) :
    OMA.S_mo_400713.adjacency p t a b ≠ 0 ↔ a ≠ b ∧ t ≤ dist (p a) (p b) := by
  unfold OMA.S_mo_400713.adjacency
  simp

theorem OMA.key_400713 {α : Type u} [MetricSpace α] {n : ℕ} (p : Fin n → α) (t : ℝ) :
    0 < (OMA.S_mo_400713.adjacency p t * OMA.S_mo_400713.adjacency p t *
        OMA.S_mo_400713.adjacency p t).trace ↔
      ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ t ≤ OMA.S_mo_400713.candidate p i j k := by
  have hA := OMA.adj_ne_zero_400713 p t
  rw [Nat.pos_iff_ne_zero]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    have hk1 := left_ne_zero_of_mul hk
    have hk2 := right_ne_zero_of_mul hk
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk1
    have hj1 := left_ne_zero_of_mul hj
    have hj2 := right_ne_zero_of_mul hj
    rw [hA] at hj1 hj2 hk2
    refine ⟨i, j, k, hj1.1, hj2.1, hk2.1, ?_⟩
    unfold OMA.S_mo_400713.candidate
    exact le_min hj1.2 (le_min hj2.2 hk2.2)
  · rintro ⟨i, j, k, hij, hjk, hki, ht⟩
    unfold OMA.S_mo_400713.candidate at ht
    have ht1 : t ≤ dist (p i) (p j) := ht.trans (min_le_left _ _)
    have ht2 : t ≤ dist (p j) (p k) :=
      ht.trans ((min_le_right _ _).trans (min_le_left _ _))
    have ht3 : t ≤ dist (p k) (p i) :=
      ht.trans ((min_le_right _ _).trans (min_le_right _ _))
    intro h0
    rw [Finset.sum_eq_zero_iff] at h0
    have h1 := h0 i (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff] at h1
    have h2 := h1 k (Finset.mem_univ _)
    rcases mul_eq_zero.mp h2 with h3 | h3
    · rw [Finset.sum_eq_zero_iff] at h3
      have h4 := h3 j (Finset.mem_univ _)
      rcases mul_eq_zero.mp h4 with h5 | h5
      · exact (hA i j).mpr ⟨hij, ht1⟩ h5
      · exact (hA j k).mpr ⟨hjk, ht2⟩ h5
    · exact (hA k i).mpr ⟨hki, ht3⟩ h3

theorem OMA.solution : type_of% @OMA.S_mo_400713.main := by
  intro α _ n p
  refine ⟨fun t => OMA.key_400713 p t, fun hn => ?_⟩
  classical
  let Tri : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter (fun q => q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.2.2 ≠ q.1)
  have hmem : ∀ i j k : Fin n, (i, j, k) ∈ Tri ↔ i ≠ j ∧ j ≠ k ∧ k ≠ i := by
    intro i j k
    simp [Tri]
  have hne : Tri.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), ?_⟩
    rw [hmem]
    simp [Fin.ext_iff]
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image Tri
    (fun q => OMA.S_mo_400713.candidate p q.1 q.2.1 q.2.2) hne
  obtain ⟨i₀, j₀, k₀⟩ := q
  rw [hmem] at hq
  obtain ⟨h1, h2, h3⟩ := hq
  have hT : ∀ t : ℝ, 0 < (OMA.S_mo_400713.adjacency p t * OMA.S_mo_400713.adjacency p t *
        OMA.S_mo_400713.adjacency p t).trace ↔
      t ≤ OMA.S_mo_400713.candidate p i₀ j₀ k₀ := by
    intro t
    rw [OMA.key_400713]
    constructor
    · rintro ⟨i, j, k, hij, hjk, hki, ht⟩
      exact ht.trans (hmax (i, j, k) ((hmem i j k).mpr ⟨hij, hjk, hki⟩))
    · intro ht
      exact ⟨i₀, j₀, k₀, h1, h2, h3, ht⟩
  have hc : OMA.S_mo_400713.candidate p i₀ j₀ k₀ = dist (p i₀) (p j₀) ∨
      OMA.S_mo_400713.candidate p i₀ j₀ k₀ = dist (p j₀) (p k₀) ∨
      OMA.S_mo_400713.candidate p i₀ j₀ k₀ = dist (p k₀) (p i₀) := by
    unfold OMA.S_mo_400713.candidate
    rcases min_choice (dist (p i₀) (p j₀)) (min (dist (p j₀) (p k₀)) (dist (p k₀) (p i₀)))
      with h | h
    · left; exact h
    · rcases min_choice (dist (p j₀) (p k₀)) (dist (p k₀) (p i₀)) with h' | h'
      · right; left; rw [h, h']
      · right; right; rw [h, h']
  rcases hc with h | h | h
  · refine ⟨i₀, j₀, h1, fun t => ?_⟩
    have := hT t
    rw [h] at this
    exact this
  · refine ⟨j₀, k₀, h2, fun t => ?_⟩
    have := hT t
    rw [h] at this
    exact this
  · refine ⟨k₀, i₀, h3, fun t => ?_⟩
    have := hT t
    rw [h] at this
    exact this
