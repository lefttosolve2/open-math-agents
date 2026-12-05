import OMAStatements.S_mo_349626
import Mathlib

-- Counterexample: c n = r n = n + 1.  The union is the open right half plane
-- together with the origin, which is not locally compact at the origin.

theorem OMA.aux_nested_349626 (n : ℕ) :
    OMA.S_mo_349626.circleDisk ((n : ℝ) + 1) ((n : ℝ) + 1) ⊆
      OMA.S_mo_349626.circleDisk (((n + 1 : ℕ) : ℝ) + 1) (((n + 1 : ℕ) : ℝ) + 1) := by
  intro p hp
  simp only [OMA.S_mo_349626.circleDisk, Set.mem_setOf_eq] at hp ⊢
  push_cast
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hx : 0 ≤ p.1 := by
    by_contra hneg
    push_neg at hneg
    nlinarith [sq_nonneg p.1, sq_nonneg p.2,
      mul_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) (neg_pos.mpr hneg)]
  nlinarith

theorem OMA.aux_mem_349626 (t s : ℝ) (ht : 0 < t) :
    (t, s) ∈ ⋃ n : ℕ, OMA.S_mo_349626.circleDisk ((n : ℝ) + 1) ((n : ℝ) + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((t ^ 2 + s ^ 2) / (2 * t))
  rw [div_lt_iff₀ (by positivity)] at hn
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  simp only [OMA.S_mo_349626.circleDisk, Set.mem_setOf_eq]
  nlinarith

theorem OMA.aux_not_mem_349626 (s : ℝ) (hs : s ≠ 0) :
    ((0 : ℝ), s) ∉ ⋃ n : ℕ, OMA.S_mo_349626.circleDisk ((n : ℝ) + 1) ((n : ℝ) + 1) := by
  intro hmem
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
  simp only [OMA.S_mo_349626.circleDisk, Set.mem_setOf_eq] at hn
  have h1 : s ^ 2 ≤ 0 := by nlinarith
  have h2 : s ^ 2 = 0 := le_antisymm h1 (sq_nonneg s)
  exact hs ((pow_eq_zero_iff two_ne_zero).mp h2)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_349626.main) := by
  intro h
  have hW := h (fun n => (n : ℝ) + 1) (fun n => (n : ℝ) + 1) (fun n => by positivity)
    (fun n => OMA.aux_nested_349626 n)
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈
      ⋃ n : ℕ, OMA.S_mo_349626.circleDisk ((n : ℝ) + 1) ((n : ℝ) + 1) := by
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    simp [OMA.S_mo_349626.circleDisk]
  obtain ⟨K, hK, hKn⟩ := hW.exists_compact_mem_nhds ⟨(0, 0), h0⟩
  rw [mem_nhds_subtype] at hKn
  obtain ⟨t, ht, htK⟩ := hKn
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
  have hclosed : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
  have hmem : ((0 : ℝ), ε / 2) ∈ Subtype.val '' K := by
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro δ hδ
    have hτ : 0 < min δ ε / 2 := by positivity
    have hτδ : min δ ε / 2 < δ := by
      have := min_le_left δ ε
      linarith
    have hτε : min δ ε / 2 < ε := by
      have := min_le_right δ ε
      linarith
    refine ⟨(min δ ε / 2, ε / 2), ?_, ?_⟩
    · have hS := OMA.aux_mem_349626 (min δ ε / 2) (ε / 2) hτ
      refine ⟨⟨_, hS⟩, htK ?_, rfl⟩
      show ((min δ ε / 2, ε / 2) : ℝ × ℝ) ∈ t
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor
      · simp only [Real.dist_eq, sub_zero]
        rw [abs_of_pos hτ]
        exact hτε
      · simp only [Real.dist_eq, sub_zero]
        rw [abs_of_pos (by positivity)]
        linarith
    · rw [Prod.dist_eq, max_lt_iff]
      constructor
      · simp only [Real.dist_eq, zero_sub, abs_neg]
        rw [abs_of_pos hτ]
        exact hτδ
      · simp only [dist_self]
        exact hδ
  obtain ⟨q, _, hq⟩ := hmem
  have hq2 := q.2
  rw [hq] at hq2
  exact OMA.aux_not_mem_349626 (ε / 2) (by positivity) hq2
