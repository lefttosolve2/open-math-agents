import OMAReductions.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1

-- Step opg-subgraph-of-large-average-degree-and-large-average-degree.R1.H1: hypothesis H1 of reduction opg-subgraph-of-large-average-degree-and-large-average-degree.R1
-- Credit: @simonchenjh98

theorem OMA.solution : OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1.H1 := by
  unfold OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1.H1
  intro h g k hg hk
  obtain ⟨d, hd⟩ := h g k hg hk
  refine ⟨max d 1, ?_⟩
  intro V _ G hdeg
  have hd1 : (1 : ℝ) ≤ ((max d 1 : ℕ) : ℝ) := by exact_mod_cast (le_max_right d 1)
  have hVpos : 0 < Fintype.card V := by
    by_contra h0
    have hV0 : Fintype.card V = 0 := by omega
    rw [hV0, Nat.cast_zero, div_zero] at hdeg
    linarith
  have hVR : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hVpos
  have hmulR : ((max d 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hdeg (le_of_lt hVR)
    rwa [div_mul_cancel₀ _ (ne_of_gt hVR)] at hm
  have hmulN_cast : (((max d 1) * Fintype.card V : ℕ) : ℝ) ≤ ((2 * G.edgeSet.ncard : ℕ) : ℝ) := by
    push_cast
    exact hmulR
  have hmulN : max d 1 * Fintype.card V ≤ 2 * G.edgeSet.ncard := (Nat.cast_le (α := ℝ)).mp hmulN_cast
  have hdN : d * Fintype.card V ≤ 2 * G.edgeSet.ncard :=
    le_trans (Nat.mul_le_mul_right (Fintype.card V) (le_max_left d 1)) hmulN
  obtain ⟨H, hne, hkH, hgirth⟩ := hd V G hdN
  refine ⟨H, hne, ?_, hgirth⟩
  have hHpos : 0 < H.verts.ncard := (Set.ncard_pos (Set.toFinite H.verts)).mpr hne
  have hHR : (0 : ℝ) < (H.verts.ncard : ℝ) := by exact_mod_cast hHpos
  have hkHR := (Nat.cast_le (α := ℝ)).mpr hkH
  push_cast at hkHR
  refine le_of_mul_le_mul_right ?_ hHR
  rw [div_mul_cancel₀ _ (ne_of_gt hHR)]
  exact hkHR
