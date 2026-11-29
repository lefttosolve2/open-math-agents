import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R3
-- Credit: @defvs
-- H1 := ∀ F : MvPolynomial (Fin 2) ℝ, ∀ p q v1 v2 w : ℝ²,     eval (fun i => p i) F ≠ 0 → eval (fun i => q i) F ≠ 0 → p ≠ q →     eval (fun i => v1 i) F = 0 → eval (fun i => v2 i) F = 0 → eval (fun i => w i) F = 0 →     w ≠ v1 → w ≠ v2 → w ∉ line[ℝ, p, q] →     w ∈ line[ℝ, p, v1] → w ∈ line[ℝ, q, v2] →     v1 ≠ v2 ∧ v1 ∉ line[ℝ, p, q] ∧ v2 ∉ line[ℝ, p, q]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R3.H1 := by
  intro F p q v1 v2 w hp hq hpq h1 h2 hw hw1 hw2 hwpq hwp hwq
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have hc1 := collinear_insert_of_mem_affineSpan_pair hwp
    have hc2 := collinear_insert_of_mem_affineSpan_pair hwq
    have hpw : p ∈ line[ℝ, w, v1] :=
      hc1.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hw1
    have hqw : q ∈ line[ℝ, w, v1] :=
      hc2.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hw1
    have hc := collinear_insert_insert_of_mem_affineSpan_pair hpw hqw
    exact hwpq (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq)
  · intro hv
    have hle : line[ℝ, p, v1] ≤ line[ℝ, p, q] :=
      affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ p q) hv
    exact hwpq (hle hwp)
  · intro hv
    have hle : line[ℝ, q, v2] ≤ line[ℝ, p, q] :=
      affineSpan_pair_le_of_mem_of_mem (right_mem_affineSpan_pair ℝ p q) hv
    exact hwpq (hle hwq)
