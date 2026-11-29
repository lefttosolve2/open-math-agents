import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro S T' hT' t ht
  let p1 : EuclideanSpace ℝ (Fin 2) := t.1
  let p2 : EuclideanSpace ℝ (Fin 2) := t.2.1
  let p3 : EuclideanSpace ℝ (Fin 2) := t.2.2
  have hx := hT' t ht
  have h12 : p1 0 ≠ p2 0 := hx.1
  have h13 : p1 0 ≠ p3 0 := hx.2.1
  have h23 : p2 0 ≠ p3 0 := hx.2.2.1
  have hcol : Collinear ℝ ({p1, p2, p3} : Set (EuclideanSpace ℝ (Fin 2))) := hx.2.2.2
  have hne12 : p1 ≠ p2 := by
    intro h
    apply h12
    rw [h]
  have hp3line : p3 ∈ line[ℝ, p1, p2] := by
    exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne12
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp3line
  obtain ⟨r, hr⟩ := hp3line
  have hr' : p3 = (1 - r) • p1 + r • p2 := by
    rw [← hr, AffineMap.lineMap_apply_module]
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · intro hr0
    apply h13
    rw [hr', hr0]
    simp
  · intro hr1
    apply h23
    rw [hr', hr1]
    simp
  · simpa [p1, p2, p3] using hr'
  · have hcoord := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 0) hr'
    simp [WithLp.ofLp_add, WithLp.ofLp_smul] at hcoord
    have hden : p2 0 - p1 0 ≠ 0 := by
      intro h
      apply h12
      linarith
    change r = (p3.ofLp 0 - p1.ofLp 0) / (p2.ofLp 0 - p1.ofLp 0)
    field_simp [hden]
    nlinarith
