import OMAStatements.S_arxiv_1905_02246

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_02246.main := by
  intro D L _ _ ι hmax σ hσ hcent a b
  have hinv_center : ∀ z : D, z ∈ Subring.center D → z⁻¹ ∈ Subring.center D := by
    intro z hz
    rw [Subring.mem_center_iff]
    intro d
    by_cases hz0 : z = 0
    · simp [hz0]
    · have hdz : d * z = z * d := Subring.mem_center_iff.1 hz d
      calc
        d * z⁻¹ = z⁻¹ * z * d * z⁻¹ := by rw [inv_mul_cancel₀ hz0, one_mul]
        _ = z⁻¹ * (z * d) * z⁻¹ := by rw [mul_assoc z⁻¹ z d]
        _ = z⁻¹ * (d * z) * z⁻¹ := by rw [hdz]
        _ = z⁻¹ * d * (z * z⁻¹) := by simp only [mul_assoc]
        _ = z⁻¹ * d := by rw [mul_inv_cancel₀ hz0, mul_one]
  have hmoved : ∀ x : L, σ x ≠ x → ι x ∈ Subring.center D := by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro h0
      apply hx
      rw [h0, map_zero]
    have hx1 : x + 1 ≠ 0 := by
      intro h1
      apply hx
      have hxeq : x = -1 := eq_neg_of_add_eq_zero_left h1
      rw [hxeq, map_neg, map_one]
    let c : L := x⁻¹ * σ x
    let d : L := (x + 1)⁻¹ * σ (x + 1)
    have hc : ι c ∈ Subring.center D := hcent x hx0
    have hd : ι d ∈ Subring.center D := hcent (x + 1) hx1
    have hσx : σ x = c * x := by
      dsimp [c]
      field_simp
    have hσx1 : σ (x + 1) = d * (x + 1) := by
      dsimp [d]
      field_simp
    have hrel : (d - c) * x = 1 - d := by
      have hadd : σ (x + 1) = σ x + 1 := by simp
      rw [hσx1, hσx] at hadd
      linear_combination hadd
    have hdc : d - c ≠ 0 := by
      intro h0
      have hcd : d = c := sub_eq_zero.1 h0
      rw [h0, zero_mul] at hrel
      have hd1 : d = 1 := (sub_eq_zero.1 hrel.symm).symm
      apply hx
      rw [hσx, ← hcd, hd1, one_mul]
    have hx_expr : x = (1 - d) * (d - c)⁻¹ := by
      calc
        x = (d - c)⁻¹ * ((d - c) * x) := by rw [← mul_assoc, inv_mul_cancel₀ hdc, one_mul]
        _ = (1 - d) * (d - c)⁻¹ := by rw [hrel, mul_comm]
    rw [hx_expr, map_mul, map_sub, map_one, map_inv₀, map_sub]
    exact (Subring.center D).mul_mem
      ((Subring.center D).sub_mem (Subring.center D).one_mem hd)
      (hinv_center _ ((Subring.center D).sub_mem hd hc))
  have hall : ∀ y : L, ι y ∈ Subring.center D := by
    obtain ⟨x0, hx0⟩ := hσ
    have hx0_cent : ι x0 ∈ Subring.center D := hmoved x0 hx0
    intro y
    by_cases hy : σ y = y
    · have hsum : σ (x0 + y) ≠ x0 + y := by
        rw [map_add, hy]
        intro h
        exact hx0 (add_right_cancel h)
      have hxy := hmoved (x0 + y) hsum
      rw [map_add] at hxy
      rw [← add_sub_cancel_left (ι x0) (ι y)]
      exact (Subring.center D).sub_mem hxy hx0_cent
    · exact hmoved y hy
  have ha_range : a ∈ Set.range ι := hmax a fun y => Subring.mem_center_iff.1 (hall y) a
  obtain ⟨y, rfl⟩ := ha_range
  exact (Subring.mem_center_iff.1 (hall y) b).symm
