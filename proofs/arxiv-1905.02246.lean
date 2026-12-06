import OMAStatements.S_arxiv_1905_02246

private theorem moved_mem {L : Type*} [Field L] (F : Subfield L) (σ : L ≃+* L)
    (h : ∀ x : L, x ≠ 0 → x⁻¹ * σ x ∈ F) {x : L} (hx : σ x ≠ x) : x ∈ F := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hx σ.map_zero
  have hx1 : x + 1 ≠ 0 := by
    intro he
    have hs := congrArg σ he
    rw [map_add, map_one, map_zero] at hs
    exact hx (add_right_cancel (hs.trans he.symm))
  let r := x⁻¹ * σ x
  let s := (x + 1)⁻¹ * σ (x + 1)
  have hr := h x hx0
  have hs := h (x + 1) hx1
  have hxr : x * r = σ x := by dsimp [r]; rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
  have hxs : (x + 1) * s = σ x + 1 := by
    dsimp [s]
    rw [← mul_assoc, mul_inv_cancel₀ hx1, one_mul, map_add, map_one]
  have he : (x + 1) * (r - s) = r - 1 := by
    rw [mul_sub, add_mul, hxr, hxs, one_mul]
    ring
  have hrs : r - s ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at he
    have he' : r = 1 := sub_eq_zero.mp he.symm
    rw [he', mul_one] at hxr
    exact hx hxr.symm
  have hmem : (r - 1) / (r - s) ∈ F :=
    F.div_mem (F.sub_mem hr F.one_mem) (F.sub_mem hr hs)
  rw [← he, mul_div_cancel_right₀ _ hrs] at hmem
  simpa using F.sub_mem hmem F.one_mem

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_02246.main := by
  intro D L _ _ ι hmax σ ⟨a, ha⟩ hr
  let F : Subfield L :=
    { (Subring.center D).comap ι with
      inv_mem' := by
        intro x hx
        change ι x ∈ Subring.center D at hx
        change ι x⁻¹ ∈ Subring.center D
        rw [map_inv₀]
        exact Set.inv_mem_center hx }
  have hF (x : L) (hx : x ≠ 0) : x⁻¹ * σ x ∈ F := hr x hx
  have haF := moved_mem F σ hF ha
  have hall (x : L) : x ∈ F := by
    by_cases hx : σ x = x
    · have hne : σ (x + a) ≠ x + a := by
        rw [map_add, hx]
        exact fun he => ha (add_left_cancel he)
      simpa using F.sub_mem (moved_mem F σ hF hne) haF
    · exact moved_mem F σ hF hx
  have hcenter (x : L) : ι x ∈ Subring.center D := hall x
  intro a b
  obtain ⟨x, rfl⟩ := hmax a fun x => Subring.mem_center_iff.mp (hcenter x) a
  exact (Subring.mem_center_iff.mp (hcenter x) b).symm
