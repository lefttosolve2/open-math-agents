import OMAStatements.S_mo_29067

theorem OMA.solution : type_of% @OMA.S_mo_29067.main := by
  intro X _ _ _ _ f hcont hsurj hinj
  obtain ⟨x0, hx0⟩ := hsurj 0
  obtain ⟨x1, hx1⟩ := hsurj 1
  have hne : x0 ≠ x1 := by
    intro h; subst h; rw [hx0] at hx1; norm_num at hx1
  have hsing : ∀ x : X, IsOpen ({x} : Set X) := by
    intro x
    have hpre : f ⁻¹' ({f x} : Set ℕ) = {x} := by
      ext y; simp [hinj.eq_iff]
    rw [← hpre]
    exact isOpen_discrete ({f x} : Set ℕ) |>.preimage hcont
  obtain ⟨y, hy⟩ := hsurj 2
  -- Pick middle element of {x0, x1, y} so it has elements strictly below and strictly above it
  have hmid : ∃ a m b : X, a < m ∧ m < b := by
    have hne02 : x0 ≠ y := fun h => by subst h; rw [hx0] at hy; norm_num at hy
    have hne12 : x1 ≠ y := fun h => by subst h; rw [hx1] at hy; norm_num at hy
    rcases lt_or_gt_of_ne hne with h01 | h10
    · rcases lt_or_gt_of_ne hne02 with h02 | h20
      · rcases lt_or_gt_of_ne hne12 with h12 | h21
        · exact ⟨x0, x1, y, h01, h12⟩
        · exact ⟨x0, y, x1, h02, h21⟩
      · exact ⟨y, x0, x1, h20, h01⟩
    · rcases lt_or_gt_of_ne hne12 with h12 | h21
      · rcases lt_or_gt_of_ne hne02 with h02 | h20
        · exact ⟨x1, x0, y, h10, h02⟩
        · exact ⟨x1, y, x0, h12, h20⟩
      · exact ⟨y, x1, x0, h21, h10⟩
  rcases hmid with ⟨a, m, b, ham, hmb⟩
  have hm_nhds : ({m} : Set X) ∈ nhds m := (hsing m).mem_nhds rfl
  rw [mem_nhds_iff_exists_Ioo_subset' ⟨a, ham⟩ ⟨b, hmb⟩] at hm_nhds
  rcases hm_nhds with ⟨l, u, ⟨hlm, hmu⟩, hsub⟩
  obtain ⟨z, hlz, hzm⟩ := exists_between hlm
  have hzmem : z ∈ ({m} : Set X) := hsub ⟨hlz, lt_trans hzm hmu⟩
  exact ne_of_lt hzm hzmem
