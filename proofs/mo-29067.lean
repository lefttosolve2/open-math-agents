import OMAStatements.S_mo_29067

theorem OMA.solution : type_of% @OMA.S_mo_29067.main := by
  intro X _ _ _ _ f hf hsurj hinj
  obtain ⟨x₀, hx₀⟩ := hsurj 0
  obtain ⟨x₁, hx₁⟩ := hsurj 1
  have hne : x₀ ≠ x₁ := by
    intro h
    rw [h, hx₁] at hx₀
    omega
  have hex : ∃ a b : X, a < b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x₀, x₁, h⟩
    · exact ⟨x₁, x₀, h⟩
  obtain ⟨a, b, hab⟩ := hex
  obtain ⟨y, hay, hyb⟩ := exists_between hab
  have hpre : f ⁻¹' ({f y} : Set ℕ) = {y} := by
    ext z
    simp [hinj.eq_iff]
  have hopen : IsOpen ({y} : Set X) := by
    rw [← hpre]
    exact hf.isOpen_preimage {f y} (isOpen_discrete _)
  have hnhds : ({y} : Set X) ∈ nhds y := hopen.mem_nhds (Set.mem_singleton y)
  obtain ⟨l, u, ⟨hly, hyu⟩, hsub⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨a, hay⟩ ⟨b, hyb⟩).mp hnhds
  obtain ⟨z, hlz, hzy⟩ := exists_between hly
  have hzmem : z ∈ Set.Ioo l u := ⟨hlz, lt_trans hzy hyu⟩
  have hzeq : z = y := Set.mem_singleton_iff.mp (hsub hzmem)
  exact ne_of_lt hzy hzeq
