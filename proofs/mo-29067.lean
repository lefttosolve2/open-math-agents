import OMAStatements.S_mo_29067

open OMA.S_mo_29067

theorem OMA.solution : type_of% @OMA.S_mo_29067.main := by
  intro X _ _ _ _ f hc hs hi
  obtain ⟨a, ha⟩ := hs 0
  obtain ⟨b, hb⟩ := hs 1
  have hab : a ≠ b := by
    intro h
    rw [h, hb] at ha
    omega
  have hopen (x : X) : IsOpen ({x} : Set X) := by
    have heq : f ⁻¹' {f x} = {x} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hi.eq_iff]
    rw [← heq]
    exact hc.isOpen_preimage _ (isOpen_discrete _)
  have contra (x y : X) (hxy : x < y) : False := by
    have hmem : ({x} : Set X) ∈ nhdsWithin x (Set.Ioi x) :=
      Filter.mem_inf_of_left ((hopen x).mem_nhds (Set.mem_singleton x))
    obtain ⟨z, hxz, hz⟩ := (nhdsGT_basis_Ioc_of_exists_gt ⟨y, hxy⟩).mem_iff.mp hmem
    exact (ne_of_gt hxz) (hz ⟨hxz, le_rfl⟩)
  exact (lt_or_gt_of_ne hab).elim (contra a b) (contra b a)
