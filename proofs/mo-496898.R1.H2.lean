import OMAReductions.R_mo_496898_R1

theorem OMA.solution : OMA.R_mo_496898_R1.H2 := by
  intro p hp
  let residues := (Finset.Ico 2 p).image (fun k => k.factorial % p)
  have hcard : (insert 0 residues).card < (Finset.range p).card := by
    have hle : residues.card ≤ p - 2 := by
      calc
        residues.card ≤ (Finset.Ico 2 p).card := Finset.card_image_le
        _ = p - 2 := Nat.card_Ico 2 p
    have htwo := hp.two_le
    rw [Finset.card_range]
    exact (Finset.card_insert_le 0 residues).trans_lt (by omega)
  obtain ⟨c, hc, hmissing⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨⟨c, Finset.mem_range.mp hc⟩, ?_⟩
  intro n heq
  apply hmissing
  change (n + 2).factorial % p = c at heq
  rw [← heq]
  by_cases hlt : n + 2 < p
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨n + 2, Finset.mem_Ico.mpr ⟨by omega, hlt⟩, rfl⟩)
  · have hdiv : p ∣ (n + 2).factorial := Nat.dvd_factorial hp.pos (Nat.le_of_not_gt hlt)
    rw [Nat.mod_eq_zero_of_dvd hdiv]
    exact Finset.mem_insert_self 0 residues
