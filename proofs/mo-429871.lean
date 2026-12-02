import OMAStatements.S_mo_429871

theorem OMA.solution : type_of% @OMA.S_mo_429871.main := by
  intro C hC x hx
  unfold OMA.S_mo_429871.IsAliveNext at hx
  have h1 : OMA.S_mo_429871.liveNeighbours C x ≤ C.card := Finset.card_filter_le _ _
  rcases hx with ⟨hxC, h2⟩ | ⟨_, h3⟩
  · have h4 : OMA.S_mo_429871.liveNeighbours C x ≤ (C.erase x).card := by
      unfold OMA.S_mo_429871.liveNeighbours
      apply Finset.card_le_card
      intro y hy
      rw [Finset.mem_filter] at hy
      exact Finset.mem_erase.mpr ⟨hy.2.1, hy.1⟩
    rw [Finset.card_erase_of_mem hxC] at h4
    omega
  · omega
