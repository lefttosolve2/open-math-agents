import OMAStatements.S_mo_429871

theorem OMA.solution : type_of% @OMA.S_mo_429871.main := by
  intro C hC x
  have hle : OMA.S_mo_429871.liveNeighbours C x ≤ C.card := Finset.card_filter_le _ _
  have hle2 : x ∈ C → OMA.S_mo_429871.liveNeighbours C x < C.card := by
    intro hx
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have := h hx
    simp at this
  unfold OMA.S_mo_429871.IsAliveNext
  intro h
  rcases h with ⟨hx, h | h⟩ | ⟨_, h⟩
  · have := hle2 hx; omega
  · have := hle2 hx; omega
  · omega
