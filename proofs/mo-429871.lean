import OMAStatements.S_mo_429871
import Mathlib

/-! Every cell has at most C.card ≤ 2 live neighbours, so no birth; a live cell has at most C.card - 1 ≤ 1 live
neighbours (it is not its own neighbour), so it does not survive. -/

theorem OMA.solution : type_of% @OMA.S_mo_429871.main := by
  intro C hC x hx
  have h1 : OMA.S_mo_429871.liveNeighbours C x ≤ C.card := Finset.card_filter_le _ _
  rcases hx with ⟨hxC, h23⟩ | ⟨_, h3⟩
  · have h2 : OMA.S_mo_429871.liveNeighbours C x ≤ (C.erase x).card := by
      apply Finset.card_le_card
      intro y hy
      rw [Finset.mem_filter] at hy
      exact Finset.mem_erase.mpr ⟨hy.2.1, hy.1⟩
    have h3 := Finset.card_erase_of_mem hxC
    omega
  · omega
