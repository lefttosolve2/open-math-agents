import OMAStatements.S_mo_429871
open OMA.S_mo_429871
namespace OMAAux_S_mo_429871

theorem main_aux : ∀ C : Finset (ℤ × ℤ), C.card ≤ 2 → ∀ x : ℤ × ℤ, ¬ IsAliveNext C x  := by
  intro C hC x h
  have le : liveNeighbours C x ≤ C.card := Finset.card_filter_le _ _
  rcases h with ⟨hx, h⟩ | ⟨_, h⟩
  · have : liveNeighbours C x ≤ (C.erase x).card := by
      refine Finset.card_le_card fun y hy => ?_
      rw [Finset.mem_filter] at hy
      exact Finset.mem_erase.mpr ⟨hy.2.1, hy.1⟩
    rw [Finset.card_erase_of_mem hx] at this
    omega
  · omega
end OMAAux_S_mo_429871

theorem OMA.solution : type_of% @OMA.S_mo_429871.main := by exact @OMAAux_S_mo_429871.main_aux
