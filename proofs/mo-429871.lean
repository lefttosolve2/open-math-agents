import OMAStatements.S_mo_429871
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429871.main := by
  intro C hC x h
  unfold OMA.S_mo_429871.IsAliveNext at h
  have hsub : (C.filter (fun y => y ≠ x ∧ |y.1 - x.1| ≤ 1 ∧ |y.2 - x.2| ≤ 1)) ⊆ C.erase x := by
    intro y hy
    rw [Finset.mem_filter] at hy
    exact Finset.mem_erase.mpr ⟨hy.2.1, hy.1⟩
  have h1 : OMA.S_mo_429871.liveNeighbours C x ≤ (C.erase x).card := by
    unfold OMA.S_mo_429871.liveNeighbours
    exact Finset.card_le_card hsub
  have h2 : OMA.S_mo_429871.liveNeighbours C x ≤ C.card := by
    unfold OMA.S_mo_429871.liveNeighbours
    exact Finset.card_filter_le _ _
  rcases h with ⟨hx, h⟩ | ⟨hx, h⟩
  · have h3 : (C.erase x).card = C.card - 1 := Finset.card_erase_of_mem hx
    omega
  · omega
