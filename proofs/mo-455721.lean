import OMAStatements.S_mo_455721
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455721.main := by
  have hb : OMA.S_mo_455721.ballOne = {(0,0),(1,0),(-1,0),(0,1),(0,-1)} := by
    simp only [OMA.S_mo_455721.ballOne, OMA.S_mo_455721.generators, OMA.S_mo_455721.inverse,
      Finset.image_insert, Finset.image_singleton]
    norm_num
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hc : OMA.S_mo_455721.ballOne.card = 5 := by
    rw [hb]
    rfl
  refine ⟨?_, hc, ?_⟩
  · intro s hs
    simp only [OMA.S_mo_455721.generators, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> simp [OMA.S_mo_455721.mul, OMA.S_mo_455721.inverse]
  · rw [hc]; norm_num
