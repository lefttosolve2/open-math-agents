import OMAStatements.S_mo_267905
import Mathlib

open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_267905.main := by
  intro A a b c d ha hb hc hd z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rw [Finset.mem_sub]
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨a + a, Finset.add_mem_add ha ha, a + a, Finset.add_mem_add ha ha, by ring⟩
  · exact ⟨a + c, Finset.add_mem_add ha hc, b + c, Finset.add_mem_add hb hc, by ring⟩
  · exact ⟨a + c, Finset.add_mem_add ha hc, a + d, Finset.add_mem_add ha hd, by ring⟩
  · exact ⟨a + c, Finset.add_mem_add ha hc, b + d, Finset.add_mem_add hb hd, by ring⟩
