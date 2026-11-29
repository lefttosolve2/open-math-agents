import OMAStatements.S_mo_267905
import Mathlib

open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_267905.main := by
  intro A a b c d ha hb hc hd x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have := Finset.sub_mem_sub (Finset.add_mem_add ha ha) (Finset.add_mem_add ha ha)
    rwa [sub_self] at this
  · have := Finset.sub_mem_sub (Finset.add_mem_add ha hc) (Finset.add_mem_add hb hc)
    rwa [show a + c - (b + c) = a - b by ring] at this
  · have := Finset.sub_mem_sub (Finset.add_mem_add ha hc) (Finset.add_mem_add ha hd)
    rwa [show a + c - (a + d) = c - d by ring] at this
  · have := Finset.sub_mem_sub (Finset.add_mem_add ha hc) (Finset.add_mem_add hb hd)
    rwa [show a + c - (b + d) = a + c - b - d by ring] at this
