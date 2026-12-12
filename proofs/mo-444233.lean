import OMAStatements.S_mo_444233
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444233.main) := by
  intro h
  obtain ⟨u, v, hu, hv, he⟩ := h 2 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at hu hv he
  omega
