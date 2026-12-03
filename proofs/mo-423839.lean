import OMAStatements.S_mo_423839
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423839.main) := by
  intro h
  obtain ⟨a, b, hab⟩ := h 3 2 1 (by decide) (by decide) (by decide) (1, -1, -1) (by norm_num)
  have h1 := congrArg Prod.fst hab
  simp at h1
  omega
