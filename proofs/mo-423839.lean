import OMAStatements.S_mo_423839
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423839.main) := by
  intro h
  obtain ⟨a, b, hab⟩ := h 2 2 1 (by norm_num) (by decide) (by decide) (1, -1, 0) (by norm_num)
  have h1 := congrArg Prod.fst hab
  simp only at h1
  omega
