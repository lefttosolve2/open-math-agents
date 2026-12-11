import OMAStatements.S_mo_170341

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_170341.main) := fun ⟨ev, rhs, hc, h⟩ => by
  have := (h 1 0 (C 1) (C 1) (by simp) (by simp) (by simp) (by simp)).trans
    (h 1 0 (C 1) (C 2) (by simp) (by simp) (by norm_num) (by simp)).symm
  rw [hc 1 1 (by norm_num), hc 2 1 (by norm_num)] at this
  norm_num at this
