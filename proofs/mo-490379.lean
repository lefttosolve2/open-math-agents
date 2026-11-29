import OMAStatements.S_mo_490379

open Polynomial OMA.S_mo_490379

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490379.main) := by
  intro h
  let f : ℤ[X] := X + C 1
  let g : ℤ[X] := C 2 * X
  have hf : f.natDegree = 1 := by exact natDegree_X_add_C 1
  have hg : g.natDegree = 1 := by
    simp [g]
  obtain ⟨R, hR, hnt, hc⟩ := h f g (by omega) (by omega)
  letI := hR
  letI := hnt
  have e := hc 0
  have e' : (1 : R) = 2 := by
    simpa [f, g, realize, Function.comp_apply, eval₂_add, eval₂_mul] using e
  have hcancel : (1 : R) + 0 = 1 + 1 := by
    simpa only [add_zero, one_add_one_eq_two] using e'
  exact one_ne_zero (add_left_cancel hcancel).symm