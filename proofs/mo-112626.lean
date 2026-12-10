import OMAStatements.S_mo_112626
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_112626.main := by
  classical
  intro V G edges hG he
  obtain ⟨C⟩ := hG
  refine ⟨fun v => decide ((C v).val < 2), fun e hmem => ?_⟩
  obtain ⟨h3, hcl⟩ := he e hmem
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 h3
  have a1 : C x ≠ C y := C.valid (hcl (by simp) (by simp) hxy)
  have a2 : C x ≠ C z := C.valid (hcl (by simp) (by simp) hxz)
  have a3 : C y ≠ C z := C.valid (hcl (by simp) (by simp) hyz)
  have b1 : (C x).val ≠ (C y).val := fun h => a1 (Fin.ext h)
  have b2 : (C x).val ≠ (C z).val := fun h => a2 (Fin.ext h)
  have b3 : (C y).val ≠ (C z).val := fun h => a3 (Fin.ext h)
  have c1 := (C x).isLt
  have c2 := (C y).isLt
  have c3 := (C z).isLt
  by_cases hx : (C x).val < 2 <;> by_cases hy : (C y).val < 2 <;> by_cases hz : (C z).val < 2
  all_goals first
    | exact ⟨x, by simp, y, by simp, by simp only [ne_eq, decide_eq_decide]; tauto⟩
    | exact ⟨x, by simp, z, by simp, by simp only [ne_eq, decide_eq_decide]; tauto⟩
    | exact ⟨y, by simp, z, by simp, by simp only [ne_eq, decide_eq_decide]; tauto⟩
    | omega
