import OMAStatements.S_mo_275039
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275039.main) := by
  rintro ⟨n, _, _, _, A, -, -, -, h⟩
  refine h ∅ 0 id id isOpen_empty (fun y hy => hy.elim) ⟨contDiff_id.contDiffOn, contDiff_id.contDiffOn,
    ⟨fun x _ => rfl, fun x _ => rfl⟩, fun x _ => ?_⟩
  rw [fderiv_id]
  simp only [ContinuousLinearMap.coe_id, LinearMap.toMatrix'_id]
  exact one_mem _
