import OMAStatements.S_mse_2046602
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2046602.main := by
  intro G _ H K _ _
  refine ⟨H ⊔ K, fun x => ?_⟩
  have hx := Subgroup.mul_normal H K
  rw [← SetLike.mem_coe, hx, Set.mem_mul]
  constructor
  · rintro ⟨h, hh, k, hk, e⟩
    exact ⟨h, hh, k, hk, e.symm⟩
  · rintro ⟨h, hh, k, hk, e⟩
    exact ⟨h, hh, k, hk, e.symm⟩
