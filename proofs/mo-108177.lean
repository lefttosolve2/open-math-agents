import OMAStatements.S_mo_108177
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_108177.main := by
  intro K _ n r s A B
  ext v
  simp only [LinearMap.mem_range, Submodule.mem_inf, LinearMap.coe_comp, Function.comp_apply,
    Submodule.coe_subtype, Subtype.exists, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.coe_fst, LinearMap.coe_snd, Prod.exists, sub_eq_zero]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    exact ⟨⟨x, rfl⟩, ⟨y, hxy.symm⟩⟩
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    exact ⟨x, y, hy.symm, rfl⟩
