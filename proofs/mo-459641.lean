import OMAStatements.S_mo_459641
import Mathlib

/-!
mo-459641: in the quotient of the function space `X → ℝ` by the subspace of constant functions,
`[u] = [v]` iff `u - v` is constant (https://mathoverflow.net/questions/459641).

Two classes agree iff `u - v` lies in the subspace `C`, which is the range of the linear map
`c ↦ (fun _ => c)`; membership in that range is exactly `∃ c, (fun _ => c) = u - v`, i.e.
`u x - v x = c` for all `x`, by function extensionality.

AI-assisted (Claude). Credit @timlantin.
-/

theorem OMA.solution : type_of% @OMA.S_mo_459641.main := by
  intro X u v C
  rw [Submodule.Quotient.eq]
  simp only [C, LinearMap.mem_range, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun x => (congrFun hc x).symm⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, funext fun x => (hc x).symm⟩
