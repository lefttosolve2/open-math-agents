import OMAStatements.S_mo_352320

namespace OMA.P_mo_352320

open Polynomial OMA.S_mo_352320

theorem solution : type_of% @OMA.S_mo_352320.main := by
  constructor
  · simp [fiber]
  · intro s hs
    have hX : X ∈ fiber s := Ideal.subset_span (by simp)
    have hXs : X + C s ∈ fiber s := Ideal.subset_span (by simp)
    have hCs : C s ∈ fiber s := by
      have hsub := (fiber s).sub_mem hXs hX
      simpa using hsub
    have h1 : (1 : ℚ[X]) ∈ fiber s := by
      have hmul := (fiber s).mul_mem_left (C s⁻¹) hCs
      simpa [← map_mul, inv_mul_cancel₀ hs] using hmul
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one

end OMA.P_mo_352320

theorem OMA.solution : type_of% @OMA.S_mo_352320.main :=
  OMA.P_mo_352320.solution
