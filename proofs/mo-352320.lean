import OMAStatements.S_mo_352320

open OMA.S_mo_352320

namespace OMA.P_mo_352320
end OMA.P_mo_352320

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_352320.main := by
  constructor
  · simp [fiber]
  · intro s hs
    rw [fiber, Ideal.eq_top_iff_one]
    have h1 : (X + C s : ℚ[X]) - X ∈ Ideal.span {X, X + C s} :=
      Ideal.sub_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have h2 : C s⁻¹ * ((X + C s : ℚ[X]) - X) ∈ Ideal.span {X, X + C s} :=
      Ideal.mul_mem_left _ _ h1
    have h3 : C s⁻¹ * ((X + C s : ℚ[X]) - X) = 1 := by
      rw [add_sub_cancel_left, ← C_mul, inv_mul_cancel₀ hs, C_1]
    rwa [h3] at h2
