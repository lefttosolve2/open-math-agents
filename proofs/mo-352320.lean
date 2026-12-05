import OMAStatements.S_mo_352320
open OMA.S_mo_352320
open Polynomial
namespace OMAAux_S_mo_352320
open Polynomial
theorem main_aux : fiber 0 = Ideal.span ({X} : Set ℚ[X]) ∧
  ∀ s : ℚ, s ≠ 0 → fiber s = ⊤  := by
  constructor
  · unfold fiber
    rw [map_zero, add_zero, Set.pair_eq_singleton]
  · intro s hs
    unfold fiber
    rw [Ideal.eq_top_iff_one]
    have h1 : (C s : ℚ[X]) ∈ Ideal.span ({X, X + C s} : Set ℚ[X]) := by
      have a : (X : ℚ[X]) ∈ Ideal.span ({X, X + C s} : Set ℚ[X]) := Ideal.subset_span (by simp)
      have b : (X + C s : ℚ[X]) ∈ Ideal.span ({X, X + C s} : Set ℚ[X]) := Ideal.subset_span (by simp)
      simpa using sub_mem b a
    have := Ideal.mul_mem_left _ (C s⁻¹) h1
    rwa [← C_mul, inv_mul_cancel₀ hs, C_1] at this
end OMAAux_S_mo_352320

theorem OMA.solution : type_of% @OMA.S_mo_352320.main := by exact @OMAAux_S_mo_352320.main_aux
