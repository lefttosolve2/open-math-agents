import OMAStatements.S_mo_321849
open OMA.S_mo_321849
namespace OMAAux_S_mo_321849

theorem main_aux :
    let I : Ideal (Polynomial ℂ) := Ideal.span {Polynomial.X^2}
    let x := Ideal.Quotient.mk I Polynomial.X
    x ≠ 0 ∧ x^2 = 0  := by
  intro I x
  refine ⟨fun h => ?_, ?_⟩
  · rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    have := Polynomial.natDegree_le_of_dvd h Polynomial.X_ne_zero
    simp at this
  · show (Ideal.Quotient.mk I Polynomial.X)^2 = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
end OMAAux_S_mo_321849

theorem OMA.solution : type_of% @OMA.S_mo_321849.main := by exact @OMAAux_S_mo_321849.main_aux
