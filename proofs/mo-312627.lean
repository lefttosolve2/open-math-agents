import OMAStatements.S_mo_312627
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_312627.main := by
  intro K _
  dsimp only
  constructor
  · intro h
    have h2 : (Polynomial.X : Polynomial K) ^ 2 ∈ Ideal.span {(Polynomial.X : Polynomial K) ^ 3} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
      exact h
    rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at h2
    have := h2 2 (by norm_num)
    simp at this
  · rw [← pow_succ', ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
