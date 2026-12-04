import OMAStatements.S_mo_352320
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352320.main := by
  refine ⟨?_, ?_⟩
  · simp [OMA.S_mo_352320.fiber]
  · intro s hs
    rw [Ideal.eq_top_iff_one]
    have h1 : (Polynomial.X + Polynomial.C s : Polynomial ℚ) ∈ OMA.S_mo_352320.fiber s :=
      Ideal.subset_span (by simp)
    have h2 : (Polynomial.X : Polynomial ℚ) ∈ OMA.S_mo_352320.fiber s :=
      Ideal.subset_span (by simp)
    have h3 := Ideal.mul_mem_left _ (Polynomial.C s⁻¹) (Ideal.sub_mem _ h1 h2)
    have h4 : (Polynomial.C s⁻¹ * (Polynomial.X + Polynomial.C s - Polynomial.X) : Polynomial ℚ) = 1 := by
      rw [add_sub_cancel_left, ← Polynomial.C_mul, inv_mul_cancel₀ hs, Polynomial.C_1]
    rw [h4] at h3
    exact h3
