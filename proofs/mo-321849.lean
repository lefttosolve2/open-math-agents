import OMAStatements.S_mo_321849
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321849.main := by
  intro I x
  refine ⟨?_, ?_⟩
  · intro h
    have hmem : (Polynomial.X : Polynomial ℂ) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h
    have hdvd : (Polynomial.X : Polynomial ℂ) ^ 2 ∣ Polynomial.X :=
      Ideal.mem_span_singleton.mp hmem
    have h1 := (Polynomial.X_pow_dvd_iff.mp hdvd) 1 (by norm_num)
    simp at h1
  · show Ideal.Quotient.mk I Polynomial.X ^ 2 = 0
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
