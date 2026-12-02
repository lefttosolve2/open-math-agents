import OMAStatements.S_mo_312627
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_312627.main := by
  intro K _ I x
  refine ⟨?_, ?_⟩
  · intro h
    have h2 : (Polynomial.X ^ 2 : Polynomial K) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]; simpa [x] using h
    rw [Ideal.mem_span_singleton] at h2
    have := Polynomial.natDegree_le_of_dvd h2 (by simp)
    simp at this
  · have : x * x ^ 2 = Ideal.Quotient.mk I (Polynomial.X ^ 3) := by
      simp only [x, ← map_pow, ← map_mul]; ring_nf
    rw [this, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
