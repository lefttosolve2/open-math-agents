import OMAStatements.S_mo_364927
open scoped NumberField

open Ideal

theorem OMA.solution : type_of% @OMA.S_mo_364927.main := by
  intro K _ _ a
  constructor
  · intro hp
    by_cases h : a = 0
    · exact Or.inl h
    · right
      refine ⟨span {a}, hp, ?_, subset_span (Set.mem_singleton a), (absNorm_span_singleton a).symm⟩
      simpa using h
  · rintro (rfl | ⟨P, hP, hP₀, ha, hnorm⟩)
    · simpa only [span_singleton_zero] using (Ideal.isPrime_bot : (⊥ : Ideal (𝓞 K)).IsPrime)
    · obtain ⟨Q, hQ⟩ := dvd_iff_le.mpr ((P.span_singleton_le_iff_mem).mpr ha)
      have hp0 : Ideal.absNorm P ≠ 0 := fun h => hP₀ (absNorm_eq_zero_iff.mp h)
      have hQ₁ : Ideal.absNorm Q = 1 := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp0)
        rw [← map_mul, ← hQ, absNorm_span_singleton, hnorm, mul_one]
      rw [hQ, absNorm_eq_one_iff.mp hQ₁, ← one_eq_top, mul_one]
      exact hP
