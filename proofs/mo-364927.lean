import OMAStatements.S_mo_364927
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_364927.main := by
  intro K _ _ a
  constructor
  · intro hp
    by_cases ha : a = 0
    · exact Or.inl ha
    · refine Or.inr ⟨Ideal.span {a}, hp, ?_, Ideal.mem_span_singleton_self a, ?_⟩
      · simpa [Ideal.span_singleton_eq_bot] using ha
      · exact (Ideal.absNorm_span_singleton a).symm
  · rintro (rfl | ⟨P, hP, hP0, haP, hn⟩)
    · simpa using (Ideal.isPrime_bot : (⊥ : Ideal (NumberField.RingOfIntegers K)).IsPrime)
    · have hle : Ideal.span {a} ≤ P := (Ideal.span_singleton_le_iff_mem P).2 haP
      rw [← Ideal.absNorm_span_singleton a] at hn
      have hne : Ideal.absNorm P ≠ 0 := by
        rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hP0
      have h1 := AddSubgroup.relIndex_mul_index
        (H := (Ideal.span {a}).toAddSubgroup) (K := P.toAddSubgroup) hle
      rw [← Ideal.absNorm_eq_index, ← Ideal.absNorm_eq_index, hn] at h1
      have h2 : (Ideal.span {a}).toAddSubgroup.relIndex P.toAddSubgroup = 1 := by
        have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne) (h1.trans (one_mul _).symm)
        exact this
      have h3 : P ≤ Ideal.span {a} := AddSubgroup.relIndex_eq_one.1 h2
      rw [le_antisymm hle h3]
      exact hP
