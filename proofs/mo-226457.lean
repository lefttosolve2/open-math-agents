import OMAStatements.S_mo_226457
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_226457.main := by
  intro R _ f
  refine ⟨fun M => ⟨?_, ?_⟩, fun g => ⟨?_, ?_⟩⟩
  · rintro ⟨hM, hfM⟩
    letI := Ideal.Quotient.field M
    have heq : eval₂RingHom ((Ideal.Quotient.mk M).comp C) (Ideal.Quotient.mk M X) =
        Ideal.Quotient.mk M := by
      apply Polynomial.ringHom_ext
      · intro a; simp
      · simp
    refine ⟨R[X] ⧸ M, Ideal.Quotient.field M, (Ideal.Quotient.mk M).comp C,
      Ideal.Quotient.mk M X, ?_, ?_, ?_⟩
    · rw [heq]; exact Ideal.Quotient.mk_surjective
    · rw [heq]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hfM
    · rw [heq, Ideal.mk_ker]
  · rintro ⟨K, hK, ι, x, hsurj, hf, rfl⟩
    exact ⟨RingHom.ker_isMaximal_of_surjective _ hsurj, hf⟩
  · intro h a
    by_cases h1 : (1 : R[X]) ∈ Ideal.span {f, 1 + a * g}
    · obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp h1
      exact ⟨v, ⟨-u, by linear_combination huv⟩⟩
    · exfalso
      have hne : Ideal.span {f, 1 + a * g} ≠ ⊤ := (Ideal.ne_top_iff_one _).mpr h1
      obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal _ hne
      have hf : f ∈ M := hJM (Ideal.subset_span (by simp))
      have h1ag : 1 + a * g ∈ M := hJM (Ideal.subset_span (by simp))
      have hg : g ∈ M := h M hM hf
      have hag : a * g ∈ M := Ideal.mul_mem_left _ a hg
      have : (1 : R[X]) ∈ M := by
        have := M.sub_mem h1ag hag
        simpa using this
      exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr this)
  · intro h M hM hfM
    by_contra hg
    obtain ⟨y, i, hi, hyi⟩ := hM.exists_inv hg
    obtain ⟨b, hb⟩ := h (-y)
    have h1 : 1 + -y * g = i := by linear_combination -hyi
    rw [h1] at hb
    have hdiv : b * i - 1 ∈ M := by
      obtain ⟨q, hq⟩ := hb
      rw [hq]; exact Ideal.mul_mem_right _ _ hfM
    have hbi : b * i ∈ M := Ideal.mul_mem_left _ b hi
    have : (1 : R[X]) ∈ M := by
      have := M.sub_mem hbi hdiv
      simpa using this
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr this)
