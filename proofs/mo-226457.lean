import OMAStatements.S_mo_226457
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_226457.main := by
  intro R _ f
  constructor
  · intro M
    constructor
    · rintro ⟨hM, hf⟩
      let _ : Field (R[X] ⧸ M) := Ideal.Quotient.field M
      let π : R[X] →+* R[X] ⧸ M := Ideal.Quotient.mk M
      let ι : R →+* R[X] ⧸ M := π.comp C
      let x : R[X] ⧸ M := π X
      have heq : eval₂RingHom ι x = π := by
        apply Polynomial.ringHom_ext'
        · ext r; simp [ι, π]
        · simp [x, π]
      refine ⟨R[X] ⧸ M, inferInstance, ι, x, ?_, ?_, ?_⟩
      · rw [heq]; exact Ideal.Quotient.mk_surjective
      · rw [heq]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
      · rw [heq, Ideal.mk_ker]
    · rintro ⟨K, hK, ι, x, hsurj, hfx, rfl⟩
      exact ⟨RingHom.ker_isMaximal_of_surjective _ hsurj, hfx⟩
  · intro g
    constructor
    · intro h a
      have htop : Ideal.span ({f, 1 + a * g} : Set R[X]) = ⊤ := by
        by_contra hne
        obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
        have hfM : f ∈ M := hle (Ideal.subset_span (by simp))
        have h1ag : 1 + a * g ∈ M := hle (Ideal.subset_span (by simp))
        have hgM : g ∈ M := h M hM hfM
        have h1 : (1 : R[X]) ∈ M := by
          have := M.sub_mem h1ag (M.mul_mem_left a hgM)
          simpa using this
        exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M h1 isUnit_one)
      have hmem : (1 : R[X]) ∈ Ideal.span ({f, 1 + a * g} : Set R[X]) := htop ▸ Submodule.mem_top
      rw [Ideal.mem_span_pair] at hmem
      obtain ⟨c, b, hcb⟩ := hmem
      refine ⟨b, -c, ?_⟩
      linear_combination hcb
    · intro h M hM hfM
      by_contra hgM
      have htop : Ideal.span ({g} : Set R[X]) ⊔ M = ⊤ := by
        by_contra hne
        have heq : M = Ideal.span ({g} : Set R[X]) ⊔ M := hM.eq_of_le hne le_sup_right
        apply hgM
        rw [heq]
        exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton g))
      have h1 : (1 : R[X]) ∈ Ideal.span ({g} : Set R[X]) ⊔ M := htop ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at h1
      obtain ⟨u, hu, m, hm, hum⟩ := h1
      rw [Ideal.mem_span_singleton] at hu
      obtain ⟨k, rfl⟩ := hu
      obtain ⟨b, c, hbc⟩ := h (-k)
      have h1ag : 1 + (-k) * g ∈ M := by
        have : 1 + (-k) * g = m := by linear_combination -hum
        rw [this]
        exact hm
      have hdiff : b * (1 + (-k) * g) - 1 ∈ M := by
        rw [hbc]
        exact M.mul_mem_right c hfM
      have h1M : (1 : R[X]) ∈ M := by
        have := M.sub_mem (M.mul_mem_left b h1ag) hdiff
        simpa using this
      exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)
