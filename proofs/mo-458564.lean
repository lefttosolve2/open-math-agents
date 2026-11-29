import OMAStatements.S_mo_458564
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_458564.main := by
  intro R _ _ I
  obtain ⟨J, hIJ⟩ := exists_isCompl I
  have h1 : (1 : R) ∈ I ⊔ J := by
    rw [hIJ.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.1 h1
  have key : ∀ x ∈ I, x * e = x := by
    intro x hx
    have e2 : x * e + x * f = x := by rw [← mul_add, hef, mul_one]
    have e1 : x * f = x - x * e := eq_sub_of_add_eq' e2
    have hxe : x * e ∈ I := I.smul_mem x he
    have hxf : x * f ∈ I ⊓ J := ⟨by rw [e1]; exact I.sub_mem hx hxe, J.smul_mem x hf⟩
    rw [hIJ.inf_eq_bot] at hxf
    have h0 : x * f = 0 := (Submodule.mem_bot R).1 hxf
    rw [h0, add_zero] at e2
    exact e2
  refine ⟨e, key e he, le_antisymm ?_ (Ideal.span_le.2 (Set.singleton_subset_iff.2 he))⟩
  intro x hx
  rw [Ideal.mem_span_singleton']
  exact ⟨x, key x hx⟩
