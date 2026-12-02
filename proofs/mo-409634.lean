import OMAStatements.S_mo_409634
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_409634.main := by
  intro k _ n m d L _
  apply le_antisymm
  · refine le_iInf fun c => Ideal.radical_mono ?_
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    show ∏ j, L i j ∈ Ideal.span (Set.range fun i => L i (c i))
    rw [← Finset.mul_prod_erase Finset.univ (L i) (Finset.mem_univ (c i))]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · intro x hx
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hIP, hP⟩
    have h : ∀ i, ∃ j, L i j ∈ P := fun i => by
      have : ∏ j, L i j ∈ P := hIP (Ideal.subset_span ⟨i, rfl⟩)
      obtain ⟨j, -, hj⟩ := (Ideal.IsPrime.prod_mem_iff).1 this
      exact ⟨j, hj⟩
    choose c hc using h
    have hx' := (Submodule.mem_iInf _).1 hx c
    have : (Ideal.span (Set.range fun i => L i (c i))).radical ≤ P := by
      rw [← hP.radical]
      refine Ideal.radical_mono ?_
      exact Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hc i)
    exact this hx'
