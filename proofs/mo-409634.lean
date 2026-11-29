import OMAStatements.S_mo_409634

open Set
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_409634.main := by
  classical
  intro k _ n m d L _
  let I := Ideal.span (range fun i => ∏ j : Fin (d i), L i j)
  let J := fun c : (i : Fin m) → Fin (d i) => Ideal.span (range fun i => L i (c i))
  change I.radical = ⨅ c, (J c).radical
  have hle (c) : I ≤ J c := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hm : L i (c i) ∈ J c := Ideal.subset_span ⟨i, rfl⟩
    change (∏ j : Fin (d i), L i j) ∈ J c
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (c i)), mul_comm]
    exact (J c).mul_mem_left _ hm
  apply le_antisymm
  · exact le_iInf fun c => Ideal.radical_mono (hle c)
  · rw [Ideal.radical_eq_sInf I]
    apply le_sInf
    rintro P ⟨hIP, hP⟩
    letI := hP
    have hf (i : Fin m) : ∃ j : Fin (d i), L i j ∈ P := by
      have hprod : (∏ j : Fin (d i), L i j) ∈ P := hIP (Ideal.subset_span ⟨i, rfl⟩)
      obtain ⟨j, _, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hprod
      exact ⟨j, hj⟩
    choose c hc using hf
    have hJP : J c ≤ P := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hc i
    exact (iInf_le (fun c => (J c).radical) c).trans (hP.radical_le_iff.mpr hJP)
