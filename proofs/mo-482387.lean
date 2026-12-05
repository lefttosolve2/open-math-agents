import OMAStatements.S_mo_482387

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_482387.main := by
  constructor
  · intro W hW
    by_cases hb : W = ⊥
    · exact Or.inl hb
    · right
      obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
      obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
        by_contra! h
        exact hvne (funext h)
      obtain ⟨i, hij⟩ := exists_ne j
      have hi : Pi.single i 1 ∈ W := by
        have h := hW (LieAlgebra.SpecialLinear.single i j hij ((v j)⁻¹)) v hv
        simpa [single_mulVec_eq, hj] using h
      have hj' : Pi.single j 1 ∈ W := by
        have h := hW (LieAlgebra.SpecialLinear.single j i hij.symm 1) _ hi
        simpa only [LieAlgebra.SpecialLinear.val_single, single_mulVec_eq, Pi.single_eq_same, one_mul, one_smul] using h
      have hbasis (l : Fin 2) : Pi.single l (1 : ℂ) ∈ W := by
        have : l = i ∨ l = j := by
          fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all
        rcases this with rfl | rfl
        · exact hi
        · exact hj'
      refine top_unique (fun v _ => ?_)
      rw [← Finset.univ_sum_single v]
      refine Submodule.sum_mem _ (fun l _ => ?_)
      simpa [← Pi.single_smul'] using W.smul_mem (v l) (hbasis l)
  · intro hs
    obtain ⟨A, hA⟩ := hs (Matrix.toLin' (1 : Matrix (Fin 2) (Fin 2) ℂ))
    have h : A.val = 1 := Matrix.toLin'.injective hA
    have htrace : A.val.trace = 0 := A.property
    rw [h, Matrix.trace_one] at htrace
    norm_num at htrace
