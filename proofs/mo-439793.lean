import OMAStatements.S_mo_439793

namespace OMA.P_mo_439793

theorem solution : type_of% @OMA.S_mo_439793.main := by
  rintro ⟨A, hA⟩
  have hne0 : ∀ i : Fin 4, A.col i ≠ 0 := by
    intro i h0
    let j : Fin 4 := if i = 0 then 1 else 0
    have hij : i ≠ j := by fin_cases i <;> decide
    have hli := hA i j hij
    have hdep := Fintype.linearIndependent_iff.mp hli ![1, 0]
    have hsum : ∑ k : Fin 2, (![1, 0] : Fin 2 → ZMod 2) k • (![A.col i, A.col j] : Fin 2 → Fin 2 → ZMod 2) k = 0 := by
      simp [Fin.sum_univ_two, h0]
    have h10 : (1 : ZMod 2) = 0 := hdep hsum 0
    exact absurd h10 (by decide)
  let g : Fin 4 → {v : Fin 2 → ZMod 2 // v ≠ 0} := fun i => ⟨A.col i, hne0 i⟩
  have hcard : Fintype.card {v : Fin 2 → ZMod 2 // v ≠ 0} < Fintype.card (Fin 4) := by
    decide
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hcol : A.col i = A.col j := congrArg Subtype.val heq
  have hli := hA i j hij
  have hdep := Fintype.linearIndependent_iff.mp hli ![1, 1]
  have hsum : ∑ k : Fin 2, (![1, 1] : Fin 2 → ZMod 2) k • (![A.col i, A.col j] : Fin 2 → Fin 2 → ZMod 2) k = 0 := by
    ext r
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Pi.add_apply, Pi.smul_apply, one_smul, Pi.zero_apply, hcol]
    have hchar : ∀ x : ZMod 2, x + x = 0 := by decide
    exact hchar _
  have h10 : (1 : ZMod 2) = 0 := hdep hsum 0
  exact absurd h10 (by decide)

end OMA.P_mo_439793

theorem OMA.solution : type_of% @OMA.S_mo_439793.main :=
  OMA.P_mo_439793.solution
