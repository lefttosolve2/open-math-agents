import OMAStatements.S_mo_10449

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_10449.main := by
  intro A B _ _ _ _ _ _
  have : Finite B := Module.finite_of_finite A
  have : Fintype B := Fintype.ofFinite B
  have hm : (∏ b : B, (X - C b)).Monic := monic_prod_of_monic _ _ (fun b _ => monic_X_sub_C b)
  have hd : (∏ b : B, (X - C b)).natDegree = Fintype.card B := by
    rw [natDegree_prod_of_monic _ _ (fun b _ => monic_X_sub_C b)]
    simp
  refine ⟨∏ b : B, (X - C b) + 1, hm.add_of_left ?_, fun b => ?_⟩
  · rw [degree_one, degree_eq_natDegree hm.ne_zero, hd]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card B)
  · rw [eval_add, eval_one, eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ b) (by simp), zero_add]
    exact one_ne_zero
