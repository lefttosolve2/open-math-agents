import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R1

-- Credit: @dogaozden

theorem OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R1.H1_holds :
    OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R1.H1 := by
  intro G _ _ n _ _ _ _ hc
  refine ⟨{ carrier := {x : G | x ^ n = 1}
            mul_mem' := ?_
            one_mem' := ?_
            inv_mem' := ?_ }, fun x => Iff.rfl⟩
  · intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [Commute.mul_pow (hc a b), ha, hb, one_mul]
  · simp
  · intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [inv_pow, ha, inv_one]
