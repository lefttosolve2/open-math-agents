import OMAStatements.S_mo_396048
-- Credit: @longvvy

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_396048.main := by
  have hnu : ∀ f : ℚ[X], 0 < natDegree f → ¬ IsUnit f := fun f hf hu => by
    have := natDegree_eq_zero_of_isUnit hu; omega
  have hred : ∀ f a b : ℚ[X], f = a * b → ¬ IsUnit a → ¬ IsUnit b → ¬ Irreducible f :=
    fun f a b h ha hb hi => by
      rcases hi.isUnit_or_isUnit h with h | h <;> contradiction
  refine ⟨⟨irreducible_X_sub_C 1, ?_⟩, ?_, ?_, ?_⟩
  · refine hred _ (X - C 1) (X + C 1) ?_ (hnu _ (by rw [natDegree_X_sub_C]; omega))
      (hnu _ (by have : natDegree (X + C 1 : ℚ[X]) = 1 := by compute_degree!
                 omega))
    simp only [sub_comp, X_comp, C_comp, one_comp, map_one]; ring
  · have hm : (X ^ 2 + C 4 : ℚ[X]).Monic := by monicity!
    have hd : natDegree (X ^ 2 + C 4 : ℚ[X]) = 2 := by compute_degree!
    rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    rw [mem_roots hm.ne_zero] at hx
    simp [IsRoot] at hx
    nlinarith [sq_nonneg x]
  · have heq : (X ^ 2 + C 4 : ℚ[X]).comp (X ^ 2) =
        (X ^ 2 + C 2 * X + C 2) * (X ^ 2 - C 2 * X + C 2) := by
      have h4 : (C 4 : ℚ[X]) = 4 := map_ofNat C 4
      have h2 : (C 2 : ℚ[X]) = 2 := map_ofNat C 2
      simp only [add_comp, pow_comp, X_comp, C_comp]
      rw [h4, h2]; ring
    refine hred _ (X ^ 2 + C 2 * X + C 2) (X ^ 2 - C 2 * X + C 2) heq
      (hnu _ (by have : natDegree (X ^ 2 + C 2 * X + C 2 : ℚ[X]) = 2 := by compute_degree!
                 omega))
      (hnu _ (by have : natDegree (X ^ 2 - C 2 * X + C 2 : ℚ[X]) = 2 := by compute_degree!
                 omega))
  · simp only [add_comp, pow_comp, X_comp, C_comp]
    have h4 : (C 4 : ℚ[X]) = 4 := map_ofNat C 4
    have h2 : (C 2 : ℚ[X]) = 2 := map_ofNat C 2
    rw [h4, h2]; ring
