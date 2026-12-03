import OMAStatements.S_mo_44410

theorem OMA.solution : type_of% @OMA.S_mo_44410.main := by
  have key : ∀ (F : Type) [Field F] (n : ℕ) (c : Fin (n + 1) → F) (s : Finset F), n < s.card →
      (∀ x ∈ s, ∑ m, c m * x ^ (m : ℕ) = 0) → ∀ m, c m = 0 := by
    intro F _ n c s hs h m
    classical
    set p : Polynomial F := ∑ i : Fin (n + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ) with hp
    have hdeg : p.natDegree ≤ n := by
      rw [hp]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i _
      refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
      exact Nat.lt_succ_iff.mp i.2
    have hp0 : p = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p s
      · intro x hx
        rw [hp, Polynomial.eval_finset_sum]
        simpa using h x hx
      · omega
    have hc : p.coeff m = c m := by
      rw [hp, Polynomial.finset_sum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hb
        rw [if_neg]
        intro h'
        exact hb (Fin.ext h'.symm)
      · simp
    rw [← hc, hp0, Polynomial.coeff_zero]
  refine ⟨key, ?_⟩
  intro F _ hF n c h
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq F (n + 1)
  exact key F n c s (by omega) (fun x _ => h x)
