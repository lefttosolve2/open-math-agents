import OMAStatements.S_mo_269891

-- Problem: mo-269891
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_269891.main := by
  intro n s i j hs hj f g
  have hnpos : 0 < n := by omega
  have hdeg : ∀ (m t : ℕ), t < m →
      (Polynomial.X ^ m - Polynomial.X ^ t - 1 : Polynomial ℂ).natDegree = m := by
    intro m t ht
    have h1 : (Polynomial.X ^ m - Polynomial.X ^ t : Polynomial ℂ).natDegree = m := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [ht]
    have h2 : (Polynomial.X ^ m - Polynomial.X ^ t - 1 : Polynomial ℂ) =
        (Polynomial.X ^ m - Polynomial.X ^ t) - Polynomial.C 1 := by simp
    rw [h2, Polynomial.natDegree_sub_C, h1]
  have hfdeg : f.natDegree = n := hdeg n s hs
  have hgdeg : g.natDegree = i := hdeg i j hj
  have hlead : f.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hfdeg]
    show (Polynomial.X ^ n - Polynomial.X ^ s - 1 : Polynomial ℂ).coeff n = 1
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, hs.ne', hnpos.ne']
  have hres := Polynomial.resultant_eq_prod_eval f g i hgdeg.le (IsAlgClosed.splits f)
  rw [hfdeg, hlead, one_pow, one_mul] at hres
  rw [hres]
  congr 1
  apply Multiset.map_congr rfl
  intro a ha
  have hroot : a ^ n = a ^ s + 1 := by
    have h1 : Polynomial.eval a f = 0 := (Polynomial.mem_roots'.mp ha).2
    have h2 : Polynomial.eval a f = a ^ n - a ^ s - 1 := by simp [f]
    rw [h2] at h1
    linear_combination h1
  have htp : ∀ k, OMA.S_mo_269891.trinomialPower n s hs a k = a ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rw [OMA.S_mo_269891.trinomialPower]
      by_cases hk : n ≤ k
      · rw [dif_pos hk, ih (k - n + s) (by omega), ih (k - n) (by omega)]
        have hkk : a ^ k = a ^ (k - n) * a ^ n := by
          rw [← pow_add]
          congr 1
          omega
        rw [hkk, hroot, pow_add]
        ring
      · rw [dif_neg hk]
  rw [htp, htp]
  simp [g]
