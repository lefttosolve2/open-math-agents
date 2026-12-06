import OMAStatements.S_mo_343200

open OMA.S_mo_343200

theorem OMA.solution : type_of% @OMA.S_mo_343200.main := by
  classical
  intro A instRing instAlgebra d r c u integral h hr hc htop hrr
  let a : ℕ → ℚ := fun j => integral (u * c ^ j) / (j.factorial : ℚ)
  let p : Polynomial ℚ :=
    ∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (a j)
  have ha : 0 < a d := by
    have hr' : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
    have hf : (0 : ℚ) < (d.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_pos d
    change 0 < integral (u * c ^ d) / (d.factorial : ℚ)
    rw [htop]
    exact div_pos (mul_pos hr' hc) hf
  have hcoeff : p.coeff d = a d := by
    change Polynomial.lcoeff ℚ d
      (∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (a j)) = a d
    rw [map_sum, Finset.sum_range_succ]
    simp only [Polynomial.lcoeff_apply]
    have hs : (∑ j ∈ Finset.range d, (Polynomial.monomial j (a j)).coeff d) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hjd : j ≠ d := ne_of_lt (Finset.mem_range.mp hj)
      simp [Polynomial.coeff_monomial, Finsupp.single_apply, hjd, Ne.symm hjd]
    rw [hs, zero_add]
    simp [Polynomial.coeff_monomial, Finsupp.single_apply]
  have hp : p ≠ 0 := by
    intro hpzero
    have hz : p.coeff d = 0 := by simp [hpzero]
    exact (ne_of_gt ha) (hcoeff.symm.trans hz)
  have heval (n : ℕ) :
      (∑ k ∈ Finset.range (d + 1), (-1 : ℚ) ^ k * h n k) = p.eval (n : ℚ) := by
    rw [hrr n]
    change integral (∑ j ∈ Finset.range (d + 1),
      ((n : ℚ) ^ j / (j.factorial : ℚ)) • (u * c ^ j)) =
      Polynomial.evalRingHom (n : ℚ)
        (∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (a j))
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [LinearMap.map_smul, smul_eq_mul]
    change ((n : ℚ) ^ j / (j.factorial : ℚ)) * integral (u * c ^ j) =
      (Polynomial.monomial j (a j)).eval (n : ℚ)
    rw [Polynomial.eval_monomial]
    dsimp [a]
    ring
  have hfinite : {x : ℚ | p.IsRoot x}.Finite := by
    first
    | exact Polynomial.finite_setOfPred_isRoot hp
    | exact Polynomial.finite_setOf_isRoot hp
  obtain ⟨b, hb⟩ := hfinite.bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt b
  refine ⟨N, ?_⟩
  intro n hn hz
  have hn' : (N : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hroot : (n : ℚ) ∈ {x : ℚ | p.IsRoot x} := by
    change p.eval (n : ℚ) = 0
    exact (heval n).symm.trans hz
  exact (not_lt_of_ge (hb hroot)) (lt_of_lt_of_le hN hn')
