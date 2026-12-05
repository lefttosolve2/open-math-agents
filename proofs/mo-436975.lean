import OMAStatements.S_mo_436975

namespace OMA.P_mo_436975

open OMA.S_mo_436975 Polynomial Matrix

theorem solution : type_of% @OMA.S_mo_436975.main := by
  intro n r A hA
  classical
  -- Let Z = {i | eigenvalues i = 0}, N = {i | eigenvalues i ≠ 0}
  let ev : Fin n → ℝ := hA.eigenvalues
  let Z : Finset (Fin n) := Finset.univ.filter (fun i => ev i = 0)
  let N : Finset (Fin n) := Finset.univ.filter (fun i => ev i ≠ 0)
  have hZN_card : Z.card + N.card = n := by
    have hdisj : Disjoint Z N := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : Z ∪ N = Finset.univ := by
      ext i; simp only [Z, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [em]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  -- Step 1: A.rank = N.card!
  have hrank : A.rank = N.card := by
    let U : Matrix (Fin n) (Fin n) ℂ := hA.eigenvectorUnitary
    let D : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i => (ev i : ℂ))
    have hspec : A = U * D * star U := by
      rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
      rfl
    have hU_unit : IsUnit U := by
      refine ⟨⟨U, star U, ?_, ?_⟩, rfl⟩
      · exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
      · exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hUs_unit : IsUnit (star U) := by
      refine ⟨⟨star U, U, ?_, ?_⟩, rfl⟩
      · exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
      · exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
    -- Rank is invariant under multiplication by invertible matrices on left and right!
    have hrank_eq : A.rank = D.rank := by
      rw [hspec]
      have h1 : (U * D * star U).rank = (U * D).rank := by
        refine le_antisymm (Matrix.rank_mul_le_left _ _) ?_
        have := Matrix.rank_mul_le_left (U * D * star U) U
        rw [Matrix.mul_assoc, Unitary.coe_star_mul_self hA.eigenvectorUnitary, Matrix.mul_one] at this
        exact this
      have h2 : (U * D).rank = D.rank := by
        refine le_antisymm (Matrix.rank_mul_le_right _ _) ?_
        have := Matrix.rank_mul_le_right (star U) (U * D)
        rw [← Matrix.mul_assoc, Unitary.coe_star_mul_self hA.eigenvectorUnitary, Matrix.one_mul] at this
        exact this
      exact h1.trans h2
    rw [hrank_eq]
    -- Compute D.rank = finrank (range D.mulVecLin) = N.card
    have hrange : LinearMap.range D.mulVecLin =
        Submodule.span ℂ ((fun i : Fin n => Pi.single i (1 : ℂ)) '' (N : Set (Fin n))) := by
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        have hvec : D.mulVecLin v = ∑ i ∈ N, ((ev i : ℂ) * v i) • Pi.single (M := fun _ : Fin n => ℂ) i (1 : ℂ) := by
          ext j
          simp only [Matrix.mulVecLin_apply, D, Matrix.mulVec_diagonal, Finset.sum_apply,
            Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
          by_cases hj : j ∈ N
          · rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [hij.symm]
            · intro h; exact absurd hj h
          · simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
            rw [hj, Complex.ofReal_zero, zero_mul]
            symm
            refine Finset.sum_eq_zero fun i hi => ?_
            have hij : j ≠ i := fun h => by
              subst h
              exact (Finset.mem_filter.mp hi).2 hj
            simp [hij]
        rw [hvec]
        refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨i, hi, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        have hne : (ev i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp hi).2
        refine ⟨Pi.single (M := fun _ : Fin n => ℂ) i (ev i : ℂ)⁻¹, ?_⟩
        ext j
        simp only [Matrix.mulVecLin_apply, D, Matrix.mulVec_diagonal, Pi.single_apply]
        by_cases hij : j = i
        · subst hij; simp [mul_inv_cancel₀ hne]
        · simp [hij]
    unfold Matrix.rank
    rw [hrange]
    have hli : LinearIndependent ℂ (fun i : N => Pi.single (M := fun _ : Fin n => ℂ) i.1 (1 : ℂ)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congrFun hg i.1
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Pi.zero_apply] at h0
      rw [Finset.sum_eq_single i] at h0
      · simpa using h0
      · intro j _ hji
        have : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ i) h
    have himg : ((fun i : Fin n => Pi.single (M := fun _ : Fin n => ℂ) i (1 : ℂ)) '' (N : Set (Fin n))) =
        Set.range (fun i : N => Pi.single (M := fun _ : Fin n => ℂ) i.1 (1 : ℂ)) := by
      ext v; simp [Set.mem_image, Set.mem_range]
    rw [himg, finrank_span_eq_card hli, Fintype.card_coe]
  -- Step 2: A.charpoly = X ^ Z.card * P where P.coeff 0 ≠ 0!
  let P : ℂ[X] := ∏ i ∈ N, (X - C (ev i : ℂ))
  have hchar : A.charpoly = X ^ Z.card * P := by
    rw [hA.charpoly_eq]
    have hdisj : Disjoint Z N := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : Z ∪ N = Finset.univ := by
      ext i; simp only [Z, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [em]
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    have hZprod : (∏ i ∈ Z, (X - C (hA.eigenvalues i : ℂ))) = ∏ _i ∈ Z, (X : ℂ[X]) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have h0 : hA.eigenvalues i = 0 := (Finset.mem_filter.mp hi).2
      simp [h0]
    change (∏ i ∈ Z, (X - C (hA.eigenvalues i : ℂ))) = X ^ Z.card
    rw [hZprod, Finset.prod_const]
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_ne_zero]
    exact Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp hi).2
  rw [hrank, hchar]
  constructor
  · intro hle j hj
    have hjZ : j < Z.card := by omega
    rw [Polynomial.coeff_X_pow_mul']
    exact if_neg (not_le.mpr hjZ)
  · intro hzero
    by_contra hgt
    push Not at hgt
    have hZ_lt : Z.card < n - r := by omega
    have h0 := hzero Z.card hZ_lt
    rw [Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at h0
    exact hP0 h0

end OMA.P_mo_436975

theorem OMA.solution : type_of% @OMA.S_mo_436975.main :=
  OMA.P_mo_436975.solution
