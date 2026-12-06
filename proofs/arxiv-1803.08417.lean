import OMAStatements.S_arxiv_1803_08417

namespace ProofArxiv1803

private lemma finiteType_over_subalgebra {A R : Type} [CommRing A] [CommRing R]
    [Algebra A R] (hft : Algebra.FiniteType A R) (S : Subalgebra A R) :
    Algebra.FiniteType S R := by
  obtain ⟨s, hs⟩ := hft.out
  refine ⟨⟨s, le_antisymm le_top fun r _ => ?_⟩⟩
  have hr : r ∈ Algebra.adjoin A (s : Set R) := by
    rw [hs]
    exact Algebra.mem_top
  refine Algebra.adjoin_induction (fun x hx => Algebra.subset_adjoin hx)
    (fun a => ?_) (fun _ _ _ _ hx hy => add_mem hx hy)
    (fun _ _ _ _ hx hy => mul_mem hx hy) hr
  exact Subalgebra.algebraMap_mem (Algebra.adjoin S (s : Set R)) (algebraMap A S a)

private lemma moduleFinite_of_ft_integral (S R : Type) [CommRing S] [CommRing R]
    [Algebra S R] [Algebra.FiniteType S R] [Algebra.IsIntegral S R] :
    Module.Finite S R :=
  Algebra.IsIntegral.finite

end ProofArxiv1803

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08417.main := by
  intro A R G _ _ _ _ hft _ _ _ _
  by_cases hsub : Subsingleton R
  · refine ⟨⟨∅, ?_⟩⟩
    ext x
    simp [Subsingleton.elim x 0]
  · have : Nontrivial R := not_subsingleton_iff_nontrivial.1 hsub
    have hft_S : Algebra.FiniteType (FixedPoints.subalgebra A R G) R :=
      ProofArxiv1803.finiteType_over_subalgebra hft (FixedPoints.subalgebra A R G)
    have hint_S : Algebra.IsIntegral (FixedPoints.subalgebra A R G) R := by
      refine ⟨fun r => ?_⟩
      let _ : Fintype G := Fintype.ofFinite G
      let Q : Polynomial R := ∏ g : G, (Polynomial.X - Polynomial.C (g • r))
      have hQ_monic : Q.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun g _ => Polynomial.monic_X_sub_C _
      have hQ_eval : Polynomial.eval r Q = 0 := by
        dsimp [Q]
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ (1 : G)) (by simp)
      have hQ_inv : ∀ (h : G) (k : ℕ), h • Q.coeff k = Q.coeff k := by
        intro h k
        let φ : R →+* R := MulSemiringAction.toRingHom G R h
        have hmap : Q.map φ = Q := by
          dsimp [Q]
          rw [Polynomial.map_prod]
          refine Fintype.prod_equiv (Equiv.mulLeft h)
            (fun g => Polynomial.map φ (Polynomial.X - Polynomial.C (g • r)))
            (fun g => Polynomial.X - Polynomial.C (g • r))
            fun g => ?_
          simp [φ, MulSemiringAction.toRingHom_apply, smul_smul]
        have hk := congrArg (fun p : Polynomial R => p.coeff k) hmap
        simpa [φ, Polynomial.coeff_map, MulSemiringAction.toRingHom_apply] using hk
      let P : Polynomial (FixedPoints.subalgebra A R G) :=
        ∑ k ∈ Finset.range (Q.natDegree + 1),
          Polynomial.monomial k (⟨Q.coeff k, fun h => hQ_inv h k⟩ : FixedPoints.subalgebra A R G)
      have hP_map : P.map (algebraMap (FixedPoints.subalgebra A R G) R) = Q := by
        ext k
        rw [Polynomial.coeff_map]
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        by_cases hk : k < Q.natDegree + 1
        · simp [Finset.mem_range.2 hk]
        · have hgt : Q.natDegree < k := by omega
          simp [hk, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      have hP_coeff_top : P.coeff Q.natDegree = 1 := by
        apply Subtype.ext
        have h := congrArg (fun p : Polynomial R => p.coeff Q.natDegree) hP_map
        rw [Polynomial.coeff_map] at h
        exact h.trans hQ_monic.leadingCoeff
      have hP_deg_le : P.natDegree ≤ Q.natDegree := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
        exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      have hP_deg_ge : Q.natDegree ≤ P.natDegree := by
        refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [hP_coeff_top]
        intro h0
        have h10 : (1 : R) = 0 := congrArg Subtype.val h0
        exact one_ne_zero h10
      have hP_monic : P.Monic := by
        change P.leadingCoeff = 1
        rw [Polynomial.leadingCoeff, le_antisymm hP_deg_le hP_deg_ge, hP_coeff_top]
      have hP_eval : Polynomial.aeval r P = 0 := by
        rw [← Polynomial.eval_map_algebraMap, hP_map, hQ_eval]
      exact ⟨P, hP_monic, hP_eval⟩
    exact @ProofArxiv1803.moduleFinite_of_ft_integral
      (FixedPoints.subalgebra A R G) R _ _ _ hft_S hint_S
