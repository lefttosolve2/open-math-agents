import OMAStatements.S_arxiv_2203_10237

open MvPolynomial

namespace OMA.P_arxiv_2203_10237

open scoped Classical

private noncomputable def evalMatching {R ι κ : Type*} [CommRing R]
    (M : Finset (ι × κ)) (hM : OMA.S_arxiv_2203_10237.IsMatching M) :
    MvPolynomial (ι × κ) R ⧸ OMA.S_arxiv_2203_10237.matchingIdeal R ι κ →ₐ[R] R :=
  { Ideal.Quotient.lift (OMA.S_arxiv_2203_10237.matchingIdeal R ι κ)
      (MvPolynomial.aeval fun e : ι × κ => if e ∈ M then (1 : R) else 0).toRingHom
      (fun p hp => by
        change p ∈ RingHom.ker (MvPolynomial.aeval (R := R) fun e : ι × κ => if e ∈ M then (1 : R) else 0).toRingHom
        have hle : OMA.S_arxiv_2203_10237.matchingIdeal R ι κ ≤
            RingHom.ker (MvPolynomial.aeval (R := R) fun e : ι × κ => if e ∈ M then (1 : R) else 0).toRingHom := by
          rw [OMA.S_arxiv_2203_10237.matchingIdeal, Ideal.span_le]
          rintro q (⟨e, rfl⟩ | ⟨e, f, hef, hrel, rfl⟩)
          · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, map_sub, map_pow, aeval_X]
            split_ifs <;> norm_num
          · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, map_mul, aeval_X]
            by_cases he : e ∈ M <;> by_cases hf : f ∈ M
            · exfalso
              have h := hM e he f hf hef
              rcases hrel with h1 | h2
              · exact h.1 h1
              · exact h.2 h2
            · simp [he, hf]
            · simp [he, hf]
            · simp [he, hf]
        exact hle hp) with
    commutes' := fun r => by
      change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (C r)) = r
      rw [Ideal.Quotient.lift_mk]
      simp }

private lemma evalMatching_monomial {R ι κ : Type*} [CommRing R]
    (M : Finset (ι × κ)) (hM : OMA.S_arxiv_2203_10237.IsMatching M) (s : Finset (ι × κ)) :
    evalMatching (R := R) M hM (OMA.S_arxiv_2203_10237.matchingMonomial s) =
      if s ⊆ M then 1 else 0 := by
  change Ideal.Quotient.lift (OMA.S_arxiv_2203_10237.matchingIdeal R ι κ)
      (MvPolynomial.aeval fun e : ι × κ => if e ∈ M then (1 : R) else 0).toRingHom _
      (Ideal.Quotient.mk (OMA.S_arxiv_2203_10237.matchingIdeal R ι κ) (∏ e ∈ s, X e)) = _
  rw [Ideal.Quotient.lift_mk]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_prod, aeval_X]
  split_ifs with hsub
  · exact Finset.prod_eq_one fun e he => if_pos (hsub he)
  · rw [Finset.not_subset] at hsub
    rcases hsub with ⟨e, he, heM⟩
    exact Finset.prod_eq_zero he (if_neg heM)

private lemma mk_X_pow {R ι κ : Type*} [CommRing R] (e : ι × κ) :
    ∀ k : ℕ, 1 ≤ k →
      Ideal.Quotient.mk (OMA.S_arxiv_2203_10237.matchingIdeal R ι κ) (X e ^ k) =
        Ideal.Quotient.mk (OMA.S_arxiv_2203_10237.matchingIdeal R ι κ) (X e)
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := mk_X_pow (R := R) e (k + 1) (by omega)
    have hsq : Ideal.Quotient.mk (OMA.S_arxiv_2203_10237.matchingIdeal R ι κ) (X e ^ 2 - X e) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      apply Ideal.subset_span
      left
      exact ⟨e, rfl⟩
    have hsq' : Ideal.Quotient.mk (OMA.S_arxiv_2203_10237.matchingIdeal R ι κ) (X e) *
        Ideal.Quotient.mk (OMA.S_arxiv_2203_10237.matchingIdeal R ι κ) (X e) =
        Ideal.Quotient.mk (OMA.S_arxiv_2203_10237.matchingIdeal R ι κ) (X e) := by
      rw [← map_mul, ← sq, ← sub_eq_zero, ← map_sub]
      exact hsq
    rw [pow_succ, map_mul, ih, hsq']

end OMA.P_arxiv_2203_10237

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10237.main := by
  classical
  intro R ι κ _ _ _ _ t v
  constructor
  · rw [linearIndependent_iff']
    intro S g hsum i hi
    by_contra hgi
    let T := S.filter (fun j => g j ≠ 0)
    have hT : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
    obtain ⟨i₀, hi₀T, hmin⟩ := T.exists_min_image (fun j => j.val.card) hT
    have hi₀S : i₀ ∈ S := (Finset.mem_filter.mp hi₀T).1
    have hgi₀ : g i₀ ≠ 0 := (Finset.mem_filter.mp hi₀T).2
    let φ := OMA.P_arxiv_2203_10237.evalMatching (R := R) i₀.val i₀.prop.1
    have h0 : φ (∑ j ∈ S, g j • v j) = 0 := by rw [hsum, map_zero]
    rw [map_sum] at h0
    have h1 : ∑ j ∈ S, φ (g j • v j) = g i₀ := by
      rw [Finset.sum_eq_single i₀]
      · rw [map_smul, smul_eq_mul, OMA.P_arxiv_2203_10237.evalMatching_monomial,
          if_pos Finset.Subset.rfl, mul_one]
      · intro j hjS hjne
        by_cases hgj : g j = 0
        · simp [hgj]
        · have hjT : j ∈ T := Finset.mem_filter.mpr ⟨hjS, hgj⟩
          have hcard : i₀.val.card ≤ j.val.card := hmin j hjT
          have hnsub : ¬ j.val ⊆ i₀.val := by
            intro hsub
            exact hjne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard))
          rw [map_smul, smul_eq_mul, OMA.P_arxiv_2203_10237.evalMatching_monomial,
            if_neg hnsub, mul_zero]
      · intro hnot
        exact absurd hi₀S hnot
    exact hgi₀ (h1.symm.trans h0)
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      refine ⟨∏ e ∈ s.val, X e, ?_, rfl⟩
      apply (mem_restrictTotalDegree _ _ _).mpr
      calc (∏ e ∈ s.val, (X e : MvPolynomial (ι × κ) R)).totalDegree
          ≤ ∑ e ∈ s.val, (X e : MvPolynomial (ι × κ) R).totalDegree := totalDegree_finsetProd _ _
        _ ≤ ∑ _e ∈ s.val, 1 := Finset.sum_le_sum fun e _ => (totalDegree_X (R := R) e).le
        _ = s.val.card := by simp
        _ ≤ t := s.prop.2
    · rintro q ⟨p, hp, rfl⟩
      replace hp := (mem_restrictTotalDegree _ _ _).mp hp
      change (Ideal.Quotient.mkₐ R (OMA.S_arxiv_2203_10237.matchingIdeal R ι κ)).toLinearMap p ∈
        Submodule.span R (Set.range v)
      rw [p.as_sum, map_sum]
      refine Submodule.sum_mem _ fun d hd => ?_
      have hmon : monomial d (p.coeff d) = p.coeff d • monomial d (1 : R) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hmon, map_smul]
      refine Submodule.smul_mem _ _ ?_
      change Ideal.Quotient.mk (OMA.S_arxiv_2203_10237.matchingIdeal R ι κ) (monomial d 1) ∈
        Submodule.span R (Set.range v)
      have hmon1 : monomial d (1 : R) = ∏ e ∈ d.support, X e ^ d e := by
        rw [monomial_eq, map_one, one_mul]
        rfl
      have hprod : Ideal.Quotient.mk (OMA.S_arxiv_2203_10237.matchingIdeal R ι κ) (monomial d 1) =
          OMA.S_arxiv_2203_10237.matchingMonomial d.support := by
        rw [hmon1, map_prod]
        dsimp [OMA.S_arxiv_2203_10237.matchingMonomial]
        rw [map_prod]
        refine Finset.prod_congr rfl fun e he => ?_
        exact OMA.P_arxiv_2203_10237.mk_X_pow e (d e) (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)))
      rw [hprod]
      by_cases hmatch : OMA.S_arxiv_2203_10237.IsMatching d.support
      · have hcard : d.support.card ≤ t := by
          have h1 : d.support.card ≤ d.sum (fun _ n => n) := by
            rw [Finsupp.sum, Finset.card_eq_sum_ones]
            exact Finset.sum_le_sum fun e he => Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he))
          have h2 : d.sum (fun _ n => n) ≤ p.totalDegree := by
            exact Finset.le_sup (f := fun s : ι × κ →₀ ℕ => s.sum fun _ e => e) hd
          exact le_trans h1 (le_trans h2 hp)
        exact Submodule.subset_span ⟨⟨d.support, hmatch, hcard⟩, rfl⟩
      · have hzero : OMA.S_arxiv_2203_10237.matchingMonomial (R := R) d.support = 0 := by
          dsimp [OMA.S_arxiv_2203_10237.IsMatching] at hmatch
          push_neg at hmatch
          rcases hmatch with ⟨e, he, f, hf, hef, hrel⟩
          dsimp [OMA.S_arxiv_2203_10237.matchingMonomial]
          rw [Ideal.Quotient.eq_zero_iff_mem]
          have hmem : X e * X f ∈ OMA.S_arxiv_2203_10237.matchingIdeal R ι κ := by
            apply Ideal.subset_span
            right
            refine ⟨e, f, hef, by tauto, rfl⟩
          have heq : ∏ g ∈ d.support, (X g : MvPolynomial (ι × κ) R) =
              (X e * X f) * ∏ g ∈ (d.support.erase e).erase f, X g := by
            rw [← Finset.mul_prod_erase d.support (fun g => (X g : MvPolynomial (ι × κ) R)) he]
            have hf' : f ∈ d.support.erase e := Finset.mem_erase.mpr ⟨hef.symm, hf⟩
            rw [← Finset.mul_prod_erase (d.support.erase e)
              (fun g => (X g : MvPolynomial (ι × κ) R)) hf']
            ring
          rw [heq]
          exact Ideal.mul_mem_right _ _ hmem
        rw [hzero]
        exact Submodule.zero_mem _
