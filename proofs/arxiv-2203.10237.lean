import OMAStatements.S_arxiv_2203_10237

open MvPolynomial OMA.S_arxiv_2203_10237

namespace Proof_arxiv_2203_10237

open Classical in
noncomputable def evalMatching {R ι κ : Type*} [CommRing R] (m : Finset (ι × κ))
    (hm : IsMatching m) : (MvPolynomial (ι × κ) R ⧸ matchingIdeal R ι κ) →ₐ[R] R := by
  refine Ideal.Quotient.liftₐ (matchingIdeal R ι κ)
    (aeval (R := R) (fun e : ι × κ => if e ∈ m then (1 : R) else 0)) ?_
  have hle : matchingIdeal R ι κ ≤ RingHom.ker
      (aeval (R := R) (fun e : ι × κ => if e ∈ m then (1 : R) else 0)).toRingHom := by
    refine Ideal.span_le.mpr fun p hp => ?_
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rcases hp with ⟨e, rfl⟩ | ⟨e, f, hef, hrc, rfl⟩
    · simp only [map_sub, map_pow, aeval_X]
      split_ifs <;> ring
    · simp only [map_mul, aeval_X]
      by_cases he : e ∈ m <;> by_cases hf : f ∈ m
      · exfalso
        have h := hm e he f hf hef
        rcases hrc with h1 | h2
        · exact h.1 h1
        · exact h.2 h2
      all_goals simp [he, hf]
  exact fun p hp => hle hp

open Classical in
lemma evalMatching_monomial_subset {R ι κ : Type*} [CommRing R] (m s : Finset (ι × κ))
    (hm : IsMatching m) (hsub : s ⊆ m) :
    evalMatching m hm (matchingMonomial (R := R) s) = 1 := by
  unfold matchingMonomial evalMatching
  change (aeval (R := R) (fun e : ι × κ => if e ∈ m then (1 : R) else 0)) (∏ e ∈ s, X e) = 1
  rw [map_prod]
  simp only [aeval_X]
  exact Finset.prod_eq_one fun e he => if_pos (hsub he)

open Classical in
lemma evalMatching_monomial_not_subset {R ι κ : Type*} [CommRing R] (m s : Finset (ι × κ))
    (hm : IsMatching m) (hsub : ¬ s ⊆ m) :
    evalMatching m hm (matchingMonomial (R := R) s) = 0 := by
  unfold matchingMonomial evalMatching
  change (aeval (R := R) (fun e : ι × κ => if e ∈ m then (1 : R) else 0)) (∏ e ∈ s, X e) = 0
  rw [map_prod]
  simp only [aeval_X]
  rw [Finset.not_subset] at hsub
  obtain ⟨e, hes, hem⟩ := hsub
  exact Finset.prod_eq_zero hes (if_neg hem)

lemma mk_X_pow_eq {R ι κ : Type*} [CommRing R] (e : ι × κ) :
    ∀ k : ℕ, 1 ≤ k →
      (Ideal.Quotient.mkₐ R (matchingIdeal R ι κ)) (X e ^ k) =
        (Ideal.Quotient.mkₐ R (matchingIdeal R ι κ)) (X e) := by
  have hidem : (Ideal.Quotient.mkₐ R (matchingIdeal R ι κ)) (X e) ^ 2 =
      (Ideal.Quotient.mkₐ R (matchingIdeal R ι κ)) (X e) := by
    have hmem : (X e : MvPolynomial (ι × κ) R) ^ 2 - X e ∈ matchingIdeal R ι κ :=
      Ideal.subset_span (Or.inl ⟨e, rfl⟩)
    have h0 : Ideal.Quotient.mk (matchingIdeal R ι κ) (X e ^ 2 - X e) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    change (Ideal.Quotient.mk (matchingIdeal R ι κ) (X e)) ^ 2 =
      Ideal.Quotient.mk (matchingIdeal R ι κ) (X e)
    rw [← map_pow]
    exact sub_eq_zero.mp (by simpa [map_sub] using h0)
  intro k hk
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [pow_succ, map_mul, ih (by omega), ← sq, hidem]

end Proof_arxiv_2203_10237

open Proof_arxiv_2203_10237

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10237.main := by
  classical
  intro R ι κ _ _ _ _ t v
  constructor
  · rw [linearIndependent_iff]
    intro l hl
    by_contra hne
    have hsupp : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
    obtain ⟨m, hm_supp, hm_min⟩ := Finset.exists_min_image l.support (fun s => s.val.card) hsupp
    have hval := congrArg (evalMatching m.val m.prop.1) hl
    rw [Finsupp.linearCombination_apply, map_finsuppSum, map_zero] at hval
    have hsum : (l.sum fun s c => evalMatching m.val m.prop.1 (c • v s)) =
        l m := by
      rw [Finsupp.sum]
      refine (Finset.sum_eq_single m ?_ ?_).trans ?_
      · intro s hs hsm
        simp only [AlgHom.map_smul_of_tower, smul_eq_mul]
        have hnsub : ¬ (s.val ⊆ m.val) := by
          intro hsub
          have hcard := hm_min s hs
          exact hsm (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard))
        change l s * evalMatching m.val m.prop.1 (matchingMonomial s.val) = 0
        rw [evalMatching_monomial_not_subset m.val s.val m.prop.1 hnsub, mul_zero]
      · intro hm_n
        exact absurd hm_supp hm_n
      · simp only [AlgHom.map_smul_of_tower, smul_eq_mul]
        change l m * evalMatching m.val m.prop.1 (matchingMonomial m.val) = l m
        rw [evalMatching_monomial_subset m.val m.val m.prop.1 Finset.Subset.rfl, mul_one]
    rw [hsum] at hval
    exact (Finsupp.mem_support_iff.mp hm_supp) hval
  · apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨s, rfl⟩
      refine ⟨∏ e ∈ s.val, X e, ?_, rfl⟩
      rw [SetLike.mem_coe, mem_restrictTotalDegree]
      calc (∏ e ∈ s.val, (X e : MvPolynomial (ι × κ) R)).totalDegree
          ≤ ∑ e ∈ s.val, (X e : MvPolynomial (ι × κ) R).totalDegree :=
            totalDegree_finsetProd _ _
        _ = ∑ _e ∈ s.val, 1 := Finset.sum_congr rfl (fun _ _ => totalDegree_X _)
        _ = s.val.card := by simp
        _ ≤ t := s.prop.2
    · refine Submodule.map_le_iff_le_comap.mpr fun p hp => ?_
      rw [mem_restrictTotalDegree] at hp
      rw [p.as_sum, Submodule.mem_comap, map_sum]
      refine Submodule.sum_mem _ fun d hd => ?_
      have hd_le : (d.sum fun _ k => k) ≤ t := (le_totalDegree hd).trans hp
      have hmon : (Ideal.Quotient.mkₐ R (matchingIdeal R ι κ)) (monomial d (coeff d p)) =
          coeff d p • matchingMonomial (R := R) d.support := by
        have hmul : monomial d (coeff d p) = C (coeff d p) * monomial d 1 := by
          simp [C_mul_monomial]
        rw [hmul, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        congr 1
        rw [monomial_eq, map_one, one_mul]
        change (Ideal.Quotient.mkₐ R (matchingIdeal R ι κ)) (∏ e ∈ d.support, X e ^ d e) =
          matchingMonomial (R := R) d.support
        rw [matchingMonomial]
        simp only [map_prod]
        exact Finset.prod_congr rfl fun e he =>
          mk_X_pow_eq e (d e) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he))
      change (Ideal.Quotient.mkₐ R (matchingIdeal R ι κ)) (monomial d (coeff d p)) ∈
        Submodule.span R (Set.range v)
      rw [hmon]
      refine Submodule.smul_mem _ _ ?_
      have hcard_le : d.support.card ≤ t := by
        calc d.support.card = ∑ _e ∈ d.support, 1 := by simp
          _ ≤ ∑ e ∈ d.support, d e := Finset.sum_le_sum fun e he =>
              Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
          _ = d.sum (fun _ k => k) := rfl
          _ ≤ t := hd_le
      by_cases hM : IsMatching d.support
      · exact Submodule.subset_span ⟨⟨d.support, hM, hcard_le⟩, rfl⟩
      · simp only [IsMatching, not_forall, not_and] at hM
        obtain ⟨e, he, f, hf, hef, hrc⟩ := hM
        have hzero_ef : (Ideal.Quotient.mkₐ R (matchingIdeal R ι κ)) (X e * X f) = 0 := by
          have hmem : (X e * X f : MvPolynomial (ι × κ) R) ∈ matchingIdeal R ι κ := by
            refine Ideal.subset_span (Or.inr ⟨e, f, hef, ?_, rfl⟩)
            by_cases h1 : e.1 = f.1
            · exact Or.inl h1
            · exact Or.inr (not_not.mp (hrc h1))
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        have hzero_mon : matchingMonomial (R := R) d.support = 0 := by
          unfold matchingMonomial
          change (Ideal.Quotient.mkₐ R (matchingIdeal R ι κ)) (∏ x ∈ d.support, X x) = 0
          rw [← Finset.mul_prod_erase d.support _ he,
            ← Finset.mul_prod_erase (d.support.erase e) _ (Finset.mem_erase.mpr ⟨hef.symm, hf⟩)]
          rw [← mul_assoc, map_mul, hzero_ef, zero_mul]
        rw [hzero_mon]
        exact Submodule.zero_mem _
