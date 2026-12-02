import OMAStatements.S_arxiv_2203_10237
import Mathlib

namespace W258M
open MvPolynomial OMA.S_arxiv_2203_10237

theorem idem {R ι κ : Type*} [CommRing R] (e : ι × κ) (k : ℕ) :
    (Ideal.Quotient.mk (matchingIdeal R ι κ) (X e)) ^ (k + 1) =
      Ideal.Quotient.mk (matchingIdeal R ι κ) (X e) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← map_mul, Ideal.Quotient.eq]
    apply Ideal.subset_span
    exact Or.inl ⟨e, by ring⟩

theorem nonmatch_zero {R ι κ : Type*} [CommRing R] (S : Finset (ι × κ)) (hS : ¬ IsMatching S) :
    ∏ e ∈ S, Ideal.Quotient.mk (matchingIdeal R ι κ) (X e) = 0 := by
  classical
  have hS' : ∃ e ∈ S, ∃ f ∈ S, e ≠ f ∧ (e.1 = f.1 ∨ e.2 = f.2) := by
    by_contra hcon
    apply hS
    intro e he f hf hef
    by_contra h
    apply hcon
    refine ⟨e, he, f, hf, hef, ?_⟩
    tauto
  obtain ⟨e, he, f, hf, hef, hc'⟩ := hS'
  have hz : Ideal.Quotient.mk (matchingIdeal R ι κ) (X e * X f) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.subset_span (Set.mem_union_right _ ⟨e, f, hef, hc', rfl⟩))
  rw [← Finset.mul_prod_erase S _ he,
    ← Finset.mul_prod_erase (S.erase e) _ (Finset.mem_erase.2 ⟨fun h => hef h.symm, hf⟩),
    ← mul_assoc, ← map_mul, hz, zero_mul]

open Classical in
theorem evalExists {R ι κ : Type*} [CommRing R] (A : Finset (ι × κ)) (hA : IsMatching A) :
    ∃ ψ : (MvPolynomial (ι × κ) R ⧸ matchingIdeal R ι κ) →ₐ[R] R,
      ∀ s : Finset (ι × κ), ψ (matchingMonomial s) = if s ⊆ A then 1 else 0 := by
  classical
  let f : ι × κ → R := fun e => if e ∈ A then 1 else 0
  have hI : ∀ a, a ∈ matchingIdeal R ι κ → aeval f a = 0 := by
    have : matchingIdeal R ι κ ≤ RingHom.ker (aeval (R := R) f).toRingHom := by
      unfold matchingIdeal
      rw [Ideal.span_le]
      rintro p (⟨e, rfl⟩ | ⟨e, g, hef, hc, rfl⟩)
      · simp only [SetLike.mem_coe, RingHom.mem_ker]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_pow, aeval_X, f]
        split_ifs <;> simp
      · simp only [SetLike.mem_coe, RingHom.mem_ker]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_X, f]
        by_cases he : e ∈ A
        · by_cases hg : g ∈ A
          · exfalso
            have := hA e he g hg hef
            rcases hc with h | h
            · exact this.1 h
            · exact this.2 h
          · simp [hg]
        · simp [he]
    intro a ha
    exact this ha
  refine ⟨Ideal.Quotient.liftₐ (matchingIdeal R ι κ) (aeval f) hI, ?_⟩
  intro s
  unfold matchingMonomial
  have h := AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp (matchingIdeal R ι κ) (aeval f) hI)
    (∏ e ∈ s, X e)
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h
  rw [h]
  simp only [map_prod, aeval_X, f]
  rw [Finset.prod_boole]
  simp only [Finset.subset_iff]

end W258M

open MvPolynomial OMA.S_arxiv_2203_10237 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10237.main := by
  intro R ι κ _ _ _ _ t
  classical
  intro v
  refine ⟨?_, ?_⟩
  · rw [linearIndependent_iff']
    intro s g hg
    have key : ∀ n : ℕ, ∀ i ∈ s, i.val.card = n → g i = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro i hi hn
        obtain ⟨ψ, hψ⟩ := W258M.evalExists (R := R) i.val i.prop.1
        have h2 := congrArg ψ hg
        rw [map_sum, map_zero] at h2
        simp only [map_smul, smul_eq_mul, v, hψ] at h2
        rw [Finset.sum_eq_single i] at h2
        · simpa using h2
        · intro j hj hji
          split_ifs with hsub
          · have hne : j.val ≠ i.val := fun h => hji (Subtype.ext h)
            have hlt : j.val.card < i.val.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
            rw [ih _ (hn ▸ hlt) j hj rfl, zero_mul]
          · simp
        · intro h; exact absurd hi h
    intro i hi
    exact key _ i hi rfl
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      refine ⟨∏ e ∈ s.val, X e, ?_, rfl⟩
      rw [SetLike.mem_coe, mem_restrictTotalDegree]
      refine (totalDegree_finsetProd _ _).trans ?_
      simp only [totalDegree_X, Finset.sum_const, smul_eq_mul, mul_one]
      exact s.prop.2
    · rw [Submodule.map_le_iff_le_comap]
      intro p hp
      rw [Submodule.mem_comap]
      rw [mem_restrictTotalDegree] at hp
      rw [p.as_sum, map_sum]
      apply Submodule.sum_mem
      intro d hd
      have hsm : (Ideal.Quotient.mkₐ R (matchingIdeal R ι κ)).toLinearMap (monomial d (coeff d p))
          = coeff d p • Ideal.Quotient.mk (matchingIdeal R ι κ) (monomial d 1) := by
        rw [← Ideal.Quotient.mkₐ_eq_mk R, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
        rfl
      rw [hsm]
      apply Submodule.smul_mem
      have hprod : Ideal.Quotient.mk (matchingIdeal R ι κ) (monomial d (1 : R)) =
          ∏ e ∈ d.support, Ideal.Quotient.mk (matchingIdeal R ι κ) (X e) := by
        rw [monomial_eq, C_1, one_mul, Finsupp.prod, map_prod]
        apply Finset.prod_congr rfl
        intro e he
        rw [map_pow]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.1 he)
        rw [hk]
        exact W258M.idem e k
      rw [hprod]
      by_cases hm : IsMatching d.support
      · have hcard : d.support.card ≤ t := by
          have h1 := le_totalDegree hd
          have h2 : d.support.card ≤ d.sum (fun _ e => e) := by
            rw [Finset.card_eq_sum_ones, Finsupp.sum]
            apply Finset.sum_le_sum
            intro e he
            exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 he)
          omega
        apply Submodule.subset_span
        refine ⟨⟨d.support, hm, hcard⟩, ?_⟩
        simp only [v, matchingMonomial, map_prod]
      · rw [W258M.nonmatch_zero _ hm]
        exact Submodule.zero_mem _
