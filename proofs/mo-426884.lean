import OMAStatements.S_mo_426884

open PowerSeries OMA.S_mo_426884

private theorem sumMapMul {R : Type*} [CommRing R] (a : R) (m : Multiset R) :
    (m.map (a * ·)).sum = a * m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih => simp [ih, mul_add]

private theorem sumChains {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    (chainWeights f n).sum = coeff n (derivative R f) -
      ∑ k ∈ Finset.range n, coeff n (f ^ k) * (chainWeights f k).sum := by
  conv_lhs => rw [chainWeights]
  let s : Multiset R →+ R := Multiset.sumAddMonoidHom
  change s _ = _
  simp only [map_add, map_sum, s, Multiset.coe_sumAddMonoidHom,
    Multiset.sum_singleton, neg_mul, Multiset.sum_map_neg, sumMapMul, Finset.sum_neg_distrib]
  have hs : (∑ k : Fin n, ∑ p ∈ (Finset.range (k : ℕ)).finsuppAntidiag n,
      (∏ i ∈ Finset.range (k : ℕ), coeff (p i) f) * (chainWeights f k).sum) =
      ∑ k ∈ Finset.range n, coeff n (f ^ k) * (chainWeights f k).sum := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun k : ℕ => coeff n (f ^ k) * (chainWeights f k).sum) n]
    apply Finset.sum_congr rfl
    intro k hk
    rw [coeff_pow, Finset.sum_mul]
  rw [hs, sub_eq_add_neg]

private theorem shiftFactor {R : Type*} [CommRing R] {f : PowerSeries R}
    (h0 : constantCoeff f = 0) (h1 : coeff 1 f = 1) :
    ∃ p : PowerSeries R, f = X * p ∧ constantCoeff p = 1 := by
  obtain ⟨p, hp⟩ := X_dvd_iff.mpr h0
  refine ⟨p, hp, ?_⟩
  rw [hp] at h1
  simpa [coeff_zero_eq_constantCoeff] using h1

private theorem triangular {R : Type*} [CommRing R] {f : PowerSeries R}
    (h0 : constantCoeff f = 0) (h1 : coeff 1 f = 1) (n : ℕ) :
    coeff n (f ^ n) = 1 ∧ ∀ k, n < k → coeff n (f ^ k) = 0 := by
  obtain ⟨p, hp, hcp⟩ := shiftFactor h0 h1
  constructor
  · rw [hp, mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff, map_pow, hcp, one_pow]
  · intro k hk
    rw [hp, mul_pow, coeff_X_pow_mul', if_neg (not_le_of_gt hk)]

private theorem coeffComposition {R : Type*} [CommRing R] {f : PowerSeries R}
    (h0 : constantCoeff f = 0) (h1 : coeff 1 f = 1)
    (g : PowerSeries R) (n : ℕ) :
    coeff n (subst f g) =
      (∑ k ∈ Finset.range n, coeff n (f ^ k) * coeff k g) + coeff n g := by
  obtain ⟨hd, ht⟩ := triangular h0 h1 n
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' h0)]
  have hs : Function.support (fun k : ℕ => coeff k g • coeff n (f ^ k)) ⊆
      (Finset.range (n + 1) : Set ℕ) := by
    intro k hk
    by_contra! h
    have hnk : n < k := by simpa using h
    apply hk
    change coeff k g • coeff n (f ^ k) = 0
    rw [ht k hnk, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_range_succ, hd, smul_eq_mul, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [smul_eq_mul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_426884.main := by
  intro R _ f inv hf0 hf1 hi0 hi n
  let g := subst inv (derivative R f)
  have hg : subst f g = derivative R f := by
    dsimp [g]
    rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hi0)
      (HasSubst.of_constantCoeff_zero' hf0), hi, ← map_algebraMap_eq_subst_X]
    simp
  change coeff n g = _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc := coeffComposition hf0 hf1 g n
    rw [hg] at hc
    rw [sumChains]
    have hs : (∑ k ∈ Finset.range n, coeff n (f ^ k) * (chainWeights f k).sum) =
        ∑ k ∈ Finset.range n, coeff n (f ^ k) * coeff k g := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [ih k (Finset.mem_range.mp hk)]
    rw [hs, hc, add_sub_cancel_left]
