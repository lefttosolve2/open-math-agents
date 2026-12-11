import OMAStatements.S_mo_195233

open OMA.S_mo_195233 MvPolynomial Matrix

namespace Proof_mo_195233

private lemma X_eq_monomial {k : ℕ} (a : Fin k) :
    (MvPolynomial.X a : MvPolynomial (Fin k) ℚ) =
      MvPolynomial.monomial (Finsupp.single a 1) (1 : ℚ) := by
  rw [← pow_one (MvPolynomial.X a), MvPolynomial.X_pow_eq_monomial]

private lemma finsupp_degree_add {k : ℕ} (u v : Fin k →₀ ℕ) :
    (u + v).degree = u.degree + v.degree :=
  map_add Finsupp.degree u v

private lemma coe_sym_sum {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SymPoly k) :
    (∑ i ∈ s, f i : SymPoly k).1 = ∑ i ∈ s, (f i).1 :=
  map_sum (MvPolynomial.symmetricSubalgebra (Fin k) ℚ).val f s

private lemma weight_one_eq_degree {k : ℕ} (d : Fin k →₀ ℕ) :
    Finsupp.weight (1 : Fin k → ℕ) d = d.degree := by
  simp [Finsupp.weight, Finsupp.degree, Finsupp.linearCombination, Finsupp.sum]
  rfl

private lemma isHomogeneous_degree {k c : ℕ} {p : MvPolynomial (Fin k) ℚ}
    (hp : p.IsHomogeneous c) {d : Fin k →₀ ℕ} (hd : d ∈ p.support) : d.degree = c := by
  rw [← weight_one_eq_degree]
  exact hp (MvPolynomial.mem_support_iff.mp hd)

private lemma isHomogeneous_smul {k c : ℕ} (r : ℚ) {p : MvPolynomial (Fin k) ℚ}
    (hp : p.IsHomogeneous c) : (r • p).IsHomogeneous c := by
  rw [Algebra.smul_def]
  have h := (MvPolynomial.isHomogeneous_C (Fin k) r).mul hp
  simpa using h

private lemma homComp_eq_self {k c : ℕ} {p : MvPolynomial (Fin k) ℚ} (hp : p.IsHomogeneous c) :
    MvPolynomial.homogeneousComponent c p = p := by
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with h
  · rfl
  · symm
    by_contra hne
    exact h (isHomogeneous_degree hp (MvPolynomial.mem_support_iff.mpr hne))

private lemma homComp_eq_zero {k c m : ℕ} {p : MvPolynomial (Fin k) ℚ} (hp : p.IsHomogeneous c)
    (h : c ≠ m) : MvPolynomial.homogeneousComponent m p = 0 := by
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
  split_ifs with hd
  · by_contra hne
    exact h ((isHomogeneous_degree hp (MvPolynomial.mem_support_iff.mpr hne)).symm.trans hd)
  · rfl

private lemma homComp_one (k m : ℕ) :
    MvPolynomial.homogeneousComponent m (1 : MvPolynomial (Fin k) ℚ) =
      if m = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    exact homComp_eq_self (MvPolynomial.isHomogeneous_one (Fin k) ℚ)
  · exact homComp_eq_zero (MvPolynomial.isHomogeneous_one (Fin k) ℚ) (Ne.symm h)

/-! ### Section 1: Coefficients of `hsymm` and the `hsymm`–`esymm` identity -/

private noncomputable def completeHomogVal (k : ℕ) (r : ℤ) : MvPolynomial (Fin k) ℚ :=
  (completeHomog k r).1

private lemma completeHomogVal_ofNat (k m : ℕ) :
    completeHomogVal k (m : ℤ) = MvPolynomial.hsymm (Fin k) ℚ m := rfl

private lemma completeHomogVal_neg {k : ℕ} {r : ℤ} (hr : r < 0) :
    completeHomogVal k r = 0 := by
  cases r with
  | ofNat m => exact absurd hr (not_lt.mpr (Int.natCast_nonneg m))
  | negSucc m => rfl

private lemma multiset_map_X_prod {k : ℕ} (m : Multiset (Fin k)) :
    (m.map (MvPolynomial.X : Fin k → MvPolynomial (Fin k) ℚ)).prod =
      MvPolynomial.monomial m.toFinsupp (1 : ℚ) := by
  induction m using Multiset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.singleton_add, map_add,
        Multiset.toFinsupp_singleton, X_eq_monomial, MvPolynomial.monomial_mul, mul_one]

private lemma toFinsupp_degree {k : ℕ} (m : Multiset (Fin k)) :
    m.toFinsupp.degree = m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.card_cons, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton,
        finsupp_degree_add, Finsupp.degree_single, ih]
      omega

private lemma coeff_hsymm (k m : ℕ) (d : Fin k →₀ ℕ) :
    MvPolynomial.coeff d (MvPolynomial.hsymm (Fin k) ℚ m) =
      if d.degree = m then (1 : ℚ) else 0 := by
  rw [MvPolynomial.hsymm, MvPolynomial.coeff_sum]
  have hterm : ∀ s : Sym (Fin k) m,
      MvPolynomial.coeff d (s.1.map (MvPolynomial.X : Fin k → MvPolynomial (Fin k) ℚ)).prod =
        if s.1.toFinsupp = d then (1 : ℚ) else 0 := by
    intro s
    rw [multiset_map_X_prod, MvPolynomial.coeff_monomial]
  simp_rw [hterm]
  split_ifs with hd
  · have hcard : d.toMultiset.card = m := by
      have := toFinsupp_degree d.toMultiset
      rw [Finsupp.toMultiset_toFinsupp] at this
      omega
    let s₀ : Sym (Fin k) m := ⟨d.toMultiset, hcard⟩
    rw [Finset.sum_eq_single s₀]
    · simp [s₀]
    · intro s _ hs
      rw [if_neg]
      intro h
      apply hs
      apply Subtype.ext
      apply Multiset.toFinsupp.injective
      simpa [s₀] using h
    · intro h
      exact absurd (Finset.mem_univ s₀) h
  · apply Finset.sum_eq_zero
    intro s _
    rw [if_neg]
    intro h
    apply hd
    rw [← h, toFinsupp_degree, s.2]

private lemma hsymm_isHomogeneous (k m : ℕ) :
    (MvPolynomial.hsymm (Fin k) ℚ m).IsHomogeneous m := by
  intro d hd
  rw [coeff_hsymm] at hd
  rw [weight_one_eq_degree]
  split_ifs at hd with h
  · exact h
  · exact absurd rfl hd

private noncomputable def esymmErase (k : ℕ) (j : Fin k) (s : ℕ) : MvPolynomial (Fin k) ℚ :=
  ∑ t ∈ (Finset.univ.erase j).powersetCard s, ∏ p ∈ t, MvPolynomial.X p

private lemma prod_X_eq_monomial {k : ℕ} (t : Finset (Fin k)) :
    (∏ p ∈ t, (MvPolynomial.X p : MvPolynomial (Fin k) ℚ)) =
      MvPolynomial.monomial (∑ p ∈ t, Finsupp.single p 1) (1 : ℚ) := by
  induction t using Finset.cons_induction with
  | empty => simp [MvPolynomial.monomial_zero']
  | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, X_eq_monomial,
        MvPolynomial.monomial_mul, mul_one]

private lemma degree_sum_single {k : ℕ} (t : Finset (Fin k)) :
    (∑ p ∈ t, Finsupp.single p (1 : ℕ)).degree = t.card := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.sum_cons, finsupp_degree_add, Finsupp.degree_single, ih, Finset.card_cons]
      omega

private lemma sum_single_le_iff {k : ℕ} (t : Finset (Fin k)) (d : Fin k →₀ ℕ) :
    (∑ p ∈ t, Finsupp.single p (1 : ℕ)) ≤ d ↔ t ⊆ d.support := by
  rw [Finsupp.le_def]
  constructor
  · intro h p hp
    rw [Finsupp.mem_support_iff]
    have hp1 : (∑ q ∈ t, Finsupp.single q (1 : ℕ)) p = 1 := by
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        simp [Finsupp.single_eq_of_ne (Ne.symm hqp)]
      · intro hpn
        exact absurd hp hpn
    have := h p
    omega
  · intro h p
    rw [Finsupp.finsetSum_apply]
    by_cases hp : p ∈ t
    · rw [Finset.sum_eq_single p]
      · simp only [Finsupp.single_eq_same]
        have hmem : p ∈ d.support := h hp
        rw [Finsupp.mem_support_iff] at hmem
        omega
      · intro q _ hqp
        simp [Finsupp.single_eq_of_ne (Ne.symm hqp)]
      · intro hpn
        exact absurd hp hpn
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro q hq
        exact Finsupp.single_eq_of_ne (fun hqp => hp (hqp ▸ hq))

private lemma sum_esymmErase_mul_completeHomog (k : ℕ) (j : Fin k) (m : ℕ) :
    ∑ r : Fin k,
      completeHomogVal k ((m : ℤ) - (k - 1 : ℤ) + (r : ℤ)) *
        ((-1 : ℚ) ^ (k - 1 - r.1) • esymmErase k j (k - 1 - r.1)) =
      (MvPolynomial.X j : MvPolynomial (Fin k) ℚ) ^ m := by
  ext d
  rw [MvPolynomial.coeff_sum, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  have hrev :
      ∑ r : Fin k,
        MvPolynomial.coeff d
          (completeHomogVal k ((m : ℤ) - (k - 1 : ℤ) + (r : ℤ)) *
            ((-1 : ℚ) ^ (k - 1 - r.1) • esymmErase k j (k - 1 - r.1))) =
      ∑ s ∈ Finset.range k,
        (-1 : ℚ) ^ s *
          MvPolynomial.coeff d
            (esymmErase k j s * completeHomogVal k ((m : ℤ) - (s : ℤ))) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun r => ?_
    have hr : (Fin.revPerm r).1 = k - 1 - r.1 := by
      simp [Fin.revPerm, Fin.val_rev]
      omega
    have hsub : (m : ℤ) - (k - 1 : ℤ) + (r : ℤ) = (m : ℤ) - ((Fin.revPerm r).1 : ℤ) := by
      omega
    rw [hsub, hr, mul_comm (completeHomogVal k _), smul_mul_assoc, MvPolynomial.coeff_smul,
      smul_eq_mul]
  rw [hrev]
  have hcoeff_term : ∀ s ∈ Finset.range k,
      MvPolynomial.coeff d (esymmErase k j s * completeHomogVal k ((m : ℤ) - (s : ℤ))) =
        if d.degree = m then
          (((d.support.erase j).powersetCard s).card : ℚ)
        else 0 := by
    intro s hs
    rw [esymmErase, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hinner : ∀ t ∈ (Finset.univ.erase j).powersetCard s,
        MvPolynomial.coeff d ((∏ p ∈ t, MvPolynomial.X p) *
            completeHomogVal k ((m : ℤ) - (s : ℤ))) =
          if d.degree = m ∧ t ⊆ d.support.erase j then (1 : ℚ) else 0 := by
      intro t ht
      rw [prod_X_eq_monomial, MvPolynomial.coeff_monomial_mul']
      have hcard_t : t.card = s := (Finset.mem_powersetCard.mp ht).2
      have ht_erase : t ⊆ Finset.univ.erase j := (Finset.mem_powersetCard.mp ht).1
      by_cases hle : ∑ p ∈ t, Finsupp.single p (1 : ℕ) ≤ d
      · rw [if_pos hle]
        have ht_sub : t ⊆ d.support := (sum_single_le_iff t d).mp hle
        have ht_sub_e : t ⊆ d.support.erase j := by
          intro p hp
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (ht_erase hp)).1, ht_sub hp⟩
        have hdeg_le : s ≤ d.degree := by
          rw [← hcard_t, ← degree_sum_single]
          exact Finsupp.degree_mono hle
        have hdeg_sub : (d - ∑ p ∈ t, Finsupp.single p 1).degree = d.degree - s := by
          have hadd : (d - ∑ p ∈ t, Finsupp.single p 1) + ∑ p ∈ t, Finsupp.single p 1 = d :=
            tsub_add_cancel_of_le hle
          have := congr_arg Finsupp.degree hadd
          rw [finsupp_degree_add, degree_sum_single, hcard_t] at this
          omega
        by_cases hsm : s ≤ m
        · have heq : (m : ℤ) - (s : ℤ) = ((m - s : ℕ) : ℤ) := by omega
          rw [heq, completeHomogVal_ofNat, coeff_hsymm, hdeg_sub, one_mul]
          by_cases hdm : d.degree = m
          · rw [if_pos (by omega), if_pos ⟨hdm, ht_sub_e⟩]
          · rw [if_neg (by omega), if_neg (by tauto)]
        · rw [completeHomogVal_neg (by omega), MvPolynomial.coeff_zero, mul_zero, if_neg]
          rintro ⟨hdm, _⟩
          omega
      · rw [if_neg hle, if_neg]
        rintro ⟨_, ht_sub_e⟩
        exact hle ((sum_single_le_iff t d).mpr (ht_sub_e.trans (Finset.erase_subset j d.support)))
    rw [Finset.sum_congr rfl hinner]
    split_ifs with hdm
    · simp_rw [hdm, true_and]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext t
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨_, hc⟩, hsub⟩
        exact ⟨hsub, hc⟩
      · rintro ⟨hsub, hc⟩
        refine ⟨⟨?_, hc⟩, hsub⟩
        intro p hp
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hsub hp)).1, Finset.mem_univ p⟩
    · simp [hdm]
  by_cases hdm : d.degree = m
  · have hsum_pow :
        ∑ s ∈ Finset.range k,
          (-1 : ℚ) ^ s *
            MvPolynomial.coeff d
              (esymmErase k j s * completeHomogVal k ((m : ℤ) - (s : ℤ))) =
        ∑ t ∈ (d.support.erase j).powerset, (-1 : ℚ) ^ t.card := by
      have hcard_lt : (d.support.erase j).card < k := by
        have hsub : d.support.erase j ⊆ Finset.univ.erase j :=
          Finset.erase_subset_erase j (Finset.subset_univ _)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at hle
        have hpos : 0 < k := Fin.pos j
        omega
      rw [Finset.sum_powerset_apply_card (fun s => (-1 : ℚ) ^ s)]
      have hsub_rng : Finset.range ((d.support.erase j).card + 1) ⊆ Finset.range k :=
        Finset.range_mono (Nat.succ_le_of_lt hcard_lt)
      rw [← Finset.sum_subset hsub_rng]
      · refine Finset.sum_congr rfl fun s hs => ?_
        rw [hcoeff_term s (hsub_rng hs), if_pos hdm, Finset.card_powersetCard]
        simp [nsmul_eq_mul, mul_comm]
      · intro s hs hnot
        rw [hcoeff_term s hs, if_pos hdm]
        have hgt : (d.support.erase j).card < s := by
          simp only [Finset.mem_range] at hnot
          omega
        simp [Finset.powersetCard_eq_empty.mpr hgt]
    rw [hsum_pow]
    have hint : (∑ t ∈ (d.support.erase j).powerset, (-1 : ℚ) ^ t.card) =
        ((∑ t ∈ (d.support.erase j).powerset, (-1 : ℤ) ^ t.card : ℤ) : ℚ) := by
      push_cast
      rfl
    rw [hint, Finset.sum_powerset_neg_one_pow_card]
    by_cases hempty : d.support.erase j = ∅
    · rw [if_pos hempty]
      have hd_eq : d = Finsupp.single j m := by
        ext p
        rcases eq_or_ne p j with rfl | hp
        · have hsub : d.support ⊆ {p} := by
            intro q hq
            by_contra hqj
            rw [Finset.mem_singleton] at hqj
            have : q ∈ d.support.erase p := Finset.mem_erase.mpr ⟨hqj, hq⟩
            rw [hempty] at this
            exact Finset.notMem_empty q this
          have hdeg : d.degree = d p := by
            change ∑ q ∈ d.support, d q = d p
            rw [Finset.sum_subset hsub]
            · simp
            · intro q _ hqn
              exact Finsupp.notMem_support_iff.mp hqn
          rw [Finsupp.single_eq_same, ← hdeg, hdm]
        · rw [Finsupp.single_eq_of_ne hp]
          by_contra hne
          have : p ∈ d.support.erase j :=
            Finset.mem_erase.mpr ⟨hp, Finsupp.mem_support_iff.mpr hne⟩
          rw [hempty] at this
          exact Finset.notMem_empty p this
      simp [hd_eq]
    · rw [if_neg hempty]
      have hd_ne : Finsupp.single j m ≠ d := by
        intro h
        apply hempty
        rw [← h]
        ext p
        simp only [Finset.mem_erase, Finsupp.mem_support_iff, Finset.notMem_empty, iff_false,
          not_and]
        intro hp
        rw [Finsupp.single_eq_of_ne hp]
        exact not_not.mpr rfl
      simp [hd_ne]
  · have hzero : ∀ s ∈ Finset.range k,
        (-1 : ℚ) ^ s *
          MvPolynomial.coeff d
            (esymmErase k j s * completeHomogVal k ((m : ℤ) - (s : ℤ))) = 0 := by
      intro s hs
      rw [hcoeff_term s hs, if_neg hdm, mul_zero]
    rw [Finset.sum_eq_zero hzero]
    have hd_ne : Finsupp.single j m ≠ d := by
      intro h
      apply hdm
      rw [← h, Finsupp.degree_single]
    rw [if_neg hd_ne]

/-! ### Section 2: Alternants, Vandermonde, Jacobi–Trudi, and Grothendieck Bialternant -/

private def rho (k : ℕ) (i : Fin k) : ℕ := k - 1 - i.1

private noncomputable def alternant (k : ℕ) (a : Fin k → ℕ) : MvPolynomial (Fin k) ℚ :=
  Matrix.det (Matrix.of fun i j : Fin k => (MvPolynomial.X j : MvPolynomial (Fin k) ℚ) ^ a i)

private noncomputable def vander (k : ℕ) : MvPolynomial (Fin k) ℚ :=
  alternant k (rho k)

private lemma vander_eq_prod (k : ℕ) :
    vander k =
      ∏ p : Fin k, ∏ q ∈ Finset.Ioi p,
        ((MvPolynomial.X p : MvPolynomial (Fin k) ℚ) - MvPolynomial.X q) := by
  unfold vander alternant rho
  have hmat :
      (Matrix.of fun i j : Fin k =>
          (MvPolynomial.X j : MvPolynomial (Fin k) ℚ) ^ (k - 1 - i.1)) =
        (Matrix.projVandermonde (1 : Fin k → MvPolynomial (Fin k) ℚ) MvPolynomial.X)ᵀ := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.projVandermonde,
      Matrix.rectVandermonde, Pi.one_apply, one_pow, one_mul, Fin.val_rev]
    congr 1
    have := i.2
    omega
  rw [hmat, Matrix.det_transpose, Matrix.det_projVandermonde]
  simp

private lemma jtMatrix_mul_esymm (k : ℕ) (α : Fin k → ℕ) :
    (Matrix.of fun i r : Fin k => completeHomogVal k ((α i : ℤ) - (i : ℤ) + (r : ℤ))) *
      (Matrix.of fun r j : Fin k =>
        (-1 : ℚ) ^ (k - 1 - r.1) • esymmErase k j (k - 1 - r.1)) =
      Matrix.of fun i j : Fin k =>
        (MvPolynomial.X j : MvPolynomial (Fin k) ℚ) ^ (α i + rho k i) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have h := sum_esymmErase_mul_completeHomog k j (α i + rho k i)
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun r _ => ?_
  have heq : ((α i + rho k i : ℕ) : ℤ) - (k - 1 : ℤ) + (r : ℤ) =
      (α i : ℤ) - (i : ℤ) + (r : ℤ) := by
    simp only [rho]
    have := i.2
    omega
  rw [heq]

private lemma det_esymm_matrix (k : ℕ) :
    Matrix.det (Matrix.of fun r j : Fin k =>
        (-1 : ℚ) ^ (k - 1 - r.1) • esymmErase k j (k - 1 - r.1)) =
      vander k := by
  have h := congr_arg Matrix.det (jtMatrix_mul_esymm k 0)
  rw [Matrix.det_mul] at h
  have htri :
      Matrix.det (Matrix.of fun i r : Fin k =>
          completeHomogVal k (((0 : Fin k → ℕ) i : ℤ) - (i : ℤ) + (r : ℤ))) = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      simp only [Matrix.of_apply, Pi.zero_apply, Nat.cast_zero, zero_sub, neg_add_cancel]
      exact MvPolynomial.hsymm_zero (Fin k) ℚ
    · intro i r hir
      dsimp at hir
      simp only [Matrix.of_apply, Pi.zero_apply, Nat.cast_zero, zero_sub]
      apply completeHomogVal_neg
      omega
  rw [htri, one_mul] at h
  simpa [vander, alternant] using h

private lemma schurPoly_mul_vander (k : ℕ) (α : Fin k → ℕ) :
    (schurPoly k α).1 * vander k = alternant k (fun i => α i + rho k i) := by
  have hval : (schurPoly k α).1 =
      Matrix.det (Matrix.of fun i j : Fin k =>
        completeHomogVal k ((α i : ℤ) - (i : ℤ) + (j : ℤ))) := by
    unfold schurPoly
    change (MvPolynomial.symmetricSubalgebra (Fin k) ℚ).val (Matrix.det _) = _
    rw [AlgHom.map_det]
    rfl
  rw [hval, ← det_esymm_matrix k, ← Matrix.det_mul, jtMatrix_mul_esymm]
  rfl

private lemma grothendieckPoly_mul_vander (k : ℕ) (lam : Fin k → ℕ) :
    (grothendieckPoly k lam).1 * vander k =
      Matrix.det (Matrix.of fun i j : Fin k =>
        (MvPolynomial.X j : MvPolynomial (Fin k) ℚ) ^ (lam i + rho k i) *
          (1 - MvPolynomial.X j) ^ i.1) := by
  have hval : (grothendieckPoly k lam).1 =
      Matrix.det (Matrix.of fun i r : Fin k =>
        ∑ t ∈ Finset.range (i.1 + 1),
          ((-1 : ℚ) ^ t * (Nat.choose i.1 t : ℚ)) •
            completeHomogVal k ((lam i : ℤ) + (t : ℤ) - (i : ℤ) + (r : ℤ))) := by
    unfold grothendieckPoly
    change (MvPolynomial.symmetricSubalgebra (Fin k) ℚ).val (Matrix.det _) = _
    rw [AlgHom.map_det]
    congr 1
    refine Matrix.ext fun i r => ?_
    simp [completeHomogVal]
  rw [hval, ← det_esymm_matrix k, ← Matrix.det_mul]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hstep : ∀ t ∈ Finset.range (i.1 + 1),
      ∑ r : Fin k,
        (((-1 : ℚ) ^ t * (Nat.choose i.1 t : ℚ)) •
            completeHomogVal k ((lam i : ℤ) + (t : ℤ) - (i : ℤ) + (r : ℤ))) *
          ((-1 : ℚ) ^ (k - 1 - r.1) • esymmErase k j (k - 1 - r.1)) =
      ((-1 : ℚ) ^ t * (Nat.choose i.1 t : ℚ)) •
        (MvPolynomial.X j : MvPolynomial (Fin k) ℚ) ^ (lam i + t + rho k i) := by
    intro t _
    simp_rw [smul_mul_assoc]
    rw [← Finset.smul_sum]
    congr 1
    have h := sum_esymmErase_mul_completeHomog k j (lam i + t + rho k i)
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun r _ => ?_
    have heq : ((lam i + t + rho k i : ℕ) : ℤ) - (k - 1 : ℤ) + (r : ℤ) =
        (lam i : ℤ) + (t : ℤ) - (i : ℤ) + (r : ℤ) := by
      simp only [rho]
      omega
    rw [heq]
  rw [Finset.sum_congr rfl hstep]
  have hpow : (1 - (MvPolynomial.X j : MvPolynomial (Fin k) ℚ)) ^ i.1 =
      ∑ t ∈ Finset.range (i.1 + 1),
        ((-1 : ℚ) ^ t * (Nat.choose i.1 t : ℚ)) • (MvPolynomial.X j) ^ t := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [one_pow, mul_one, neg_pow, Algebra.smul_def, map_mul, map_pow, map_neg, map_one,
      map_natCast]
    ring
  rw [hpow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_smul_comm, ← pow_add]
  congr 2
  omega

/-! ### Section 3: Skew-symmetry, Schur basis of `SymPoly k`, and `grassmannIdeal` -/

private lemma rename_alternant (k : ℕ) (a : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    MvPolynomial.rename σ (alternant k a) = (Equiv.Perm.sign σ : ℚ) • alternant k a := by
  unfold alternant
  rw [AlgHom.map_det]
  have hmat :
      (MvPolynomial.rename σ).mapMatrix
          (Matrix.of fun i j : Fin k => (MvPolynomial.X j : MvPolynomial (Fin k) ℚ) ^ a i) =
        (Matrix.of fun i j : Fin k =>
          (MvPolynomial.X j : MvPolynomial (Fin k) ℚ) ^ a i).submatrix id σ := by
    refine Matrix.ext fun i j => ?_
    simp
  rw [hmat, Matrix.det_permute' σ]
  simp [Algebra.smul_def]

private lemma rename_vander (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    MvPolynomial.rename σ (vander k) = (Equiv.Perm.sign σ : ℚ) • vander k :=
  rename_alternant k (rho k) σ

private lemma alternant_eq_sum_monomial (k : ℕ) (a : Fin k → ℕ) :
    alternant k a =
      ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℚ) •
          MvPolynomial.monomial (∑ i : Fin k, Finsupp.single (σ i) (a i)) (1 : ℚ) := by
  unfold alternant
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, Algebra.smul_def, map_intCast]
  congr 1
  have hprod : ∀ s : Finset (Fin k),
      ∏ i ∈ s, (MvPolynomial.X (σ i) : MvPolynomial (Fin k) ℚ) ^ a i =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (σ i) (a i)) (1 : ℚ) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [MvPolynomial.monomial_zero']
    | cons x t hx ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul, mul_one]
  exact hprod Finset.univ

private lemma sum_single_perm_apply {k : ℕ} (σ : Equiv.Perm (Fin k)) (a : Fin k → ℕ) (j : Fin k) :
    (∑ i : Fin k, Finsupp.single (σ i) (a i)) j = a (σ.symm j) := by
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (σ.symm j)]
  · simp
  · intro i _ hi
    exact Finsupp.single_eq_of_ne (fun h => hi (by simpa using congr_arg σ.symm h.symm))
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma coeff_alternant_of_strictAnti {k : ℕ} {a : Fin k → ℕ} (ha : StrictAnti a)
    (d : Fin k →₀ ℕ) :
    MvPolynomial.coeff d (alternant k a) =
      if h : ∃ σ : Equiv.Perm (Fin k), ∀ j, d j = a (σ.symm j) then
        (Equiv.Perm.sign (Classical.choose h) : ℚ)
      else 0 := by
  rw [alternant_eq_sum_monomial, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  split_ifs with h
  · let σ₀ := Classical.choose h
    have hσ₀ : ∀ j, d j = a (σ₀.symm j) := Classical.choose_spec h
    rw [Finset.sum_eq_single σ₀]
    · rw [if_pos]
      ext j
      rw [sum_single_perm_apply, hσ₀]
    · intro σ _ hne
      rw [if_neg]
      intro heq
      apply hne
      ext i
      have h1 := congr_fun (congr_arg DFunLike.coe heq) (σ i)
      rw [sum_single_perm_apply, hσ₀, Equiv.symm_apply_apply] at h1
      have h2 := ha.injective h1
      have h3 := congr_arg σ₀ h2
      simp only [Equiv.apply_symm_apply] at h3
      exact congr_arg Fin.val h3.symm
    · intro hmem
      exact absurd (Finset.mem_univ σ₀) hmem
  · apply Finset.sum_eq_zero
    intro σ _
    rw [if_neg]
    intro heq
    apply h
    refine ⟨σ, fun j => ?_⟩
    rw [← heq, sum_single_perm_apply]

private lemma sum_single_id_apply {k : ℕ} (a : Fin k → ℕ) (j : Fin k) :
    (∑ i : Fin k, Finsupp.single i (a i)) j = a j := by
  have h := sum_single_perm_apply (1 : Equiv.Perm (Fin k)) a j
  exact h

private lemma coeff_alternant_self {k : ℕ} {a : Fin k → ℕ} (ha : StrictAnti a) :
    MvPolynomial.coeff (∑ i : Fin k, Finsupp.single i (a i)) (alternant k a) = 1 := by
  rw [coeff_alternant_of_strictAnti ha]
  have hex : ∃ σ : Equiv.Perm (Fin k),
      ∀ j, (∑ i : Fin k, Finsupp.single i (a i)) j = a (σ.symm j) := by
    refine ⟨1, fun j => sum_single_id_apply a j⟩
  rw [dif_pos hex]
  have h1 : Classical.choose hex = 1 := by
    let σ₀ : Equiv.Perm (Fin k) := Classical.choose hex
    change σ₀ = 1
    ext i
    have hs := Classical.choose_spec hex i
    rw [sum_single_id_apply] at hs
    have hi : σ₀.symm i = i := (ha.injective hs).symm
    have hi' := congr_arg σ₀ hi
    simp only [Equiv.apply_symm_apply] at hi'
    exact congr_arg Fin.val hi'.symm
  rw [h1]
  simp

private lemma coeff_alternant_eq_zero_of_strictAnti_ne {k : ℕ} {a b : Fin k → ℕ}
    (ha : StrictAnti a) (hb : StrictAnti b) (hne : a ≠ b) :
    MvPolynomial.coeff (∑ i : Fin k, Finsupp.single i (b i)) (alternant k a) = 0 := by
  rw [coeff_alternant_of_strictAnti ha]
  rw [dif_neg]
  rintro ⟨σ, hσ⟩
  apply hne
  have hσ_eq : σ = 1 := by
    have hbij : ∀ j, b j = a (σ.symm j) := fun j => by rw [← sum_single_id_apply b j, hσ]
    have hmono : StrictMono σ.symm := by
      intro x y hxy
      have hby : b y < b x := hb hxy
      rw [hbij x, hbij y] at hby
      exact ha.lt_iff_gt.mp hby
    have hsymm_eq : σ.symm = 1 := by
      ext i
      have hfin : ∀ m : Fin k, m ≤ σ.symm m := hmono.id_le
      have hsum : ∑ m : Fin k, m.1 = ∑ m : Fin k, (σ.symm m).1 :=
        (Fintype.sum_equiv σ.symm _ _ (fun _ => rfl)).symm
      have hle : ∀ m ∈ Finset.univ, m.1 ≤ (σ.symm m).1 := fun m _ => hfin m
      exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum i (Finset.mem_univ i)).symm
    ext i
    have h1 := congr_arg (fun f : Equiv.Perm (Fin k) => f i) hsymm_eq
    have h2 := congr_arg σ h1
    simp only [Equiv.apply_symm_apply, Equiv.Perm.coe_one, id_eq] at h2
    exact congr_arg Fin.val h2.symm
  ext j
  have := hσ j
  rw [sum_single_id_apply b j, hσ_eq] at this
  exact this.symm

private lemma strictAnti_add_rho {k : ℕ} {lam : Fin k → ℕ}
    (hlam : ∀ i j : Fin k, i ≤ j → lam j ≤ lam i) :
    StrictAnti (fun i => lam i + rho k i) := by
  intro i j hij
  have h1 : lam j ≤ lam i := hlam i j (le_of_lt hij)
  have h2 : rho k j < rho k i := by
    simp only [rho]
    have hi := i.2; have hj := j.2; have hlt : i.1 < j.1 := hij
    omega
  change lam j + rho k j < lam i + rho k i
  omega

private lemma vander_ne_zero (k : ℕ) : vander k ≠ 0 := by
  intro h
  have hs : StrictAnti (rho k) := by
    intro i j hij
    simp only [rho]
    have hi := i.2; have hj := j.2; have hlt : i.1 < j.1 := hij
    omega
  have hc := coeff_alternant_self hs
  rw [show alternant k (rho k) = vander k from rfl, h, MvPolynomial.coeff_zero] at hc
  exact zero_ne_one hc

private lemma strictAnti_ge_rho {k : ℕ} {a : Fin k → ℕ} (ha : StrictAnti a) (i : Fin k) :
    rho k i ≤ a i := by
  simp only [rho]
  have hind : ∀ t : ℕ, (ht : t < k) → t ≤ a ⟨k - 1 - t, by omega⟩ := by
    intro t
    induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ t ih =>
        intro ht
        have hlt : (⟨k - 1 - (t + 1), by omega⟩ : Fin k) < ⟨k - 1 - t, by omega⟩ := by
          simp [Fin.lt_def]
          omega
        have hstep := ha hlt
        have hprev := ih (by omega)
        omega
  have := hind (k - 1 - i.1) (by omega)
  convert this using 2
  ext
  simp
  omega

private lemma coeff_rename_perm {k : ℕ} (σ : Equiv.Perm (Fin k))
    (p : MvPolynomial (Fin k) ℚ) (d : Fin k →₀ ℕ) :
    MvPolynomial.coeff d (MvPolynomial.rename σ p) =
      MvPolynomial.coeff (d.equivMapDomain σ.symm) p := by
  have hd : d = Finsupp.mapDomain σ (d.equivMapDomain σ.symm) := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply]
  conv_lhs => rw [hd]
  exact MvPolynomial.coeff_rename_mapDomain σ σ.injective p (d.equivMapDomain σ.symm)

private lemma coeff_eq_zero_of_skew_not_injective {k : ℕ} {q : MvPolynomial (Fin k) ℚ}
    (hq : ∀ σ : Equiv.Perm (Fin k), MvPolynomial.rename σ q = (Equiv.Perm.sign σ : ℚ) • q)
    {d : Fin k →₀ ℕ} (hni : ¬ Function.Injective d) :
    MvPolynomial.coeff d q = 0 := by
  unfold Function.Injective at hni
  push Not at hni
  rcases hni with ⟨i, j, hij, hne⟩
  let σ : Equiv.Perm (Fin k) := Equiv.swap i j
  have h1 := congr_arg (MvPolynomial.coeff d) (hq σ)
  rw [coeff_rename_perm, MvPolynomial.coeff_smul, smul_eq_mul] at h1
  have hsign : (Equiv.Perm.sign σ : ℚ) = -1 := by
    simp [σ, Equiv.Perm.sign_swap hne]
  have hd_eq : d.equivMapDomain σ.symm = d := by
    ext x
    rw [Finsupp.equivMapDomain_apply]
    simp only [σ, Equiv.symm_swap]
    by_cases hxi : x = i
    · subst hxi; simp [hij]
    · by_cases hxj : x = j
      · subst hxj; simp [hij]
      · simp [Equiv.swap_apply_of_ne_of_ne hxi hxj]
  rw [hd_eq, hsign, neg_one_mul] at h1
  linarith

private lemma skew_eq_sum_alternant {k : ℕ} {q : MvPolynomial (Fin k) ℚ}
    (hq : ∀ σ : Equiv.Perm (Fin k), MvPolynomial.rename σ q = (Equiv.Perm.sign σ : ℚ) • q) :
    ∃ (S : Finset (Fin k → ℕ)),
      (∀ lam ∈ S, ∀ i j : Fin k, i ≤ j → lam j ≤ lam i) ∧
      q = ∑ lam ∈ S,
        MvPolynomial.coeff (∑ i : Fin k, Finsupp.single i (lam i + rho k i)) q •
          alternant k (fun i => lam i + rho k i) := by
  classical
  let toPart : (Fin k →₀ ℕ) → (Fin k → ℕ) := fun d i =>
    d (Tuple.sort d (Fin.rev i)) - rho k i
  let S : Finset (Fin k → ℕ) :=
    (q.support.image toPart).filter (fun lam => ∀ i j : Fin k, i ≤ j → lam j ≤ lam i)
  refine ⟨S, fun lam hlam => (Finset.mem_filter.mp hlam).2, ?_⟩
  ext d
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_smul, smul_eq_mul]
  by_cases hinj : Function.Injective d
  · let σ : Equiv.Perm (Fin k) := (Tuple.sort d).trans Fin.revPerm |>.symm
    have hsort : Antitone (fun i => d (Tuple.sort d (Fin.rev i))) := by
      intro i j hij
      exact Tuple.monotone_sort d (Fin.rev_le_rev.mpr hij)
    have hstrict : StrictAnti (fun i => d (Tuple.sort d (Fin.rev i))) :=
      hsort.strictAnti_of_injective (hinj.comp ((Tuple.sort d).injective.comp Fin.rev_injective))
    let a : Fin k → ℕ := fun i => d (Tuple.sort d (Fin.rev i))
    let lam₀ : Fin k → ℕ := fun i => a i - rho k i
    have hlam₀_add : ∀ i, lam₀ i + rho k i = a i := fun i =>
      Nat.sub_add_cancel (strictAnti_ge_rho hstrict i)
    have hlam₀_anti : ∀ i j : Fin k, i ≤ j → lam₀ j ≤ lam₀ i := by
      intro i j hij
      by_cases heq : i = j
      · subst heq; exact le_rfl
      · have hlt : i < j := lt_of_le_of_ne hij heq
        have h1 : a j < a i := hstrict hlt
        have h2 : a j + (j.1 - i.1) ≤ a i := by
          have hind : ∀ t : ℕ, (ht : i.1 + t < k) → a ⟨i.1 + t, ht⟩ + t ≤ a i := by
            intro t
            induction t with
            | zero => intro _; simp
            | succ t ih =>
                intro ht
                have hlt' : (⟨i.1 + t, by omega⟩ : Fin k) < ⟨i.1 + (t + 1), ht⟩ := by
                  simp [Fin.lt_def]
                have hstep : a ⟨i.1 + (t + 1), ht⟩ < a ⟨i.1 + t, by omega⟩ := hstrict hlt'
                have hprev := ih (by omega)
                omega
          have := hind (j.1 - i.1) (by have := j.2; omega)
          have hfin : (⟨i.1 + (j.1 - i.1), by have := j.2; omega⟩ : Fin k) = j := by
            ext; simp; omega
          rwa [hfin] at this
        simp only [lam₀, rho]
        have hi := i.2; have hj := j.2; have hlt' : i.1 < j.1 := hlt
        omega
    let τ : Equiv.Perm (Fin k) := Fin.revPerm.trans (Tuple.sort d)
    have hd_perm : ∀ j, d j = a (τ.symm j) := by
      intro j
      simp [a, τ]
    have hcoeff_q :
        MvPolynomial.coeff d q =
          (Equiv.Perm.sign τ : ℚ) *
            MvPolynomial.coeff (∑ i : Fin k, Finsupp.single i (lam₀ i + rho k i)) q := by
      have h1 := congr_arg (MvPolynomial.coeff d) (hq τ)
      rw [coeff_rename_perm, MvPolynomial.coeff_smul, smul_eq_mul] at h1
      have hmap : d.equivMapDomain τ.symm =
          ∑ i : Fin k, Finsupp.single i (lam₀ i + rho k i) := by
        ext i
        rw [Finsupp.equivMapDomain_apply, sum_single_id_apply, hlam₀_add]
        simp [a, τ]
      rw [hmap] at h1
      have hsq : (Equiv.Perm.sign τ : ℚ) * (Equiv.Perm.sign τ : ℚ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      calc MvPolynomial.coeff d q
          = (Equiv.Perm.sign τ : ℚ) * ((Equiv.Perm.sign τ : ℚ) * MvPolynomial.coeff d q) := by
              rw [← mul_assoc, hsq, one_mul]
        _ = (Equiv.Perm.sign τ : ℚ) *
              MvPolynomial.coeff (∑ i : Fin k, Finsupp.single i (lam₀ i + rho k i)) q := by
              rw [← h1]
    have hcoeff_alt : ∀ lam ∈ S,
        MvPolynomial.coeff d (alternant k (fun i => lam i + rho k i)) =
          if lam = lam₀ then (Equiv.Perm.sign τ : ℚ) else 0 := by
      intro lam hlam
      have hanti := (Finset.mem_filter.mp hlam).2
      have hsa := strictAnti_add_rho hanti
      rw [coeff_alternant_of_strictAnti hsa]
      by_cases hll : lam = lam₀
      · subst hll
        have hex : ∃ μ : Equiv.Perm (Fin k), ∀ j, d j = lam₀ (μ.symm j) + rho k (μ.symm j) := by
          refine ⟨τ, fun j => ?_⟩
          rw [hlam₀_add, hd_perm]
        rw [dif_pos hex, if_pos rfl]
        have hμ : Classical.choose hex = τ := by
          let μ₀ : Equiv.Perm (Fin k) := Classical.choose hex
          change μ₀ = τ
          ext i
          have hs := Classical.choose_spec hex (τ i)
          rw [hd_perm, Equiv.symm_apply_apply, ← hlam₀_add] at hs
          have hs' : lam₀ i + rho k i = lam₀ (μ₀.symm (τ i)) + rho k (μ₀.symm (τ i)) := hs
          have hi : i = μ₀.symm (τ i) := hsa.injective hs'
          have hi' := congr_arg μ₀ hi
          simp only [Equiv.apply_symm_apply] at hi'
          exact congr_arg Fin.val hi'
        rw [hμ]
      · rw [dif_neg, if_neg hll]
        rintro ⟨μ, hμ⟩
        apply hll
        have hbij : ∀ i, lam (μ.symm (τ i)) + rho k (μ.symm (τ i)) = a i := by
          intro i
          rw [← hμ (τ i), hd_perm, Equiv.symm_apply_apply]
        have hperm_eq : ∀ i, μ.symm (τ i) = i := by
          let ν := τ.trans μ.symm
          have hmono : StrictMono ν := by
            intro x y hxy
            have hay : a y < a x := hstrict hxy
            rw [← hbij x, ← hbij y] at hay
            exact hsa.lt_iff_gt.mp hay
          have hν : ν = 1 := by
            ext i
            have hle : ∀ m ∈ Finset.univ, m.1 ≤ (ν m).1 := fun m _ => hmono.id_le m
            have hsum : ∑ m : Fin k, m.1 = ∑ m : Fin k, (ν m).1 :=
              (Fintype.sum_equiv ν _ _ (fun _ => rfl)).symm
            exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum i (Finset.mem_univ i)).symm
          intro i
          have := Equiv.congr_fun hν i
          simpa [ν] using this
        ext i
        have h1 := hbij i
        rw [hperm_eq i, ← hlam₀_add] at h1
        omega
    rw [Finset.sum_congr rfl fun lam hlam => by rw [hcoeff_alt lam hlam]]
    by_cases hmem : lam₀ ∈ S
    · rw [Finset.sum_eq_single lam₀]
      · simp [hcoeff_q, mul_comm]
      · intro lam _ hne; simp [hne]
      · intro h; exact absurd hmem h
    · rw [Finset.sum_eq_zero]
      · by_contra hne
        apply hmem
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_image.mpr ⟨d, MvPolynomial.mem_support_iff.mpr hne, rfl⟩, hlam₀_anti⟩
      · intro lam hlam
        rw [if_neg (fun (h : lam = lam₀) => hmem (h ▸ hlam)), mul_zero]
  · rw [coeff_eq_zero_of_skew_not_injective hq hinj]
    symm
    apply Finset.sum_eq_zero
    intro lam hlam
    have hanti := (Finset.mem_filter.mp hlam).2
    rw [coeff_alternant_of_strictAnti (strictAnti_add_rho hanti), dif_neg, mul_zero]
    rintro ⟨σ, hσ⟩
    apply hinj
    intro x y hxy
    rw [hσ x, hσ y] at hxy
    exact σ.symm.injective ((strictAnti_add_rho hanti).injective hxy)

private lemma schur_expansion {k : ℕ} (p : SymPoly k) :
    ∃ (S : Finset (Fin k → ℕ)),
      (∀ lam ∈ S, ∀ i j : Fin k, i ≤ j → lam j ≤ lam i) ∧
      p = ∑ lam ∈ S,
        MvPolynomial.coeff (∑ i : Fin k, Finsupp.single i (lam i + rho k i)) (p.1 * vander k) •
          schurPoly k lam := by
  have hskew : ∀ σ : Equiv.Perm (Fin k),
      MvPolynomial.rename σ (p.1 * vander k) = (Equiv.Perm.sign σ : ℚ) • (p.1 * vander k) := by
    intro σ
    rw [map_mul, p.2 σ, rename_vander, mul_smul_comm]
  obtain ⟨S, hS, hq⟩ := skew_eq_sum_alternant hskew
  refine ⟨S, hS, ?_⟩
  apply Subtype.ext
  apply mul_right_cancel₀ (vander_ne_zero k)
  rw [coe_sym_sum, Finset.sum_mul]
  conv_lhs => rw [hq]
  refine Finset.sum_congr rfl fun lam _ => ?_
  change _ = (MvPolynomial.coeff
      (∑ i : Fin k, Finsupp.single i (lam i + rho k i)) (p.1 * vander k) •
    (schurPoly k lam).1) * vander k
  rw [smul_mul_assoc, schurPoly_mul_vander]

private def AllLargeExps (k n : ℕ) (q : MvPolynomial (Fin k) ℚ) : Prop :=
  ∀ d ∈ q.support, ∃ j : Fin k, n ≤ d j

private lemma allLargeExps_zero (k n : ℕ) : AllLargeExps k n 0 := by
  intro d hd
  simp at hd

private lemma allLargeExps_add {k n : ℕ} {q₁ q₂ : MvPolynomial (Fin k) ℚ}
    (h₁ : AllLargeExps k n q₁) (h₂ : AllLargeExps k n q₂) :
    AllLargeExps k n (q₁ + q₂) := by
  intro d hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
  · exact h₁ d h
  · exact h₂ d h

private lemma allLargeExps_mul_left {k n : ℕ} (r : MvPolynomial (Fin k) ℚ)
    {q : MvPolynomial (Fin k) ℚ} (hq : AllLargeExps k n q) :
    AllLargeExps k n (r * q) := by
  intro d hd
  have hmem := MvPolynomial.support_mul r q hd
  rw [Finset.mem_add] at hmem
  rcases hmem with ⟨d₁, _, d₂, hd₂, rfl⟩
  obtain ⟨j, hj⟩ := hq d₂ hd₂
  refine ⟨j, ?_⟩
  simp only [Finsupp.add_apply]
  omega

private lemma schurPoly_mem_grassmannIdeal {k n : ℕ} {lam : Fin k → ℕ}
    (hk : 0 < k) (hlam : n - k < lam ⟨0, hk⟩) :
    schurPoly k lam ∈ grassmannIdeal k n := by
  unfold schurPoly
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Ideal.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine Ideal.mul_mem_left _ _ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hk⟩ : Fin k))]
  refine Ideal.mul_mem_right _ _ ?_
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  have heq : (lam ⟨0, hk⟩ : ℤ) - ((⟨0, hk⟩ : Fin k).1 : ℤ) + ((σ ⟨0, hk⟩).1 : ℤ) =
      ((lam ⟨0, hk⟩ + (σ ⟨0, hk⟩).1 : ℕ) : ℤ) := by
    simp only [Nat.cast_zero, sub_zero]
    omega
  rw [heq]
  exact Ideal.subset_span ⟨lam ⟨0, hk⟩ + (σ ⟨0, hk⟩).1, by omega, rfl⟩

private lemma mem_grassmannIdeal_iff {k n : ℕ} (hkn : k ≤ n) (p : SymPoly k) :
    p ∈ grassmannIdeal k n ↔ AllLargeExps k n (p.1 * vander k) := by
  constructor
  · intro hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨r, hr, rfl⟩
      by_cases hk : k = 0
      · subst hk
        have hzero : completeHomogVal 0 (r : ℤ) = 0 := by
          rw [completeHomogVal_ofNat, MvPolynomial.hsymm]
          apply Finset.sum_eq_zero
          intro s _
          obtain ⟨a, _⟩ :=
            Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by rw [s.2]; omega))
          exact Fin.elim0 a
        change AllLargeExps 0 n (completeHomogVal 0 (r : ℤ) * vander 0)
        rw [hzero, zero_mul]
        exact allLargeExps_zero 0 n
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
        let α : Fin k → ℕ := fun i => if i.1 = 0 then r else 0
        have hsch : completeHomog k (r : ℤ) = schurPoly k α := by
          unfold schurPoly
          rw [Matrix.det_of_isUpperTriangular]
          · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hkpos⟩ : Fin k))]
            have h0 : Matrix.of (fun i j : Fin k => completeHomog k ((α i : ℤ) - (i : ℤ) + (j : ℤ)))
                ⟨0, hkpos⟩ ⟨0, hkpos⟩ = completeHomog k (r : ℤ) := by
              simp [α]
            have hrest : ∀ i ∈ Finset.univ.erase (⟨0, hkpos⟩ : Fin k),
                Matrix.of (fun i j : Fin k => completeHomog k ((α i : ℤ) - (i : ℤ) + (j : ℤ))) i i =
                  1 := by
              intro i hi
              have hne : i.1 ≠ 0 := by
                intro h
                exact (Finset.mem_erase.mp hi).1 (Fin.ext h)
              simp only [Matrix.of_apply, α, if_neg hne, Nat.cast_zero, zero_sub, neg_add_cancel]
              apply Subtype.ext
              exact MvPolynomial.hsymm_zero (Fin k) ℚ
            rw [h0, Finset.prod_eq_one hrest, mul_one]
          · intro i j hij
            dsimp at hij
            have hne : i.1 ≠ 0 := by omega
            simp only [Matrix.of_apply, α, if_neg hne, Nat.cast_zero, zero_sub]
            apply Subtype.ext
            exact completeHomogVal_neg (by omega)
        rw [hsch, schurPoly_mul_vander, alternant_eq_sum_monomial]
        intro d hd
        have hmem := MvPolynomial.support_sum hd
        rw [Finset.mem_biUnion] at hmem
        rcases hmem with ⟨σ, _, hdσ⟩
        have hd_eq : d = ∑ i : Fin k, Finsupp.single (σ i) (α i + rho k i) := by
          have h1 := MvPolynomial.support_smul hdσ
          have h2 := MvPolynomial.support_monomial_subset h1
          exact Finset.mem_singleton.mp h2
        refine ⟨σ ⟨0, hkpos⟩, ?_⟩
        rw [hd_eq, sum_single_perm_apply, Equiv.symm_apply_apply]
        simp only [α, if_pos rfl, rho]
        omega
    · simp only [Subalgebra.coe_zero, zero_mul]
      exact allLargeExps_zero k n
    · intro x y _ _ hx hy
      rw [Subalgebra.coe_add, add_mul]
      exact allLargeExps_add hx hy
    · intro a x _ hx
      rw [smul_eq_mul, Subalgebra.coe_mul, mul_assoc]
      exact allLargeExps_mul_left a.1 hx
  · intro hlarge
    obtain ⟨S, hS, hp⟩ := schur_expansion p
    rw [hp]
    refine Ideal.sum_mem _ fun lam hlam => ?_
    by_cases hcoeff :
        MvPolynomial.coeff (∑ i : Fin k, Finsupp.single i (lam i + rho k i)) (p.1 * vander k) = 0
    · rw [hcoeff, zero_smul]
      exact Ideal.zero_mem _
    · rw [Algebra.smul_def]
      refine Ideal.mul_mem_left _ _ ?_
      have hsup : ∑ i : Fin k, Finsupp.single i (lam i + rho k i) ∈ (p.1 * vander k).support :=
        MvPolynomial.mem_support_iff.mpr hcoeff
      obtain ⟨j, hj⟩ := hlarge _ hsup
      have hkpos : 0 < k := Fin.pos j
      rw [sum_single_id_apply] at hj
      have hanti := hS lam hlam ⟨0, hkpos⟩ j (Nat.zero_le j.1)
      have hlam0 : n - k < lam ⟨0, hkpos⟩ := by
        simp only [rho] at hj
        have := j.2
        omega
      exact schurPoly_mem_grassmannIdeal hkpos hlam0

private lemma isHomogeneous_alternant (k : ℕ) (a : Fin k → ℕ) :
    (alternant k a).IsHomogeneous (∑ i : Fin k, a i) := by
  rw [alternant_eq_sum_monomial]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  refine isHomogeneous_smul _ ?_
  apply MvPolynomial.isHomogeneous_monomial
  have hdeg : ∀ s : Finset (Fin k),
      (∑ i ∈ s, Finsupp.single (σ i) (a i)).degree = ∑ i ∈ s, a i := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons x t hx ih =>
        rw [Finset.sum_cons, Finset.sum_cons, finsupp_degree_add, Finsupp.degree_single, ih]
  exact hdeg Finset.univ

private lemma isHomogeneous_vander (k : ℕ) :
    (vander k).IsHomogeneous (∑ i : Fin k, rho k i) :=
  isHomogeneous_alternant k (rho k)

private lemma isHomogeneous_schurPoly (k : ℕ) (lam : Fin k → ℕ) :
    (schurPoly k lam).1.IsHomogeneous (partSize lam) := by
  have hval : (schurPoly k lam).1 =
      Matrix.det (Matrix.of fun i j : Fin k =>
        completeHomogVal k ((lam i : ℤ) - (i : ℤ) + (j : ℤ))) := by
    unfold schurPoly
    change (MvPolynomial.symmetricSubalgebra (Fin k) ℚ).val (Matrix.det _) = _
    rw [AlgHom.map_det]
    rfl
  rw [hval, Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have hcast : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k) ℚ) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℚ) := by simp
  rw [hcast, ← smul_eq_C_mul]
  refine isHomogeneous_smul _ ?_
  simp only [Matrix.of_apply]
  by_cases hneg : ∃ i : Fin k, (lam (σ i) : ℤ) - ((σ i).1 : ℤ) + (i.1 : ℤ) < 0
  · rcases hneg with ⟨i₀, hi₀⟩
    have hzero :
        ∏ i : Fin k, completeHomogVal k ((lam (σ i) : ℤ) - ((σ i).1 : ℤ) + (i.1 : ℤ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (completeHomogVal_neg hi₀)
    rw [hzero]
    exact MvPolynomial.isHomogeneous_zero _ _ _
  · push Not at hneg
    have hdeg_sum :
        (∑ i : Fin k, ((lam (σ i) : ℤ) - ((σ i).1 : ℤ) + (i.1 : ℤ)).toNat) = partSize lam := by
      have hz : ((∑ i : Fin k, ((lam (σ i) : ℤ) - ((σ i).1 : ℤ) + (i.1 : ℤ)).toNat : ℕ) : ℤ) =
          (partSize lam : ℤ) := by
        push_cast
        have h1 : ∀ i : Fin k,
            (((lam (σ i) : ℤ) - ((σ i).1 : ℤ) + (i.1 : ℤ)).toNat : ℤ) =
              (lam (σ i) : ℤ) - ((σ i).1 : ℤ) + (i.1 : ℤ) := fun i =>
          Int.toNat_of_nonneg (hneg i)
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hs1 : ∑ i : Fin k, (lam (σ i) : ℤ) = ∑ i : Fin k, (lam i : ℤ) :=
          Fintype.sum_equiv σ _ _ fun _ => rfl
        have hs2 : ∑ i : Fin k, ((σ i).1 : ℤ) = ∑ i : Fin k, (i.1 : ℤ) :=
          Fintype.sum_equiv σ _ _ fun _ => rfl
        rw [hs1, hs2, sub_add_cancel]
        simp [partSize]
      exact Int.ofNat.inj hz
    rw [← hdeg_sum]
    have hprod : ∀ (s : Finset (Fin k)),
        (∏ i ∈ s, completeHomogVal k ((lam (σ i) : ℤ) - ((σ i).1 : ℤ) + (i.1 : ℤ))).IsHomogeneous
          (∑ i ∈ s, ((lam (σ i) : ℤ) - ((σ i).1 : ℤ) + (i.1 : ℤ)).toNat) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
          simp only [Finset.prod_empty, Finset.sum_empty]
          exact MvPolynomial.isHomogeneous_one _ _
      | cons a t ha ih =>
          rw [Finset.prod_cons, Finset.sum_cons]
          have hfa : (completeHomogVal k
              ((lam (σ a) : ℤ) - ((σ a).1 : ℤ) + (a.1 : ℤ))).IsHomogeneous
                ((lam (σ a) : ℤ) - ((σ a).1 : ℤ) + (a.1 : ℤ)).toNat := by
            have heq : (lam (σ a) : ℤ) - ((σ a).1 : ℤ) + (a.1 : ℤ) =
                (((lam (σ a) : ℤ) - ((σ a).1 : ℤ) + (a.1 : ℤ)).toNat : ℤ) :=
              (Int.toNat_of_nonneg (hneg a)).symm
            rw [heq, completeHomogVal_ofNat]
            exact hsymm_isHomogeneous k _
          exact hfa.mul ih
    exact hprod Finset.univ

/-! ### Section 4: Schubert basis of `ChowRing k n` and homogeneous decomposition -/

private abbrev BoxPart (k n : ℕ) := {lam : Fin k → ℕ // IsBoxPartition k n lam}

private instance instFiniteBoxPart (k n : ℕ) : Finite (BoxPart k n) := by
  have hinj : Function.Injective (fun x : BoxPart k n =>
      fun i : Fin k => (⟨x.1 i, Nat.lt_succ_of_le (x.2.2 i)⟩ : Fin (n - k + 1))) := by
    intro x y h
    apply Subtype.ext
    ext i
    exact congr_arg Fin.val (congr_fun h i)
  exact Finite.of_injective _ hinj

private lemma schubertClass_linearIndependent {k n : ℕ} (hkn : k ≤ n) :
    LinearIndependent ℚ (fun lam : BoxPart k n => schubertClass k n lam.1) := by
  rw [linearIndependent_iff']
  intro s g hsum lam₀ hlam₀
  let p : SymPoly k := ∑ lam ∈ s, g lam • schurPoly k lam.1
  have hp_mem : p ∈ grassmannIdeal k n := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hq : Ideal.Quotient.mk (grassmannIdeal k n) p =
        ∑ lam ∈ s, g lam • schubertClass k n lam.1 := by
      change (Ideal.Quotient.mkₐ ℚ (grassmannIdeal k n)) p = _
      simp [p, map_sum, map_smul, schubertClass]
    rw [hq, hsum]
  have hlarge : AllLargeExps k n (p.1 * vander k) := (mem_grassmannIdeal_iff hkn p).mp hp_mem
  have hpv : p.1 * vander k =
      ∑ lam ∈ s, g lam • alternant k (fun i => lam.1 i + rho k i) := by
    change (∑ lam ∈ s, g lam • schurPoly k lam.1 : SymPoly k).1 * vander k = _
    rw [coe_sym_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [SetLike.val_smul, smul_mul_assoc, schurPoly_mul_vander]
  let d₀ : Fin k →₀ ℕ := ∑ i : Fin k, Finsupp.single i (lam₀.1 i + rho k i)
  have hcoeff : MvPolynomial.coeff d₀ (p.1 * vander k) = g lam₀ := by
    rw [hpv, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single lam₀]
    · rw [MvPolynomial.coeff_smul, coeff_alternant_self (strictAnti_add_rho lam₀.2.1),
        smul_eq_mul, mul_one]
    · intro lam _ hne
      rw [MvPolynomial.coeff_smul, coeff_alternant_eq_zero_of_strictAnti_ne
        (strictAnti_add_rho lam.2.1) (strictAnti_add_rho lam₀.2.1), smul_eq_mul, mul_zero]
      intro ha
      apply hne
      apply Subtype.ext
      ext i
      have := congr_fun ha i
      omega
    · intro hnot
      exact absurd hlam₀ hnot
  by_contra hne
  have hsup : d₀ ∈ (p.1 * vander k).support := MvPolynomial.mem_support_iff.mpr (hcoeff ▸ hne)
  obtain ⟨j, hj⟩ := hlarge d₀ hsup
  have h0 : d₀ j = lam₀.1 j + rho k j := sum_single_id_apply (fun i => lam₀.1 i + rho k i) j
  rw [h0] at hj
  have hbound : lam₀.1 j ≤ n - k := lam₀.2.2 j
  have hlt : j.1 < k := j.2
  simp only [rho] at hj
  omega

private lemma schubertClass_span_eq_top {k n : ℕ} (_hkn : k ≤ n) :
    Submodule.span ℚ (Set.range fun lam : BoxPart k n => schubertClass k n lam.1) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨S, hS, hp⟩ := schur_expansion p
  rw [hp]
  have hmk : Ideal.Quotient.mk (grassmannIdeal k n)
      (∑ lam ∈ S,
        MvPolynomial.coeff (∑ i : Fin k, Finsupp.single i (lam i + rho k i)) (p.1 * vander k) •
          schurPoly k lam) =
      ∑ lam ∈ S,
        MvPolynomial.coeff (∑ i : Fin k, Finsupp.single i (lam i + rho k i)) (p.1 * vander k) •
          schubertClass k n lam := by
    change (Ideal.Quotient.mkₐ ℚ (grassmannIdeal k n)) _ = _
    simp [map_sum, map_smul, schubertClass]
  rw [hmk]
  refine Submodule.sum_mem _ fun lam hlam => Submodule.smul_mem _ _ ?_
  by_cases hbox : IsBoxPartition k n lam
  · exact Submodule.subset_span ⟨⟨lam, hbox⟩, rfl⟩
  · have hmem : schurPoly k lam ∈ grassmannIdeal k n := by
      have hanti := hS lam hlam
      have hnot : ¬ ∀ i, lam i ≤ n - k := fun h => hbox ⟨hanti, h⟩
      push Not at hnot
      rcases hnot with ⟨i, hi⟩
      have hkpos : 0 < k := Fin.pos i
      have h0 : lam i ≤ lam ⟨0, hkpos⟩ := hanti ⟨0, hkpos⟩ i (Nat.zero_le i.1)
      exact schurPoly_mem_grassmannIdeal hkpos (lt_of_lt_of_le hi h0)
    have hz : schubertClass k n lam = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    rw [hz]
    exact Submodule.zero_mem _

private lemma homogeneousComponent_isSymmetric {k : ℕ} {p : MvPolynomial (Fin k) ℚ}
    (hp : p.IsSymmetric) (c : ℕ) : (MvPolynomial.homogeneousComponent c p).IsSymmetric := by
  intro σ
  ext d
  rw [coeff_rename_perm, MvPolynomial.coeff_homogeneousComponent,
    MvPolynomial.coeff_homogeneousComponent]
  have hdeg : (d.equivMapDomain σ.symm).degree = d.degree := by
    have h1 : ∀ u : Fin k →₀ ℕ, u.degree = ∑ i : Fin k, u i := fun u =>
      Finsupp.sum_fintype u (fun _ x => x) (fun _ => rfl)
    rw [h1, h1]
    simp only [Finsupp.equivMapDomain_apply]
    exact Fintype.sum_equiv σ _ _ fun _ => rfl
  rw [hdeg]
  split_ifs
  · have := congr_arg (MvPolynomial.coeff d) (hp σ)
    rw [coeff_rename_perm] at this
    exact this
  · rfl

private lemma isHomogeneous_mem_grassmannIdeal_of_gt {k n c : ℕ} (hkn : k ≤ n)
    (hc : k * (n - k) < c)
    {p : SymPoly k} (hp : p.1.IsHomogeneous c) :
    p ∈ grassmannIdeal k n := by
  rw [mem_grassmannIdeal_iff hkn]
  intro d hd
  have hhom : (p.1 * vander k).IsHomogeneous (c + ∑ i : Fin k, rho k i) :=
    hp.mul (isHomogeneous_vander k)
  have hdeg : d.degree = c + ∑ i : Fin k, rho k i := isHomogeneous_degree hhom hd
  have hskew : ∀ σ : Equiv.Perm (Fin k),
      MvPolynomial.rename σ (p.1 * vander k) = (Equiv.Perm.sign σ : ℚ) • (p.1 * vander k) := by
    intro σ
    rw [map_mul, p.2 σ, rename_vander, mul_smul_comm]
  have hinj : Function.Injective d := by
    by_contra hni
    exact (MvPolynomial.mem_support_iff.mp hd) (coeff_eq_zero_of_skew_not_injective hskew hni)
  by_contra hsmall
  push Not at hsmall
  have hsort_anti : Antitone (fun i => d (Tuple.sort d (Fin.rev i))) :=
    fun i j hij => Tuple.monotone_sort d (Fin.rev_le_rev.mpr hij)
  have hsort : StrictAnti (fun i => d (Tuple.sort d (Fin.rev i))) :=
    hsort_anti.strictAnti_of_injective (hinj.comp ((Tuple.sort d).injective.comp Fin.rev_injective))
  have hle_sum : d.degree ≤ k * (n - k) + ∑ i : Fin k, rho k i := by
    have hsum_eq : d.degree = ∑ i : Fin k, d (Tuple.sort d (Fin.rev i)) := by
      have h1 : d.degree = ∑ i : Fin k, d i :=
        Finsupp.sum_fintype d (fun _ x => x) (fun _ => rfl)
      rw [h1]
      exact (Fintype.sum_equiv (Fin.revPerm.trans (Tuple.sort d)) _ _ fun _ => rfl).symm
    rw [hsum_eq]
    have hbound_i : ∀ i : Fin k, d (Tuple.sort d (Fin.rev i)) ≤ (n - k) + rho k i := by
      intro i
      have htop : d (Tuple.sort d (Fin.rev ⟨0, Fin.pos i⟩)) < n := hsmall _
      have hind : ∀ t : ℕ, (ht : t < k) →
          d (Tuple.sort d (Fin.rev ⟨t, ht⟩)) + t ≤
            d (Tuple.sort d (Fin.rev ⟨0, by omega⟩)) := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
            intro ht
            have hlt : (⟨t, by omega⟩ : Fin k) < ⟨t + 1, ht⟩ := by simp [Fin.lt_def]
            have hstep : d (Tuple.sort d (Fin.rev ⟨t + 1, ht⟩)) <
                d (Tuple.sort d (Fin.rev ⟨t, by omega⟩)) := hsort hlt
            have hprev := ih (by omega)
            omega
      have hbi := hind i.1 i.2
      have hlt_i : i.1 < k := i.2
      rw [Fin.eta] at hbi
      simp only [rho]
      omega
    calc ∑ i : Fin k, d (Tuple.sort d (Fin.rev i))
        ≤ ∑ i : Fin k, ((n - k) + rho k i) := Finset.sum_le_sum fun i _ => hbound_i i
      _ = k * (n - k) + ∑ i : Fin k, rho k i := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  omega

private lemma support_gt_mem_grassmannIdeal {k n : ℕ} (hkn : k ≤ n) {p : SymPoly k}
    (hp : ∀ d ∈ p.1.support, k * (n - k) < d.degree) :
    p ∈ grassmannIdeal k n := by
  have hsum : p = ∑ c ∈ Finset.range (p.1.totalDegree + 1),
      (⟨MvPolynomial.homogeneousComponent c p.1,
        homogeneousComponent_isSymmetric p.2 c⟩ : SymPoly k) := by
    apply Subtype.ext
    rw [coe_sym_sum]
    exact (MvPolynomial.sum_homogeneousComponent p.1).symm
  rw [hsum]
  refine Ideal.sum_mem _ fun c _ => ?_
  by_cases hgt : k * (n - k) < c
  · exact isHomogeneous_mem_grassmannIdeal_of_gt hkn hgt
      (MvPolynomial.homogeneousComponent_isHomogeneous c p.1)
  · have hzero' : (⟨MvPolynomial.homogeneousComponent c p.1,
        homogeneousComponent_isSymmetric p.2 c⟩ : SymPoly k) = 0 := by
      apply Subtype.ext
      ext d
      rw [MvPolynomial.coeff_homogeneousComponent, Subalgebra.coe_zero, MvPolynomial.coeff_zero]
      split_ifs with hd
      · by_contra hne
        have := hp d (MvPolynomial.mem_support_iff.mpr hne)
        omega
      · rfl
    rw [hzero']
    exact Ideal.zero_mem _

private lemma partSize_le_of_isBoxPartition {k n : ℕ} {lam : Fin k → ℕ}
    (hlam : IsBoxPartition k n lam) : partSize lam ≤ k * (n - k) := by
  calc partSize lam = ∑ i : Fin k, lam i := rfl
    _ ≤ ∑ _i : Fin k, (n - k) := Finset.sum_le_sum fun i _ => hlam.2 i
    _ = k * (n - k) := by simp [Finset.sum_const, smul_eq_mul]

private lemma schubertClass_mem_chowDegree {k n : ℕ} (lam : Fin k → ℕ) :
    schubertClass k n lam ∈ chowDegree k n (partSize lam) :=
  ⟨schurPoly k lam, isHomogeneous_schurPoly k lam, rfl⟩

private lemma chowDegree_subset_span {k n c : ℕ} (_hkn : k ≤ n) :
    chowDegree k n c ≤
      Submodule.span ℚ (Set.range fun lam : {lam : BoxPart k n // partSize lam.1 = c} =>
        schubertClass k n lam.1.1) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨S, hS, hp_eq⟩ := schur_expansion p
  have hhom : (p.1 * vander k).IsHomogeneous (c + ∑ i : Fin k, rho k i) :=
    hp.mul (isHomogeneous_vander k)
  change Ideal.Quotient.mk (grassmannIdeal k n) p ∈ _
  rw [hp_eq]
  have hmk : Ideal.Quotient.mk (grassmannIdeal k n)
      (∑ lam ∈ S,
        MvPolynomial.coeff (∑ i : Fin k, Finsupp.single i (lam i + rho k i)) (p.1 * vander k) •
          schurPoly k lam) =
      ∑ lam ∈ S,
        MvPolynomial.coeff (∑ i : Fin k, Finsupp.single i (lam i + rho k i)) (p.1 * vander k) •
          schubertClass k n lam := by
    change (Ideal.Quotient.mkₐ ℚ (grassmannIdeal k n)) _ = _
    simp [map_sum, map_smul, schubertClass]
  rw [hmk]
  refine Submodule.sum_mem _ fun lam hlam => ?_
  by_cases hcoeff :
      MvPolynomial.coeff (∑ i : Fin k, Finsupp.single i (lam i + rho k i)) (p.1 * vander k) = 0
  · rw [hcoeff, zero_smul]
    exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    have hsup : ∑ i : Fin k, Finsupp.single i (lam i + rho k i) ∈ (p.1 * vander k).support :=
      MvPolynomial.mem_support_iff.mpr hcoeff
    have hdeg := isHomogeneous_degree hhom hsup
    have hdeg_lhs : (∑ i : Fin k, Finsupp.single i (lam i + rho k i)).degree =
        partSize lam + ∑ i : Fin k, rho k i := by
      have h : ∀ s : Finset (Fin k),
          (∑ i ∈ s, Finsupp.single i (lam i + rho k i)).degree =
            ∑ i ∈ s, (lam i + rho k i) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a t ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons, finsupp_degree_add, Finsupp.degree_single, ih]
      rw [h Finset.univ, Finset.sum_add_distrib]
      rfl
    have hps : partSize lam = c := by omega
    by_cases hbox : IsBoxPartition k n lam
    · exact Submodule.subset_span ⟨⟨⟨lam, hbox⟩, hps⟩, rfl⟩
    · have hmem : schurPoly k lam ∈ grassmannIdeal k n := by
        have hanti := hS lam hlam
        have hnot : ¬ ∀ i, lam i ≤ n - k := fun h => hbox ⟨hanti, h⟩
        push Not at hnot
        rcases hnot with ⟨i, hi⟩
        have hkpos : 0 < k := Fin.pos i
        exact schurPoly_mem_grassmannIdeal hkpos
          (lt_of_lt_of_le hi (hanti ⟨0, hkpos⟩ i (Nat.zero_le i.1)))
      have hz : schubertClass k n lam = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
      rw [hz]
      exact Submodule.zero_mem _

private lemma chowDegree_decomp_unique {k n : ℕ} (hkn : k ≤ n)
    {α β : ℕ → ChowRing k n}
    (hα_mem : ∀ c, α c ∈ chowDegree k n c)
    (hα_zero : ∀ c, k * (n - k) < c → α c = 0)
    (hβ_mem : ∀ c, β c ∈ chowDegree k n c)
    (hβ_zero : ∀ c, k * (n - k) < c → β c = 0)
    (hsum : ∑ c ∈ Finset.range (k * (n - k) + 1), β c =
            ∑ c ∈ Finset.range (k * (n - k) + 1), α c) :
    β = α := by
  classical
  let _instFinBox : Fintype (BoxPart k n) := Fintype.ofFinite _
  let δ : ℕ → ChowRing k n := fun c => β c - α c
  have hδ_mem : ∀ c, δ c ∈ chowDegree k n c := fun c => Submodule.sub_mem _ (hβ_mem c) (hα_mem c)
  have hδ_sum : ∑ c ∈ Finset.range (k * (n - k) + 1), δ c = 0 := by
    simp [δ, Finset.sum_sub_distrib, hsum]
  have hδ_coeff : ∀ c, ∃ f : BoxPart k n → ℚ,
      (∀ lam, partSize lam.1 ≠ c → f lam = 0) ∧
      δ c = ∑ lam : BoxPart k n, f lam • schubertClass k n lam.1 := by
    intro c
    have hsp := chowDegree_subset_span hkn (hδ_mem c)
    rw [Submodule.mem_span_range_iff_exists_fun] at hsp
    rcases hsp with ⟨g, hg⟩
    let f : BoxPart k n → ℚ := fun lam => if h : partSize lam.1 = c then g ⟨lam, h⟩ else 0
    refine ⟨f, fun lam hne => dif_neg hne, ?_⟩
    rw [← hg]
    symm
    have hsub_sum :
        ∑ lam : BoxPart k n, f lam • schubertClass k n lam.1 =
          ∑ lam ∈ Finset.univ.filter (fun lam : BoxPart k n => partSize lam.1 = c),
            f lam • schubertClass k n lam.1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun lam _ => ?_
      by_cases h : partSize lam.1 = c <;> simp [f, h]
    rw [hsub_sum]
    refine Finset.sum_bij
      (fun (x : BoxPart k n)
          (hx : x ∈ Finset.univ.filter fun lam : BoxPart k n => partSize lam.1 = c) =>
        (⟨x, (Finset.mem_filter.mp hx).2⟩ : {lam : BoxPart k n // partSize lam.1 = c}))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congr_arg Subtype.val h)
      (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
      (fun x hx => by simp [f, (Finset.mem_filter.mp hx).2])
  choose F hF_zero hF_eq using hδ_coeff
  have htot : ∑ lam : BoxPart k n,
      (∑ c ∈ Finset.range (k * (n - k) + 1), F c lam) • schubertClass k n lam.1 = 0 := by
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    have hrew : ∀ c ∈ Finset.range (k * (n - k) + 1),
        ∑ lam : BoxPart k n, F c lam • schubertClass k n lam.1 = δ c := fun c _ => (hF_eq c).symm
    rw [Finset.sum_congr rfl hrew]
    exact hδ_sum
  have hlin := (linearIndependent_iff'.mp (schubertClass_linearIndependent hkn)) Finset.univ
    (fun lam => ∑ c ∈ Finset.range (k * (n - k) + 1), F c lam) htot
  have hF_all : ∀ c ≤ k * (n - k), ∀ lam : BoxPart k n, F c lam = 0 := by
    intro c hc lam
    by_cases hps : partSize lam.1 = c
    · have h0 := hlin lam (Finset.mem_univ lam)
      rw [Finset.sum_eq_single c] at h0
      · exact h0
      · intro c' _ hc'
        exact hF_zero c' lam (by omega)
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · exact hF_zero c lam hps
  funext c
  by_cases hgt : k * (n - k) < c
  · rw [hβ_zero c hgt, hα_zero c hgt]
  · have hδ0 : δ c = 0 := by
      rw [hF_eq c]
      apply Finset.sum_eq_zero
      intro lam _
      rw [hF_all c (by omega) lam, zero_smul]
    exact sub_eq_zero.mp hδ0

/-! ### Section 5: Chern character homomorphism and bijectivity -/

private noncomputable def fPoly (k d : ℕ) (j : Fin k) : MvPolynomial (Fin k) ℚ :=
  ∑ m ∈ Finset.Icc 1 d,
    ((-1 : ℚ) ^ (m - 1) / (Nat.factorial m : ℚ)) • (MvPolynomial.X j) ^ m

private lemma chernCharPoly_eq_aeval (k d : ℕ) :
    chernCharPoly k d = MvPolynomial.aeval (fPoly k d) := rfl

private lemma rename_fPoly (k d : ℕ) (σ : Equiv.Perm (Fin k)) (j : Fin k) :
    MvPolynomial.rename σ (fPoly k d j) = fPoly k d (σ j) := by
  simp [fPoly, map_sum, map_smul, map_pow]

private lemma chernCharPoly_isSymmetric (k d : ℕ) {p : MvPolynomial (Fin k) ℚ}
    (hp : p.IsSymmetric) : (chernCharPoly k d p).IsSymmetric := by
  intro σ
  rw [chernCharPoly_eq_aeval]
  have hcomp : ((MvPolynomial.rename σ).comp (MvPolynomial.aeval (fPoly k d))) p =
      MvPolynomial.aeval (fun j => MvPolynomial.rename σ (fPoly k d j)) p := by
    rw [MvPolynomial.comp_aeval]
  change ((MvPolynomial.rename σ).comp (MvPolynomial.aeval (fPoly k d))) p = _
  rw [hcomp]
  simp_rw [rename_fPoly]
  have hren : MvPolynomial.aeval (fun j => fPoly k d (σ j)) p =
      MvPolynomial.aeval (fPoly k d) (MvPolynomial.rename σ p) := by
    rw [MvPolynomial.aeval_rename]
    rfl
  rw [hren, hp σ]

private noncomputable def chernCharSym (k d : ℕ) : SymPoly k →ₐ[ℚ] SymPoly k :=
  ((chernCharPoly k d).comp (MvPolynomial.symmetricSubalgebra (Fin k) ℚ).val).codRestrict
    (MvPolynomial.symmetricSubalgebra (Fin k) ℚ) fun p => chernCharPoly_isSymmetric k d p.2

private noncomputable def uFactor (k d : ℕ) (p q : Fin k) : MvPolynomial (Fin k) ℚ :=
  ∑ m ∈ Finset.Icc 1 d,
    ((-1 : ℚ) ^ (m - 1) / (Nat.factorial m : ℚ)) •
      ∑ t ∈ Finset.range m,
        (MvPolynomial.X p : MvPolynomial (Fin k) ℚ) ^ t * (MvPolynomial.X q) ^ (m - 1 - t)

private lemma fPoly_sub_eq_mul_uFactor (k d : ℕ) (p q : Fin k) :
    fPoly k d p - fPoly k d q =
      ((MvPolynomial.X p : MvPolynomial (Fin k) ℚ) - MvPolynomial.X q) * uFactor k d p q := by
  unfold fPoly uFactor
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  rw [← smul_sub, mul_smul_comm]
  congr 1
  have hgeom :
      ((MvPolynomial.X p : MvPolynomial (Fin k) ℚ) - MvPolynomial.X q) *
        ∑ t ∈ Finset.range m, (MvPolynomial.X p) ^ t * (MvPolynomial.X q) ^ (m - 1 - t) =
      (MvPolynomial.X p) ^ m - (MvPolynomial.X q) ^ m := by
    have := geom_sum₂_mul (MvPolynomial.X p : MvPolynomial (Fin k) ℚ) (MvPolynomial.X q) m
    rw [mul_comm] at this
    exact this
  exact hgeom.symm

private lemma uFactor_symm (k d : ℕ) (p q : Fin k) :
    uFactor k d p q = uFactor k d q p := by
  unfold uFactor
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hlt : t < m := Finset.mem_range.mp ht
  rw [mul_comm]
  have heq : m - 1 - (m - 1 - t) = t := by omega
  rw [heq]

private lemma rename_uFactor (k d : ℕ) (σ : Equiv.Perm (Fin k)) (p q : Fin k) :
    MvPolynomial.rename σ (uFactor k d p q) = uFactor k d (σ p) (σ q) := by
  simp [uFactor, map_sum, map_smul, map_mul, map_pow]

private noncomputable def uProd (k d : ℕ) : MvPolynomial (Fin k) ℚ :=
  ∏ p : Fin k, ∏ q ∈ Finset.Ioi p, uFactor k d p q

private lemma uProd_isSymmetric (k d : ℕ) : (uProd k d).IsSymmetric := by
  intro σ
  unfold uProd
  simp only [map_prod, rename_uFactor]
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun x => x.1 < x.2
  have hflat : ∀ (g : Fin k → Fin k → MvPolynomial (Fin k) ℚ),
      ∏ p : Fin k, ∏ q ∈ Finset.Ioi p, g p q = ∏ x ∈ pairs, g x.1 x.2 := by
    intro g
    rw [Finset.prod_filter]
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Finset.prod_filter]
    congr 1
    ext q
    simp [Finset.mem_Ioi]
  rw [hflat, hflat]
  refine Finset.prod_bij (fun x _ => (min (σ x.1) (σ x.2), max (σ x.1) (σ x.2))) ?_ ?_ ?_ ?_
  · intro x hx
    have hlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2
    have hne : σ x.1 ≠ σ x.2 := fun h => ne_of_lt hlt (σ.injective h)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · simp [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h), h]
    · simp [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), h]
  · intro x hx y hy heq
    have hxlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2
    have hylt : y.1 < y.2 := (Finset.mem_filter.mp hy).2
    have h1 := congr_arg Prod.fst heq
    have h2 := congr_arg Prod.snd heq
    dsimp only at h1 h2
    have hset : ({σ x.1, σ x.2} : Finset (Fin k)) = {σ y.1, σ y.2} := by
      have hm : ∀ a b : Fin k, ({a, b} : Finset (Fin k)) = {min a b, max a b} := by
        intro a b
        rcases le_total a b with hab | hba
        · simp [min_eq_left hab, max_eq_right hab]
        · rw [min_eq_right hba, max_eq_left hba]; ext z; simp [or_comm]
      rw [hm (σ x.1) (σ x.2), hm (σ y.1) (σ y.2), h1, h2]
    have hset' : ({x.1, x.2} : Finset (Fin k)) = {y.1, y.2} := by
      ext z
      have := Finset.ext_iff.mp hset (σ z)
      simpa [σ.injective.eq_iff] using this
    have hx1 : x.1 ∈ ({y.1, y.2} : Finset (Fin k)) := hset' ▸ Finset.mem_insert_self x.1 {x.2}
    have hx2 : x.2 ∈ ({y.1, y.2} : Finset (Fin k)) :=
      hset' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x.2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with h | h <;> rcases hx2 with h' | h'
    · exfalso; exact ne_of_lt hxlt (h.trans h'.symm)
    · exact Prod.ext h h'
    · exfalso; rw [h, h'] at hxlt; exact not_lt_of_gt hylt hxlt
    · exfalso; exact ne_of_lt hxlt (h.trans h'.symm)
  · intro y hy
    have hylt : y.1 < y.2 := (Finset.mem_filter.mp hy).2
    have hne : σ.symm y.1 ≠ σ.symm y.2 := fun h => ne_of_lt hylt (σ.symm.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨(σ.symm y.1, σ.symm y.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
      simp [min_eq_left (le_of_lt hylt), max_eq_right (le_of_lt hylt)]
    · refine ⟨(σ.symm y.2, σ.symm y.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
      simp [min_eq_right (le_of_lt hylt), max_eq_left (le_of_lt hylt)]
  · intro x _
    rcases le_total (σ x.1) (σ x.2) with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, uFactor_symm]

private lemma chernCharPoly_vander (k d : ℕ) :
    chernCharPoly k d (vander k) = vander k * uProd k d := by
  rw [vander_eq_prod, map_prod]
  simp only [map_prod, map_sub, chernCharPoly_eq_aeval, MvPolynomial.aeval_X,
    fPoly_sub_eq_mul_uFactor, Finset.prod_mul_distrib]
  rfl

private lemma constantCoeff_uFactor {k d : ℕ} (hd : 1 ≤ d) (p q : Fin k) :
    MvPolynomial.constantCoeff (uFactor k d p q) = 1 := by
  unfold uFactor
  rw [map_sum, Finset.sum_eq_single 1]
  · simp
  · intro m hm hm1
    have hge2 : 2 ≤ m := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    rw [Algebra.smul_def, map_mul, map_sum, Finset.sum_eq_zero, mul_zero]
    intro t ht
    have hlt : t < m := Finset.mem_range.mp ht
    rw [map_mul, map_pow, map_pow, MvPolynomial.constantCoeff_X, MvPolynomial.constantCoeff_X]
    by_cases ht0 : t = 0
    · subst ht0
      rw [zero_pow (by omega : m - 1 - 0 ≠ 0), mul_zero]
    · rw [zero_pow ht0, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩) hnot

private lemma constantCoeff_uProd {k d : ℕ} (hd : 1 ≤ d) :
    MvPolynomial.constantCoeff (uProd k d) = 1 := by
  unfold uProd
  simp [map_prod, constantCoeff_uFactor hd]

private lemma degree_ge_of_pow_constantCoeff_zero {k : ℕ} {q : MvPolynomial (Fin k) ℚ}
    (hq : MvPolynomial.constantCoeff q = 0) :
    ∀ (t : ℕ) (e : Fin k →₀ ℕ), e ∈ (q ^ t).support → t ≤ e.degree := by
  intro t
  induction t with
  | zero => intro e _; exact Nat.zero_le _
  | succ t ih =>
      intro e he
      rw [pow_succ] at he
      have hmem := MvPolynomial.support_mul (q ^ t) q he
      rw [Finset.mem_add] at hmem
      rcases hmem with ⟨e₁, he₁, e₂, he₂, rfl⟩
      have h1 := ih e₁ he₁
      have h2 : 1 ≤ e₂.degree := by
        by_contra hlt
        have h0 : e₂.degree = 0 := by omega
        have he20 : e₂ = 0 := by
          ext i
          by_cases hi : e₂ i = 0
          · simp [hi]
          · have hle : e₂ i ≤ e₂.degree :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
            omega
        subst he20
        exact (MvPolynomial.mem_support_iff.mp he₂)
          (by simpa [MvPolynomial.constantCoeff_eq] using hq)
      rw [finsupp_degree_add]
      omega

private lemma mk_uProd_isUnit {k n d : ℕ} (hkn : k ≤ n) (hd : 1 ≤ d) :
    IsUnit (Ideal.Quotient.mk (grassmannIdeal k n) ⟨uProd k d, uProd_isSymmetric k d⟩) := by
  let uSym : SymPoly k := ⟨uProd k d, uProd_isSymmetric k d⟩
  let uPlus : SymPoly k := uSym - 1
  have hcc : MvPolynomial.constantCoeff uPlus.1 = 0 := by
    change MvPolynomial.constantCoeff (uProd k d - 1) = 0
    rw [map_sub, constantCoeff_uProd hd, map_one, sub_self]
  let N : ℕ := k * (n - k) + 1
  have hnil_mem : uPlus ^ N ∈ grassmannIdeal k n := by
    apply support_gt_mem_grassmannIdeal hkn
    intro e he
    have := degree_ge_of_pow_constantCoeff_zero hcc N e he
    omega
  have hnil : (Ideal.Quotient.mk (grassmannIdeal k n) uPlus) ^ N = 0 := by
    rw [← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hnil_mem
  have hu_eq : Ideal.Quotient.mk (grassmannIdeal k n) uSym =
      1 + Ideal.Quotient.mk (grassmannIdeal k n) uPlus := by
    change _ = Ideal.Quotient.mk (grassmannIdeal k n) 1 +
      Ideal.Quotient.mk (grassmannIdeal k n) (uSym - 1)
    rw [← map_add, add_sub_cancel]
  rw [hu_eq]
  let u : ChowRing k n := Ideal.Quotient.mk (grassmannIdeal k n) uPlus
  let inv : ChowRing k n := ∑ j ∈ Finset.range N, (-u) ^ j
  have hpow : (-u) ^ N = 0 := by
    have hneg : ∀ m : ℕ, (-u) ^ m = (-1 : ChowRing k n) ^ m * u ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_succ, pow_succ, ih]; ring
    rw [hneg, hnil, mul_zero]
  have hgeom : inv * (-u - 1) = (-u) ^ N - 1 := geom_sum_mul (-u) N
  rw [hpow, zero_sub] at hgeom
  have hmul : (1 + u) * inv = 1 := by
    calc (1 + u) * inv = -(inv * (-u - 1)) := by ring
      _ = -(-1) := by rw [hgeom]
      _ = 1 := neg_neg 1
  exact ⟨⟨1 + u, inv, hmul, by rw [mul_comm inv (1 + u)]; exact hmul⟩, rfl⟩

private lemma fPoly_dvd_X (k d : ℕ) (j : Fin k) :
    ∃ g : MvPolynomial (Fin k) ℚ, fPoly k d j = MvPolynomial.X j * g := by
  refine ⟨∑ m ∈ Finset.Icc 1 d,
    ((-1 : ℚ) ^ (m - 1) / (Nat.factorial m : ℚ)) • (MvPolynomial.X j) ^ (m - 1), ?_⟩
  unfold fPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  rw [mul_smul_comm, ← pow_succ']
  congr 2
  omega

private lemma chernCharSym_maps_grassmannIdeal {k n d : ℕ} (hkn : k ≤ n) (hd : 1 ≤ d) :
    ∀ p ∈ grassmannIdeal k n, chernCharSym k d p ∈ grassmannIdeal k n := by
  intro p hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨r, hr, rfl⟩
    by_cases hk : k = 0
    · subst hk
      have hzero : completeHomog 0 (r : ℤ) = 0 := by
        apply Subtype.ext
        change MvPolynomial.hsymm (Fin 0) ℚ r = 0
        rw [MvPolynomial.hsymm]
        apply Finset.sum_eq_zero
        intro s _
        obtain ⟨a, _⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by rw [s.2]; omega))
        exact Fin.elim0 a
      rw [hzero, map_zero]
      exact Ideal.zero_mem _
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      let α : Fin k → ℕ := fun i => if i.1 = 0 then r else 0
      have hsch : completeHomog k (r : ℤ) = schurPoly k α := by
        unfold schurPoly
        rw [Matrix.det_of_isUpperTriangular]
        · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hkpos⟩ : Fin k))]
          have h0 : Matrix.of (fun i j : Fin k => completeHomog k ((α i : ℤ) - (i : ℤ) + (j : ℤ)))
              ⟨0, hkpos⟩ ⟨0, hkpos⟩ = completeHomog k (r : ℤ) := by simp [α]
          have hrest : ∀ i ∈ Finset.univ.erase (⟨0, hkpos⟩ : Fin k),
              Matrix.of (fun i j : Fin k => completeHomog k ((α i : ℤ) - (i : ℤ) + (j : ℤ))) i i =
                1 := by
            intro i hi
            have hne : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            simp only [Matrix.of_apply, α, if_neg hne, Nat.cast_zero, zero_sub, neg_add_cancel]
            apply Subtype.ext; exact MvPolynomial.hsymm_zero (Fin k) ℚ
          rw [h0, Finset.prod_eq_one hrest, mul_one]
        · intro i j hij
          dsimp at hij
          have hne : i.1 ≠ 0 := by omega
          simp only [Matrix.of_apply, α, if_neg hne, Nat.cast_zero, zero_sub]
          apply Subtype.ext; exact completeHomogVal_neg (by omega)
      let uSym : SymPoly k := ⟨uProd k d, uProd_isSymmetric k d⟩
      have hmul_mem : uSym * chernCharSym k d (completeHomog k (r : ℤ)) ∈ grassmannIdeal k n := by
        rw [mem_grassmannIdeal_iff hkn]
        have heq : (uSym * chernCharSym k d (completeHomog k (r : ℤ))).1 * vander k =
            chernCharPoly k d (alternant k (fun i => α i + rho k i)) := by
          rw [← schurPoly_mul_vander, ← hsch, map_mul, chernCharPoly_vander]
          change uProd k d * chernCharPoly k d (completeHomog k (r : ℤ)).1 * vander k = _
          ring
        rw [heq, alternant_eq_sum_monomial, map_sum]
        intro e he
        have hmem := MvPolynomial.support_sum he
        rw [Finset.mem_biUnion] at hmem
        rcases hmem with ⟨σ, _, heσ⟩
        have hmon :
            chernCharPoly k d (MvPolynomial.monomial
                (∑ i : Fin k, Finsupp.single (σ i) (α i + rho k i)) (1 : ℚ)) =
              ∏ i : Fin k, fPoly k d (σ i) ^ (α i + rho k i) := by
          have hprod : ∀ s : Finset (Fin k),
              MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (σ i) (α i + rho k i)) (1 : ℚ) =
                ∏ i ∈ s, (MvPolynomial.X (σ i) : MvPolynomial (Fin k) ℚ) ^ (α i + rho k i) := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp [MvPolynomial.monomial_zero']
            | cons x t hx ih =>
                rw [Finset.sum_cons, Finset.prod_cons, ← ih, MvPolynomial.X_pow_eq_monomial,
                  MvPolynomial.monomial_mul, mul_one]
          rw [hprod Finset.univ, map_prod]
          simp [chernCharPoly_eq_aeval, map_pow]
        rw [map_smul, hmon] at heσ
        have heσ' := MvPolynomial.support_smul heσ
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hkpos⟩ : Fin k))] at heσ'
        obtain ⟨g₀, hg₀⟩ := fPoly_dvd_X k d (σ ⟨0, hkpos⟩)
        rw [hg₀, mul_pow, mul_assoc] at heσ'
        have hmul_s := MvPolynomial.support_mul _ _ heσ'
        rw [Finset.mem_add] at hmul_s
        rcases hmul_s with ⟨e₁, he₁, e₂, _, rfl⟩
        rw [MvPolynomial.X_pow_eq_monomial] at he₁
        have he₁_eq : e₁ = Finsupp.single (σ ⟨0, hkpos⟩) (α ⟨0, hkpos⟩ + rho k ⟨0, hkpos⟩) :=
          Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he₁)
        refine ⟨σ ⟨0, hkpos⟩, ?_⟩
        rw [he₁_eq, Finsupp.add_apply, Finsupp.single_eq_same]
        simp only [α, if_pos rfl, rho]
        omega
      have hmk0 : Ideal.Quotient.mk (grassmannIdeal k n) uSym *
          Ideal.Quotient.mk (grassmannIdeal k n)
            (chernCharSym k d (completeHomog k (r : ℤ))) = 0 := by
        rw [← map_mul]
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmul_mem
      have hunit := mk_uProd_isUnit (d := d) hkn hd
      exact (Ideal.Quotient.eq_zero_iff_mem).mp (hunit.mul_right_eq_zero.mp hmk0)
  · rw [map_zero]; exact Ideal.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Ideal.add_mem _ hx hy
  · intro a x _ hx; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx

private lemma support_aeval_sub_gt {k m : ℕ} {g₁ g₂ : Fin k → MvPolynomial (Fin k) ℚ}
    (hg : ∀ j : Fin k, ∀ e ∈ (g₁ j - g₂ j).support, m < e.degree)
    (p : MvPolynomial (Fin k) ℚ) :
    ∀ e ∈ (MvPolynomial.aeval g₁ p - MvPolynomial.aeval g₂ p).support, m < e.degree := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      intro e he
      simp at he
  | add p q ihp ihq =>
      intro e he
      rw [map_add, map_add, add_sub_add_comm] at he
      rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
      · exact ihp e h
      · exact ihq e h
  | mul_X p j ihp =>
      intro e he
      rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at he
      have hid : MvPolynomial.aeval g₁ p * g₁ j - MvPolynomial.aeval g₂ p * g₂ j =
          (MvPolynomial.aeval g₁ p - MvPolynomial.aeval g₂ p) * g₁ j +
            MvPolynomial.aeval g₂ p * (g₁ j - g₂ j) := by ring
      rw [hid] at he
      rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
      · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h) with ⟨e₁, he₁, e₂, _, rfl⟩
        have := ihp e₁ he₁
        rw [finsupp_degree_add]
        omega
      · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h) with ⟨e₁, _, e₂, he₂, rfl⟩
        have := hg j e₂ he₂
        rw [finsupp_degree_add]
        omega

private lemma chernCharSym_mk_eq {k n d₁ d₂ : ℕ} (hkn : k ≤ n)
    (hd₁ : k * (n - k) ≤ d₁) (hd₂ : k * (n - k) ≤ d₂) (p : SymPoly k) :
    Ideal.Quotient.mk (grassmannIdeal k n) (chernCharSym k d₁ p) =
      Ideal.Quotient.mk (grassmannIdeal k n) (chernCharSym k d₂ p) := by
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  apply support_gt_mem_grassmannIdeal hkn
  apply support_aeval_sub_gt
  intro j e he
  have hsub : ∀ m, m ≤ k * (n - k) →
      MvPolynomial.coeff e (fPoly k d₁ j - fPoly k d₂ j) = 0 ∨ k * (n - k) < e.degree := by
    intro _ _
    by_cases hgt : k * (n - k) < e.degree
    · exact Or.inr hgt
    · left
      rw [MvPolynomial.coeff_sub]
      have hf : ∀ d, k * (n - k) ≤ d →
          MvPolynomial.coeff e (fPoly k d j) =
            ∑ m ∈ Finset.Icc 1 (k * (n - k)),
              ((-1 : ℚ) ^ (m - 1) / (Nat.factorial m : ℚ)) *
                MvPolynomial.coeff e ((MvPolynomial.X j : MvPolynomial (Fin k) ℚ) ^ m) := by
        intro d hd
        unfold fPoly
        rw [MvPolynomial.coeff_sum]
        have hsub_icc : Finset.Icc 1 (k * (n - k)) ⊆ Finset.Icc 1 d :=
          Finset.Icc_subset_Icc_right hd
        rw [← Finset.sum_subset hsub_icc]
        · refine Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.coeff_smul, smul_eq_mul]
        · intro m hm hnot
          rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.coeff_monomial]
          rw [if_neg, mul_zero]
          intro heq
          apply hgt
          rw [← heq, Finsupp.degree_single]
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          simp only [Finset.mem_Icc, not_and, not_le] at hnot
          exact hnot hm1
      rw [hf d₁ hd₁, hf d₂ hd₂, sub_self]
  rcases hsub 0 (Nat.zero_le _) with h0 | hgt
  · exact absurd h0 (MvPolynomial.mem_support_iff.mp he)
  · exact hgt

private noncomputable def chernCharAlgHom (k n : ℕ) (hkn : k ≤ n) :
    K0Ring k n →ₐ[ℚ] ChowRing k n :=
  Ideal.Quotient.liftₐ (grassmannIdeal k n)
    ((Ideal.Quotient.mkₐ ℚ (grassmannIdeal k n)).comp (chernCharSym k (k * (n - k) + 2)))
    (fun p hp => by
      change Ideal.Quotient.mk (grassmannIdeal k n) (chernCharSym k (k * (n - k) + 2) p) = 0
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr
        (chernCharSym_maps_grassmannIdeal hkn (by omega) p hp))

private lemma chernCharAlgHom_mk (k n : ℕ) (hkn : k ≤ n) (d : ℕ) (hd : k * (n - k) ≤ d)
    (p : SymPoly k) :
    chernCharAlgHom k n hkn (Ideal.Quotient.mk (grassmannIdeal k n) p) =
      Ideal.Quotient.mk (grassmannIdeal k n) (chernCharSym k d p) := by
  change Ideal.Quotient.mk (grassmannIdeal k n) (chernCharSym k (k * (n - k) + 2) p) = _
  exact chernCharSym_mk_eq hkn (by omega) hd p

private lemma support_chernCharPoly_sub_gt {k d c : ℕ} (hd : 1 ≤ d)
    {p : MvPolynomial (Fin k) ℚ} (hp : p.IsHomogeneous c) :
    ∀ e ∈ (chernCharPoly k d p - p).support, c < e.degree := by
  have hfx : ∀ j : Fin k, ∀ e ∈ (fPoly k d j - MvPolynomial.X j).support, 2 ≤ e.degree := by
    intro j e he
    have hcoeff : MvPolynomial.coeff e (fPoly k d j - MvPolynomial.X j) ≠ 0 :=
      MvPolynomial.mem_support_iff.mp he
    have h1 : fPoly k d j - MvPolynomial.X j =
        ∑ m ∈ Finset.Icc 2 d,
          ((-1 : ℚ) ^ (m - 1) / (Nat.factorial m : ℚ)) • (MvPolynomial.X j) ^ m := by
      unfold fPoly
      have hsplit : Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp
    rw [h1, MvPolynomial.coeff_sum] at hcoeff
    by_contra hlt
    apply hcoeff
    apply Finset.sum_eq_zero
    intro m hm
    rw [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      smul_eq_mul, if_neg, mul_zero]
    intro heq
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [← heq, Finsupp.degree_single] at hlt
    omega
  have hmon : ∀ e₀ : Fin k →₀ ℕ, ∀ e ∈
      (chernCharPoly k d (MvPolynomial.monomial e₀ (1 : ℚ)) -
        MvPolynomial.monomial e₀ (1 : ℚ)).support, e₀.degree < e.degree := by
    intro e₀
    induction e₀ using Finsupp.induction with
    | zero =>
        intro e he
        simp [MvPolynomial.monomial_zero'] at he
    | single_add j r g hj hr ih =>
        intro e he
        have hr_step : ∀ (r : ℕ) (g : Fin k →₀ ℕ),
            (∀ e' ∈ (chernCharPoly k d (MvPolynomial.monomial g 1) -
                MvPolynomial.monomial g 1).support, g.degree < e'.degree) →
            ∀ e ∈ (chernCharPoly k d (MvPolynomial.monomial (Finsupp.single j r + g) 1) -
                MvPolynomial.monomial (Finsupp.single j r + g) 1).support,
              (Finsupp.single j r + g).degree < e.degree := by
          intro r
          induction r with
          | zero =>
              intro g hg e he
              simp only [Finsupp.single_zero, zero_add] at he ⊢
              exact hg e he
          | succ r ihr =>
              intro g hg e he
              have hsplit : Finsupp.single j (r + 1) + g =
                  Finsupp.single j 1 + (Finsupp.single j r + g) := by
                ext x; simp [Finsupp.single_apply]; split_ifs <;> omega
              rw [hsplit] at he ⊢
              let q := MvPolynomial.monomial (Finsupp.single j r + g) (1 : ℚ)
              have hmq : MvPolynomial.monomial (Finsupp.single j 1 + (Finsupp.single j r + g))
                  (1 : ℚ) = MvPolynomial.X j * q := by
                rw [X_eq_monomial, MvPolynomial.monomial_mul, mul_one]
              rw [hmq, map_mul, chernCharPoly_eq_aeval, MvPolynomial.aeval_X] at he
              have hid : fPoly k d j * MvPolynomial.aeval (fPoly k d) q - MvPolynomial.X j * q =
                  (fPoly k d j - MvPolynomial.X j) * MvPolynomial.aeval (fPoly k d) q +
                    MvPolynomial.X j * (MvPolynomial.aeval (fPoly k d) q - q) := by ring
              rw [hid] at he
              have hq_deg : ∀ e' ∈ (MvPolynomial.aeval (fPoly k d) q).support,
                  (Finsupp.single j r + g).degree ≤ e'.degree := by
                intro e' he'
                have hsplit_q : MvPolynomial.aeval (fPoly k d) q =
                    (MvPolynomial.aeval (fPoly k d) q - q) + q := by ring
                rw [hsplit_q] at he'
                rcases Finset.mem_union.mp (MvPolynomial.support_add he') with h1 | h2
                · exact le_of_lt (ihr g hg e' h1)
                · have h2' : e' = Finsupp.single j r + g :=
                    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h2)
                  rw [h2']
              rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h1 | h2
              · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h1) with
                  ⟨e₁, he₁, e₂, he₂, rfl⟩
                have h1' := hfx j e₁ he₁
                have h2' := hq_deg e₂ he₂
                have hlhs : (Finsupp.single j 1 + (Finsupp.single j r + g)).degree =
                    1 + (Finsupp.single j r + g).degree := by
                  rw [finsupp_degree_add, Finsupp.degree_single]
                have hrhs : (e₁ + e₂).degree = e₁.degree + e₂.degree := finsupp_degree_add e₁ e₂
                omega
              · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2) with
                  ⟨e₁, he₁, e₂, he₂, rfl⟩
                have h1' : e₁ = Finsupp.single j 1 := by
                  rw [X_eq_monomial] at he₁
                  exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he₁)
                have h2' := ihr g hg e₂ he₂
                have hlhs : (Finsupp.single j 1 + (Finsupp.single j r + g)).degree =
                    1 + (Finsupp.single j r + g).degree := by
                  rw [finsupp_degree_add, Finsupp.degree_single]
                have hrhs : (e₁ + e₂).degree = 1 + e₂.degree := by
                  rw [h1', finsupp_degree_add, Finsupp.degree_single]
                omega
        exact hr_step r g ih e he
  intro e he
  rw [p.as_sum, map_sum, ← Finset.sum_sub_distrib] at he
  have hmem := MvPolynomial.support_sum he
  rw [Finset.mem_biUnion] at hmem
  rcases hmem with ⟨e₀, he₀, hee₀⟩
  have hdeg0 : e₀.degree = c := isHomogeneous_degree hp he₀
  have hsmul : MvPolynomial.monomial e₀ (MvPolynomial.coeff e₀ p) =
      MvPolynomial.coeff e₀ p • MvPolynomial.monomial e₀ (1 : ℚ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul, map_smul, ← smul_sub] at hee₀
  have := hmon e₀ e (MvPolynomial.support_smul hee₀)
  omega

private lemma chernCharAlgHom_bijective (k n : ℕ) (hkn : k ≤ n) :
    Function.Bijective (chernCharAlgHom k n hkn) := by
  classical
  let d₀ := k * (n - k) + 2
  have hinj : Function.Injective (chernCharAlgHom k n hkn) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    let α : ℕ → ChowRing k n := fun c =>
      Ideal.Quotient.mk (grassmannIdeal k n)
        ⟨MvPolynomial.homogeneousComponent c p.1, homogeneousComponent_isSymmetric p.2 c⟩
    have hα_mem : ∀ c, α c ∈ chowDegree k n c := fun c =>
      ⟨⟨MvPolynomial.homogeneousComponent c p.1, homogeneousComponent_isSymmetric p.2 c⟩,
        MvPolynomial.homogeneousComponent_isHomogeneous c p.1, rfl⟩
    have hα_zero : ∀ c, k * (n - k) < c → α c = 0 := fun c hc =>
      (Ideal.Quotient.eq_zero_iff_mem).mpr
        (isHomogeneous_mem_grassmannIdeal_of_gt hkn hc
          (MvPolynomial.homogeneousComponent_isHomogeneous c p.1))
    have hdecomp : Ideal.Quotient.mk (grassmannIdeal k n) p =
        ∑ c ∈ Finset.range (k * (n - k) + 1), α c := by
      have hp_sum' : Ideal.Quotient.mk (grassmannIdeal k n) p =
          ∑ c ∈ Finset.range (max (p.1.totalDegree + 1) (k * (n - k) + 1)), α c := by
        have h1 : p = ∑ c ∈ Finset.range (p.1.totalDegree + 1),
            (⟨MvPolynomial.homogeneousComponent c p.1,
              homogeneousComponent_isSymmetric p.2 c⟩ : SymPoly k) := by
          apply Subtype.ext; rw [coe_sym_sum]
          exact (MvPolynomial.sum_homogeneousComponent p.1).symm
        have h2 : Ideal.Quotient.mk (grassmannIdeal k n) p =
            ∑ c ∈ Finset.range (p.1.totalDegree + 1), α c := by
          conv_lhs => rw [h1]
          rw [map_sum]
        rw [h2]
        refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun c _ hnot => ?_
        have hz : MvPolynomial.homogeneousComponent c p.1 = 0 := by
          ext e
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
          split_ifs with hdeg
          · by_contra hne
            have hle : e.degree ≤ _ :=
              MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
            simp only [Finset.mem_range, not_lt] at hnot
            omega
          · rfl
        have : (⟨MvPolynomial.homogeneousComponent c p.1,
            homogeneousComponent_isSymmetric p.2 c⟩ : SymPoly k) = 0 := Subtype.ext hz
        simp [α, this]
      rw [hp_sum']
      symm
      refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun c _ hnot => ?_
      apply hα_zero
      simp only [Finset.mem_range, not_lt] at hnot
      omega
    have hα_all_zero : ∀ c, α c = 0 := by
      by_contra hne
      push Not at hne
      let c₀ := Nat.find hne
      have hc₀_ne : α c₀ ≠ 0 := Nat.find_spec hne
      have hc₀_le : c₀ ≤ k * (n - k) := by
        by_contra hgt
        exact hc₀_ne (hα_zero c₀ (by omega))
      have hmin : ∀ c < c₀, α c = 0 := fun c hc => of_not_not (Nat.find_min hne hc)
      let q : SymPoly k :=
        ∑ c ∈ Finset.Icc c₀ (k * (n - k)),
          ⟨MvPolynomial.homogeneousComponent c p.1, homogeneousComponent_isSymmetric p.2 c⟩
      have hq_mk : Ideal.Quotient.mk (grassmannIdeal k n) q =
          Ideal.Quotient.mk (grassmannIdeal k n) p := by
        rw [hdecomp]
        dsimp only [q]
        rw [map_sum]
        have hsub : Finset.Icc c₀ (k * (n - k)) ⊆ Finset.range (k * (n - k) + 1) := by
          intro c hc; simp only [Finset.mem_Icc, Finset.mem_range] at hc ⊢; omega
        rw [Finset.sum_subset hsub]
        intro c hc hnot
        simp only [Finset.mem_range] at hc
        simp only [Finset.mem_Icc, not_and, not_le] at hnot
        have hlt : c < c₀ := by omega
        exact hmin c hlt
      have hch_q : Ideal.Quotient.mk (grassmannIdeal k n) (chernCharSym k d₀ q) = 0 := by
        rw [← chernCharAlgHom_mk k n hkn d₀ (by omega) q, hq_mk, hx]
      have hcomp_c0 : MvPolynomial.homogeneousComponent c₀ (chernCharPoly k d₀ q.1) =
          MvPolynomial.homogeneousComponent c₀ p.1 := by
        have hq_val : q.1 =
            MvPolynomial.homogeneousComponent c₀ p.1 +
              ∑ c ∈ Finset.Icc (c₀ + 1) (k * (n - k)), MvPolynomial.homogeneousComponent c p.1 := by
          have hsplit : Finset.Icc c₀ (k * (n - k)) =
              insert c₀ (Finset.Icc (c₀ + 1) (k * (n - k))) := by
            ext c; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          dsimp only [q]
          rw [coe_sym_sum, hsplit, Finset.sum_insert (by simp)]
        rw [hq_val, map_add, map_sum, map_add, map_sum]
        have h1 : MvPolynomial.homogeneousComponent c₀
            (chernCharPoly k d₀ (MvPolynomial.homogeneousComponent c₀ p.1)) =
            MvPolynomial.homogeneousComponent c₀ p.1 := by
          have hdiff := support_chernCharPoly_sub_gt (k := k) (d := d₀) (by omega)
            (MvPolynomial.homogeneousComponent_isHomogeneous c₀ p.1)
          ext e
          rw [MvPolynomial.coeff_homogeneousComponent]
          by_cases hdeg : e.degree = c₀
          · rw [if_pos hdeg]
            have h0 : MvPolynomial.coeff e
                (chernCharPoly k d₀ (MvPolynomial.homogeneousComponent c₀ p.1) -
                  MvPolynomial.homogeneousComponent c₀ p.1) = 0 := by
              by_contra hne'
              have := hdiff e (MvPolynomial.mem_support_iff.mpr hne')
              omega
            rw [MvPolynomial.coeff_sub, sub_eq_zero] at h0
            exact h0
          · rw [if_neg hdeg]
            symm
            rw [MvPolynomial.coeff_homogeneousComponent, if_neg hdeg]
        have h2 : ∑ c ∈ Finset.Icc (c₀ + 1) (k * (n - k)),
            MvPolynomial.homogeneousComponent c₀
              (chernCharPoly k d₀ (MvPolynomial.homogeneousComponent c p.1)) = 0 := by
          apply Finset.sum_eq_zero
          intro c hc
          have hc_gt : c₀ < c := by
            have := (Finset.mem_Icc.mp hc).1; omega
          have hdiff := support_chernCharPoly_sub_gt (k := k) (d := d₀) (by omega)
            (MvPolynomial.homogeneousComponent_isHomogeneous c p.1)
          ext e
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
          split_ifs with hdeg
          · have hsub0 : MvPolynomial.coeff e
                (chernCharPoly k d₀ (MvPolynomial.homogeneousComponent c p.1) -
                  MvPolynomial.homogeneousComponent c p.1) = 0 := by
              by_contra hne'
              have := hdiff e (MvPolynomial.mem_support_iff.mpr hne')
              omega
            rw [MvPolynomial.coeff_sub, sub_eq_zero] at hsub0
            rw [hsub0, MvPolynomial.coeff_homogeneousComponent, if_neg (by omega)]
          · rfl
        rw [h1, h2, add_zero]
      let β : ℕ → ChowRing k n := fun c =>
        Ideal.Quotient.mk (grassmannIdeal k n)
          ⟨MvPolynomial.homogeneousComponent c (chernCharSym k d₀ q).1,
            homogeneousComponent_isSymmetric (chernCharSym k d₀ q).2 c⟩
      have hβ_sum : ∑ c ∈ Finset.range (k * (n - k) + 1), β c = 0 := by
        have h1 : Ideal.Quotient.mk (grassmannIdeal k n) (chernCharSym k d₀ q) =
            ∑ c ∈ Finset.range (k * (n - k) + 1), β c := by
          have hs : (chernCharSym k d₀ q) =
              ∑ c ∈ Finset.range ((chernCharSym k d₀ q).1.totalDegree + 1),
                (⟨MvPolynomial.homogeneousComponent c (chernCharSym k d₀ q).1,
                  homogeneousComponent_isSymmetric (chernCharSym k d₀ q).2 c⟩ : SymPoly k) := by
            apply Subtype.ext; rw [coe_sym_sum]
            exact (MvPolynomial.sum_homogeneousComponent _).symm
          have hmk_s : Ideal.Quotient.mk (grassmannIdeal k n) (chernCharSym k d₀ q) =
              ∑ c ∈ Finset.range ((chernCharSym k d₀ q).1.totalDegree + 1), β c := by
            conv_lhs => rw [hs]
            rw [map_sum]
          rw [hmk_s]
          have hmax1 :
              ∑ c ∈ Finset.range ((chernCharSym k d₀ q).1.totalDegree + 1), β c =
              ∑ c ∈ Finset.range (max ((chernCharSym k d₀ q).1.totalDegree + 1)
                (k * (n - k) + 1)), β c := by
            refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun c _ hnot => ?_
            have hz : MvPolynomial.homogeneousComponent c (chernCharSym k d₀ q).1 = 0 := by
              ext e
              rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
              split_ifs with hdeg
              · by_contra hne'
                have hle : e.degree ≤ (chernCharSym k d₀ q).1.totalDegree :=
                  MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne')
                simp only [Finset.mem_range, not_lt] at hnot
                omega
              · rfl
            have : (⟨MvPolynomial.homogeneousComponent c (chernCharSym k d₀ q).1,
                homogeneousComponent_isSymmetric (chernCharSym k d₀ q).2 c⟩ : SymPoly k) = 0 :=
              Subtype.ext hz
            simp [β, this]
          rw [hmax1]
          symm
          refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun c _ hnot => ?_
          simp only [Finset.mem_range, not_lt] at hnot
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr
            (isHomogeneous_mem_grassmannIdeal_of_gt hkn (by omega)
              (MvPolynomial.homogeneousComponent_isHomogeneous c _))
        rw [← h1, hch_q]
      have hβ_eq0 := chowDegree_decomp_unique hkn
        (α := fun _ => 0) (β := β)
        (fun _ => Submodule.zero_mem _) (fun _ _ => rfl)
        (fun c => ⟨_, MvPolynomial.homogeneousComponent_isHomogeneous c _, rfl⟩)
        (fun c hc => (Ideal.Quotient.eq_zero_iff_mem).mpr
          (isHomogeneous_mem_grassmannIdeal_of_gt hkn hc
            (MvPolynomial.homogeneousComponent_isHomogeneous c _)))
        (by simpa using hβ_sum)
      have hβc0 : β c₀ = 0 := congr_fun hβ_eq0 c₀
      have hβ_eq_α : β c₀ = α c₀ := by
        simp only [β, α]
        congr 1
        apply Subtype.ext
        exact hcomp_c0
      exact hc₀_ne (hβ_eq_α ▸ hβc0)
    rw [hdecomp]
    exact Finset.sum_eq_zero fun c _ => hα_all_zero c
  have hsurj : Function.Surjective (chernCharAlgHom k n hkn) := by
    let _instFinBox : Fintype (BoxPart k n) := Fintype.ofFinite _
    let b : Module.Basis (BoxPart k n) ℚ (ChowRing k n) :=
      Module.Basis.mk (schubertClass_linearIndependent hkn)
        (le_of_eq (schubertClass_span_eq_top hkn).symm)
    have : Module.Finite ℚ (ChowRing k n) := Module.Finite.of_basis b
    have hiff := LinearMap.injective_iff_surjective (f := (chernCharAlgHom k n hkn).toLinearMap)
    exact hiff.mp hinj
  exact ⟨hinj, hsurj⟩

/-! ### Section 6: Exact homogeneous components of `ch([O_{X_λ}])` -/

private lemma homogeneousComponent_mul_of_vanish {k : ℕ} {p q : MvPolynomial (Fin k) ℚ}
    {d e : ℕ} (hp : ∀ m < d, MvPolynomial.homogeneousComponent m p = 0)
    (hq : ∀ m < e, MvPolynomial.homogeneousComponent m q = 0) :
    (∀ m < d + e, MvPolynomial.homogeneousComponent m (p * q) = 0) ∧
    MvPolynomial.homogeneousComponent (d + e) (p * q) =
      MvPolynomial.homogeneousComponent d p * MvPolynomial.homogeneousComponent e q ∧
    MvPolynomial.homogeneousComponent (d + e + 1) (p * q) =
      MvPolynomial.homogeneousComponent (d + 1) p * MvPolynomial.homogeneousComponent e q +
        MvPolynomial.homogeneousComponent d p * MvPolynomial.homogeneousComponent (e + 1) q := by
  have hp_deg : ∀ u ∈ p.support, d ≤ u.degree := by
    intro u hu
    by_contra hlt
    have h0 := congr_arg (MvPolynomial.coeff u) (hp u.degree (by omega))
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl, MvPolynomial.coeff_zero] at h0
    exact MvPolynomial.mem_support_iff.mp hu h0
  have hq_deg : ∀ v ∈ q.support, e ≤ v.degree := by
    intro v hv
    by_contra hlt
    have h0 := congr_arg (MvPolynomial.coeff v) (hq v.degree (by omega))
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl, MvPolynomial.coeff_zero] at h0
    exact MvPolynomial.mem_support_iff.mp hv h0
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    ext w
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
    split_ifs with hw
    · rw [MvPolynomial.coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨u, v⟩ huv
      have hadd : u + v = w := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      by_cases hu : u ∈ p.support
      · by_cases hv : v ∈ q.support
        · have hd1 := hp_deg u hu
          have he1 := hq_deg v hv
          have : (u + v).degree = w.degree := congr_arg Finsupp.degree hadd
          rw [finsupp_degree_add] at this
          omega
        · rw [MvPolynomial.notMem_support_iff.mp hv, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hu, zero_mul]
    · rfl
  · ext w
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul]
    by_cases hw : w.degree = d + e
    · rw [if_pos hw, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun uv huv => ?_
      rcases uv with ⟨u, v⟩
      dsimp only
      have hadd : u + v = w := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      by_cases hu : u ∈ p.support
      · by_cases hv : v ∈ q.support
        · have hd1 := hp_deg u hu
          have he1 := hq_deg v hv
          have hsum : u.degree + v.degree = d + e := by
            rw [← finsupp_degree_add, hadd, hw]
          rw [if_pos (by omega), if_pos (by omega)]
        · rw [MvPolynomial.notMem_support_iff.mp hv]; simp
      · rw [MvPolynomial.notMem_support_iff.mp hu]; simp
    · rw [if_neg hw]
      symm
      rw [MvPolynomial.coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨u, v⟩ huv
      dsimp only
      have hadd : u + v = w := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      have hdeg : u.degree + v.degree = w.degree := by
        rw [← finsupp_degree_add, hadd]
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      split_ifs <;> first | omega | simp
  · ext w
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_add]
    by_cases hw : w.degree = d + e + 1
    · rw [if_pos hw, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun uv huv => ?_
      rcases uv with ⟨u, v⟩
      dsimp only
      have hadd : u + v = w := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      simp only [MvPolynomial.coeff_homogeneousComponent]
      by_cases hu : u ∈ p.support
      · by_cases hv : v ∈ q.support
        · have hd1 := hp_deg u hu
          have he1 := hq_deg v hv
          have hsum : u.degree + v.degree = d + e + 1 := by
            rw [← finsupp_degree_add, hadd, hw]
          by_cases hcase : u.degree = d
          · have hv1 : v.degree = e + 1 := by omega
            rw [if_neg (by omega), if_pos hcase, if_pos hv1, zero_mul, zero_add]
          · have hu1 : u.degree = d + 1 := by omega
            have hv0 : v.degree = e := by omega
            rw [if_pos hu1, if_pos hv0, if_neg (by omega), zero_mul, add_zero]
        · rw [MvPolynomial.notMem_support_iff.mp hv]; simp
      · rw [MvPolynomial.notMem_support_iff.mp hu]; simp
    · rw [if_neg hw]
      symm
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      rintro ⟨u, v⟩ huv
      dsimp only
      have hadd : u + v = w := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      simp only [MvPolynomial.coeff_homogeneousComponent]
      have hdeg : u.degree + v.degree = w.degree := by
        rw [← finsupp_degree_add, hadd]
      split_ifs <;> first | omega | simp

private lemma homogeneousComponent_prod_of_vanish {k : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → MvPolynomial (Fin k) ℚ) (a : ι → ℕ)
    (hg : ∀ i ∈ s, ∀ m < a i, MvPolynomial.homogeneousComponent m (g i) = 0) :
    (∀ m < ∑ i ∈ s, a i, MvPolynomial.homogeneousComponent m (∏ i ∈ s, g i) = 0) ∧
    MvPolynomial.homogeneousComponent (∑ i ∈ s, a i) (∏ i ∈ s, g i) =
      ∏ i ∈ s, MvPolynomial.homogeneousComponent (a i) (g i) ∧
    MvPolynomial.homogeneousComponent (∑ i ∈ s, a i + 1) (∏ i ∈ s, g i) =
      ∑ r ∈ s,
        ∏ i ∈ s,
          if i = r then MvPolynomial.homogeneousComponent (a i + 1) (g i)
          else MvPolynomial.homogeneousComponent (a i) (g i) := by
  induction s using Finset.cons_induction with
  | empty =>
      refine ⟨fun m hm => by simp at hm, ?_, ?_⟩
      · simp only [Finset.sum_empty, Finset.prod_empty, homComp_one, ↓reduceIte]
      · simp only [Finset.sum_empty, zero_add, Finset.prod_empty, homComp_one,
          show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
  | cons x t hx ih =>
      have hgt : ∀ i ∈ t, ∀ m < a i, MvPolynomial.homogeneousComponent m (g i) = 0 :=
        fun i hi => hg i (Finset.mem_cons_of_mem hi)
      obtain ⟨ih0, ih1, ih2⟩ := ih hgt
      have hgx : ∀ m < a x, MvPolynomial.homogeneousComponent m (g x) = 0 :=
        hg x (Finset.mem_cons_self x t)
      obtain ⟨hm0, hm1, hm2⟩ := homogeneousComponent_mul_of_vanish hgx ih0
      simp only [Finset.sum_cons, Finset.prod_cons]
      refine ⟨hm0, ?_, ?_⟩
      · rw [hm1, ih1]
      · rw [hm2, ih1, ih2, Finset.mul_sum]
        congr 1
        · simp only [↓reduceIte]
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [if_neg (fun (h : i = x) => hx (h ▸ hi))]
        · refine Finset.sum_congr rfl fun r hr => ?_
          rw [if_neg (fun (h : x = r) => hx (h ▸ hr))]

private lemma homogeneousComponent_fPoly {k d : ℕ} (hd : 2 ≤ d) (j : Fin k) :
    (∀ m < 1, MvPolynomial.homogeneousComponent m (fPoly k d j) = 0) ∧
    MvPolynomial.homogeneousComponent 1 (fPoly k d j) = MvPolynomial.X j ∧
    MvPolynomial.homogeneousComponent 2 (fPoly k d j) =
      (-(1 / 2 : ℚ)) • (MvPolynomial.X j : MvPolynomial (Fin k) ℚ) ^ 2 := by
  have hXpow : ∀ r : ℕ, ((MvPolynomial.X j : MvPolynomial (Fin k) ℚ) ^ r).IsHomogeneous r := by
    intro r
    have h := (MvPolynomial.isHomogeneous_X ℚ j).pow r
    simpa [one_mul] using h
  have hc : ∀ m, MvPolynomial.homogeneousComponent m (fPoly k d j) =
      if m ∈ Finset.Icc 1 d then
        ((-1 : ℚ) ^ (m - 1) / (Nat.factorial m : ℚ)) • (MvPolynomial.X j) ^ m
      else 0 := by
    intro m
    unfold fPoly
    rw [map_sum]
    by_cases hm : m ∈ Finset.Icc 1 d
    · rw [if_pos hm, Finset.sum_eq_single m]
      · rw [map_smul, homComp_eq_self (hXpow m)]
      · intro r _ hrm
        rw [map_smul, homComp_eq_zero (hXpow r) hrm, smul_zero]
      · intro hnot; exact absurd hm hnot
    · rw [if_neg hm]
      apply Finset.sum_eq_zero
      intro r hr
      have hne : r ≠ m := fun h => hm (h ▸ hr)
      rw [map_smul, homComp_eq_zero (hXpow r) hne, smul_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    rw [hc m, if_neg]
    simp only [Finset.mem_Icc]; omega
  · rw [hc 1, if_pos (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
    simp
  · rw [hc 2, if_pos (Finset.mem_Icc.mpr ⟨by omega, hd⟩)]
    norm_num

private lemma homogeneousComponent_fPoly_pow {k d : ℕ} (hd : 2 ≤ d) (j : Fin k) (a : ℕ) :
    (∀ m < a, MvPolynomial.homogeneousComponent m (fPoly k d j ^ a) = 0) ∧
    MvPolynomial.homogeneousComponent a (fPoly k d j ^ a) = (MvPolynomial.X j) ^ a ∧
    MvPolynomial.homogeneousComponent (a + 1) (fPoly k d j ^ a) =
      (-((a : ℚ) / 2)) • (MvPolynomial.X j : MvPolynomial (Fin k) ℚ) ^ (a + 1) := by
  obtain ⟨hf0, hf1, hf2⟩ := homogeneousComponent_fPoly hd j
  induction a with
  | zero =>
      refine ⟨fun m hm => by simp at hm, ?_, ?_⟩
      · simp only [pow_zero, homComp_one, ↓reduceIte]
      · simp only [pow_zero, zero_add, homComp_one, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
          Nat.cast_zero, zero_div, neg_zero, zero_smul]
  | succ a ih =>
      obtain ⟨ih0, ih1, ih2⟩ := ih
      obtain ⟨hm0, hm1, hm2⟩ := homogeneousComponent_mul_of_vanish ih0 hf0
      rw [pow_succ]
      refine ⟨hm0, ?_, ?_⟩
      · rw [hm1, ih1, hf1, pow_succ]
      · rw [hm2, ih1, ih2, hf1, hf2]
        rw [smul_mul_assoc, mul_smul_comm, ← pow_succ, ← pow_add, ← add_smul]
        have hcoeff : -((a : ℚ) / 2) + -(1 / 2 : ℚ) = -(((a + 1 : ℕ) : ℚ) / 2) := by
          push_cast; ring
        rw [hcoeff]

private lemma homogeneousComponent_one_sub_fPoly_pow {k d : ℕ} (hd : 2 ≤ d) (j : Fin k) (b : ℕ) :
    MvPolynomial.homogeneousComponent 0 ((1 - fPoly k d j) ^ b) = 1 ∧
    MvPolynomial.homogeneousComponent 1 ((1 - fPoly k d j) ^ b) =
      (-(b : ℚ)) • (MvPolynomial.X j : MvPolynomial (Fin k) ℚ) := by
  obtain ⟨hf0, hf1, _⟩ := homogeneousComponent_fPoly hd j
  have h10 : MvPolynomial.homogeneousComponent 0 (1 - fPoly k d j) = 1 := by
    rw [map_sub, homComp_one, if_pos rfl, hf0 0 (by omega), sub_zero]
  have h11 : MvPolynomial.homogeneousComponent 1 (1 - fPoly k d j) =
      (-1 : ℚ) • MvPolynomial.X j := by
    rw [map_sub, homComp_one, if_neg (by omega), hf1, zero_sub, neg_one_smul]
  induction b with
  | zero =>
      refine ⟨by simp only [pow_zero, homComp_one, ↓reduceIte],
        by simp only [pow_zero, homComp_one, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
          Nat.cast_zero, neg_zero, zero_smul]⟩
  | succ b ih =>
      obtain ⟨ih0, ih1⟩ := ih
      obtain ⟨_, hm1, hm2⟩ := homogeneousComponent_mul_of_vanish
        (d := 0) (e := 0) (fun m hm => by simp at hm) (fun m hm => by simp at hm)
        (p := (1 - fPoly k d j) ^ b) (q := 1 - fPoly k d j)
      rw [pow_succ]
      refine ⟨?_, ?_⟩
      · simpa [ih0, h10] using hm1
      · simp only [zero_add] at hm2
        rw [hm2, ih0, ih1, h10, h11, mul_one, one_mul, ← add_smul]
        congr 1
        push_cast; ring

private lemma homogeneousComponent_entry {k d : ℕ} (hd : 2 ≤ d) (j : Fin k) (a b : ℕ) :
    (∀ m < a, MvPolynomial.homogeneousComponent m
        (fPoly k d j ^ a * (1 - fPoly k d j) ^ b) = 0) ∧
    MvPolynomial.homogeneousComponent a (fPoly k d j ^ a * (1 - fPoly k d j) ^ b) =
      (MvPolynomial.X j) ^ a ∧
    MvPolynomial.homogeneousComponent (a + 1) (fPoly k d j ^ a * (1 - fPoly k d j) ^ b) =
      (-((a : ℚ) / 2 + (b : ℚ))) • (MvPolynomial.X j : MvPolynomial (Fin k) ℚ) ^ (a + 1) := by
  obtain ⟨h0, h1, h2⟩ := homogeneousComponent_fPoly_pow hd j a
  obtain ⟨g0, g1⟩ := homogeneousComponent_one_sub_fPoly_pow hd j b
  obtain ⟨hm0, hm1, hm2⟩ := homogeneousComponent_mul_of_vanish h0 (e := 0)
    (fun m hm => by simp at hm) (q := (1 - fPoly k d j) ^ b)
  simp only [add_zero] at hm0 hm1 hm2
  refine ⟨hm0, ?_, ?_⟩
  · rw [hm1, h1, g0, mul_one]
  · rw [hm2, h1, h2, g0, g1, mul_one, mul_smul_comm, ← pow_succ, ← add_smul]
    congr 1
    ring

private lemma homogeneousComponent_uFactor {k d : ℕ} (hd : 2 ≤ d) (p q : Fin k) :
    MvPolynomial.homogeneousComponent 0 (uFactor k d p q) = 1 ∧
    MvPolynomial.homogeneousComponent 1 (uFactor k d p q) =
      (-(1 / 2 : ℚ)) • ((MvPolynomial.X p : MvPolynomial (Fin k) ℚ) + MvPolynomial.X q) := by
  have hc : ∀ m, MvPolynomial.homogeneousComponent m (uFactor k d p q) =
      if m + 1 ∈ Finset.Icc 1 d then
        ((-1 : ℚ) ^ m / (Nat.factorial (m + 1) : ℚ)) •
          ∑ t ∈ Finset.range (m + 1),
            (MvPolynomial.X p : MvPolynomial (Fin k) ℚ) ^ t * (MvPolynomial.X q) ^ (m - t)
      else 0 := by
    intro m
    unfold uFactor
    rw [map_sum]
    have hterm_hom : ∀ r ∈ Finset.Icc 1 d,
        (∑ t ∈ Finset.range r,
          (MvPolynomial.X p : MvPolynomial (Fin k) ℚ) ^ t * (MvPolynomial.X q) ^ (r - 1 - t)
        ).IsHomogeneous (r - 1) := by
      intro r hr
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun t ht => ?_
      have hlt : t < r := Finset.mem_range.mp ht
      have h1 := ((MvPolynomial.isHomogeneous_X ℚ p).pow t).mul
        ((MvPolynomial.isHomogeneous_X ℚ q).pow (r - 1 - t))
      have heq : 1 * t + 1 * (r - 1 - t) = r - 1 := by omega
      rwa [heq] at h1
    by_cases hm : m + 1 ∈ Finset.Icc 1 d
    · rw [if_pos hm, Finset.sum_eq_single (m + 1)]
      · rw [map_smul]
        have hself := homComp_eq_self (hterm_hom (m + 1) hm)
        simp only [Nat.add_sub_cancel] at hself ⊢
        rw [hself]
      · intro r hr hne
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        rw [map_smul, homComp_eq_zero (hterm_hom r hr) (by omega), smul_zero]
      · intro hnot; exact absurd hm hnot
    · rw [if_neg hm]
      apply Finset.sum_eq_zero
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hne : r - 1 ≠ m := by
        intro h
        apply hm
        have hrm : r = m + 1 := by omega
        exact hrm ▸ hr
      rw [map_smul, homComp_eq_zero (hterm_hom r hr) hne, smul_zero]
  refine ⟨?_, ?_⟩
  · rw [hc 0, if_pos (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
    simp
  · rw [hc 1, if_pos (Finset.mem_Icc.mpr ⟨by omega, hd⟩)]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, one_mul, pow_one, mul_one, Nat.sub_self, Nat.sub_zero, add_comm]
    norm_num

private lemma homogeneousComponent_uProd {k d : ℕ} (hd : 2 ≤ d) :
    MvPolynomial.homogeneousComponent 0 (uProd k d) = 1 ∧
    MvPolynomial.homogeneousComponent 1 (uProd k d) =
      (-(((k : ℚ) - 1) / 2)) • (∑ j : Fin k, (MvPolynomial.X j : MvPolynomial (Fin k) ℚ)) := by
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun x => x.1 < x.2
  have hu : uProd k d = ∏ x ∈ pairs, uFactor k d x.1 x.2 := by
    unfold uProd
    rw [Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Finset.prod_filter]
    congr 1; ext q; simp [Finset.mem_Ioi]
  obtain ⟨_, h0, h1⟩ := homogeneousComponent_prod_of_vanish pairs
    (fun x => uFactor k d x.1 x.2) (fun _ => 0) (fun _ _ m hm => by simp at hm)
  simp only [Finset.sum_const_zero, zero_add] at h0 h1
  rw [hu]
  refine ⟨?_, ?_⟩
  · rw [h0]
    exact Finset.prod_eq_one fun x _ => (homogeneousComponent_uFactor hd x.1 x.2).1
  · rw [h1]
    have hsum :
        ∑ r ∈ pairs,
          ∏ x ∈ pairs,
            (if x = r then MvPolynomial.homogeneousComponent 1 (uFactor k d x.1 x.2)
            else MvPolynomial.homogeneousComponent 0 (uFactor k d x.1 x.2)) =
        ∑ r ∈ pairs, (-(1 / 2 : ℚ)) •
          ((MvPolynomial.X r.1 : MvPolynomial (Fin k) ℚ) + MvPolynomial.X r.2) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.prod_eq_single r]
      · rw [if_pos rfl, (homogeneousComponent_uFactor hd r.1 r.2).2]
      · intro x _ hxr
        rw [if_neg hxr, (homogeneousComponent_uFactor hd x.1 x.2).1]
      · intro hnot; exact absurd hr hnot
    rw [hsum, ← Finset.smul_sum]
    have hcount :
        ∑ r ∈ pairs, ((MvPolynomial.X r.1 : MvPolynomial (Fin k) ℚ) + MvPolynomial.X r.2) =
          (((k : ℚ) - 1)) • ∑ j : Fin k, (MvPolynomial.X j : MvPolynomial (Fin k) ℚ) := by
      by_cases hk : k = 0
      · subst hk; simp [pairs]
      · have hsum_dbl :
            ∑ r ∈ pairs, ((MvPolynomial.X r.1 : MvPolynomial (Fin k) ℚ) + MvPolynomial.X r.2) =
              ∑ j : Fin k, ((k - 1 : ℕ) : ℚ) • (MvPolynomial.X j : MvPolynomial (Fin k) ℚ) := by
          rw [Finset.sum_add_distrib]
          have h1' : ∑ r ∈ pairs, (MvPolynomial.X r.1 : MvPolynomial (Fin k) ℚ) =
              ∑ j : Fin k, (Finset.Ioi j).card • (MvPolynomial.X j : MvPolynomial (Fin k) ℚ) := by
            simp only [pairs, Finset.sum_filter, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const]
            congr 2; ext q; simp [Finset.mem_Ioi]
          have h2' : ∑ r ∈ pairs, (MvPolynomial.X r.2 : MvPolynomial (Fin k) ℚ) =
              ∑ j : Fin k, (Finset.Iio j).card • (MvPolynomial.X j : MvPolynomial (Fin k) ℚ) := by
            simp only [pairs, Finset.sum_filter, Fintype.sum_prod_type]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const]
            congr 2; ext p; simp [Finset.mem_Iio]
          rw [h1', h2', ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← add_nsmul]
          have hcard : (Finset.Ioi j).card + (Finset.Iio j).card = k - 1 := by
            have hdisj : Disjoint (Finset.Ioi j) (Finset.Iio j) := by
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              exact absurd (lt_trans (Finset.mem_Ioi.mp hx1) (Finset.mem_Iio.mp hx2)) (lt_irrefl _)
            rw [← Finset.card_union_of_disjoint hdisj]
            have hunion : Finset.Ioi j ∪ Finset.Iio j = Finset.univ.erase j := by
              ext x
              simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
                Finset.mem_univ, and_true, ne_eq]
              exact ⟨fun h => h.elim (fun h1 => ne_of_gt h1) (fun h2 => ne_of_lt h2),
                fun h => (lt_or_gt_of_ne h).symm⟩
            rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
              Fintype.card_fin]
          rw [hcard, Nat.cast_smul_eq_nsmul]
        rw [hsum_dbl, ← Finset.smul_sum]
        congr 1
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        rw [Nat.cast_sub hk1, Nat.cast_one]
    rw [hcount, smul_smul]
    congr 1
    ring

private lemma psum_one_mul_alternant (k : ℕ) (a : Fin k → ℕ) :
    (∑ j : Fin k, (MvPolynomial.X j : MvPolynomial (Fin k) ℚ)) * alternant k a =
      ∑ r : Fin k, alternant k (Function.update a r (a r + 1)) := by
  have halt : ∀ b : Fin k → ℕ, alternant k b =
      ∑ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ • ∏ i : Fin k, (MvPolynomial.X (σ i) : MvPolynomial (Fin k) ℚ) ^ b i := by
    intro b
    unfold alternant
    rw [← Matrix.det_transpose, Matrix.det_apply]
    rfl
  rw [halt a]
  simp_rw [halt]
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_smul_comm, ← Finset.smul_sum]
  congr 1
  rw [← Fintype.sum_equiv σ _ _ (fun _ => rfl), Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun i => (MvPolynomial.X (σ i)) ^ a i)
    (Finset.mem_univ r)]
  symm
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i => (MvPolynomial.X (σ i)) ^ Function.update a r (a r + 1) i) (Finset.mem_univ r)]
  symm
  rw [← mul_assoc]
  congr 1
  · simp [Function.update_self, pow_succ']
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

private lemma alternant_update_eq_zero_of_not_antitone {k : ℕ} {lam : Fin k → ℕ}
    (hanti : ∀ i j : Fin k, i ≤ j → lam j ≤ lam i) (r : Fin k)
    (hnot : ¬ ∀ i j : Fin k, i ≤ j → addBox lam r j ≤ addBox lam r i) :
    alternant k (Function.update (fun i => lam i + rho k i) r (lam r + rho k r + 1)) = 0 := by
  push Not at hnot
  rcases hnot with ⟨i, j, hij, hlt⟩
  have hjr : j = r := by
    by_contra hne
    have h1 : addBox lam r j = lam j := Function.update_of_ne hne _ _
    have h2 : lam i ≤ addBox lam r i := by
      by_cases hi : i = r
      · subst hi; simp [addBox]
      · simp [addBox, hi]
    have h3 : lam j ≤ lam i := hanti i j hij
    omega
  subst j
  have hir : i ≠ r := by
    intro h; subst h; exact lt_irrefl _ hlt
  have hlt_ir : i < r := lt_of_le_of_ne hij hir
  have hrpos : 0 < r.1 := by omega
  let rPrev : Fin k := ⟨r.1 - 1, by omega⟩
  have hi_le_prev : i ≤ rPrev := by
    simp only [Fin.le_def, rPrev]
    omega
  have hprev_le_r : rPrev ≤ r := by
    simp only [Fin.le_def, rPrev]
    omega
  have hlam_eq : lam rPrev = lam r := by
    have h1 : lam r ≤ lam rPrev := hanti rPrev r hprev_le_r
    have h2 : lam rPrev ≤ lam i := hanti i rPrev hi_le_prev
    have h3 : addBox lam r i = lam i := Function.update_of_ne hir _ _
    have h4 : addBox lam r r = lam r + 1 := Function.update_self r _ _
    omega
  have hne_rows : rPrev ≠ r := by
    intro h
    have := congr_arg Fin.val h
    simp only [rPrev] at this
    omega
  unfold alternant
  apply Matrix.det_zero_of_row_eq hne_rows
  funext c
  simp only [Matrix.of_apply, Function.update_self, Function.update_of_ne hne_rows]
  congr 1
  have hrlt : r.1 < k := r.2
  simp only [rho, rPrev, hlam_eq]
  omega

private lemma chernChar_grothendieck_components {k n : ℕ} (_hkn : k ≤ n)
    {lam : Fin k → ℕ} (hlam : IsBoxPartition k n lam) :
    let d₀ := k * (n - k) + 2
    let P := chernCharSym k d₀ (grothendieckPoly k lam)
    (∀ c < partSize lam, MvPolynomial.homogeneousComponent c P.1 = 0) ∧
    MvPolynomial.homogeneousComponent (partSize lam) P.1 = (schurPoly k lam).1 ∧
    MvPolynomial.homogeneousComponent (partSize lam + 1) P.1 =
      ∑ r : Fin k,
        if ∀ i j : Fin k, i ≤ j → addBox lam r j ≤ addBox lam r i then
          (-(((lam r : ℚ) + (r.1 : ℚ)) / 2)) • (schurPoly k (addBox lam r)).1
        else 0 := by
  intro d₀ P
  have hd₀ : 2 ≤ d₀ := by omega
  let a : Fin k → ℕ := fun i => lam i + rho k i
  let D : ℕ := ∑ i : Fin k, rho k i
  let s : ℕ := partSize lam
  have hsum_a : ∑ i : Fin k, a i = s + D := by
    simp only [a, s, D, partSize, Finset.sum_add_distrib]
  let B : Matrix (Fin k) (Fin k) (MvPolynomial (Fin k) ℚ) :=
    Matrix.of fun i j => fPoly k d₀ j ^ a i * (1 - fPoly k d₀ j) ^ i.1
  have hmaster : uProd k d₀ * P.1 * vander k = Matrix.det B := by
    have hg := congr_arg (chernCharPoly k d₀) (grothendieckPoly_mul_vander k lam)
    rw [map_mul, chernCharPoly_vander] at hg
    have hdet : chernCharPoly k d₀ (Matrix.det (Matrix.of fun i j : Fin k =>
        (MvPolynomial.X j : MvPolynomial (Fin k) ℚ) ^ (lam i + rho k i) *
          (1 - MvPolynomial.X j) ^ i.1)) = Matrix.det B := by
      rw [AlgHom.map_det]
      congr 1
      refine Matrix.ext fun i j => ?_
      simp [B, a, chernCharPoly_eq_aeval, map_mul, map_pow, map_sub, map_one]
    rw [hdet] at hg
    change uProd k d₀ * chernCharPoly k d₀ (grothendieckPoly k lam).1 * vander k = Matrix.det B
    calc uProd k d₀ * chernCharPoly k d₀ (grothendieckPoly k lam).1 * vander k
        = chernCharPoly k d₀ (grothendieckPoly k lam).1 * (vander k * uProd k d₀) := by ring
      _ = Matrix.det B := hg
  have hB_van : ∀ m < s + D, MvPolynomial.homogeneousComponent m (Matrix.det B) = 0 := by
    intro m hm
    rw [← Matrix.det_transpose, Matrix.det_apply, map_sum]
    apply Finset.sum_eq_zero
    intro σ _
    rw [Units.smul_def, zsmul_eq_mul, show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k) ℚ) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℚ) by simp, ← smul_eq_C_mul, map_smul]
    simp only [Matrix.transpose_apply]
    have hterm := (homogeneousComponent_prod_of_vanish Finset.univ
      (fun i => B i (σ i)) a (fun i _ => (homogeneousComponent_entry hd₀ (σ i) (a i) i.1).1)).1
      m (hsum_a.symm ▸ hm)
    rw [hterm, smul_zero]
  have hB_lead : MvPolynomial.homogeneousComponent (s + D) (Matrix.det B) =
      (schurPoly k lam).1 * vander k := by
    rw [schurPoly_mul_vander, ← Matrix.det_transpose, Matrix.det_apply, map_sum]
    unfold alternant
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, Units.smul_def, zsmul_eq_mul]
    rw [show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k) ℚ) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℚ) by simp, ← smul_eq_C_mul, ← smul_eq_C_mul,
      map_smul]
    congr 1
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [← hsum_a, (homogeneousComponent_prod_of_vanish Finset.univ
      (fun i => B i (σ i)) a (fun i _ => (homogeneousComponent_entry hd₀ (σ i) (a i) i.1).1)).2.1]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (homogeneousComponent_entry hd₀ (σ i) (a i) i.1).2.1
  have hB_next : MvPolynomial.homogeneousComponent (s + D + 1) (Matrix.det B) =
      ∑ r : Fin k, (-((a r : ℚ) / 2 + (r.1 : ℚ))) •
        alternant k (Function.update a r (a r + 1)) := by
    rw [← Matrix.det_transpose, Matrix.det_apply, map_sum]
    have hstep : ∀ σ : Equiv.Perm (Fin k),
        MvPolynomial.homogeneousComponent (s + D + 1) (Equiv.Perm.sign σ • ∏ i, Bᵀ (σ i) i) =
          ∑ r : Fin k, (-((a r : ℚ) / 2 + (r.1 : ℚ))) •
            ((Equiv.Perm.sign σ : ℚ) •
              ∏ i : Fin k, (MvPolynomial.X (σ i) : MvPolynomial (Fin k) ℚ) ^
                (Function.update a r (a r + 1) i)) := by
      intro σ
      rw [Units.smul_def, zsmul_eq_mul, show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k) ℚ) =
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℚ) by simp, ← smul_eq_C_mul, map_smul]
      simp only [Matrix.transpose_apply]
      rw [← hsum_a, (homogeneousComponent_prod_of_vanish Finset.univ
        (fun i => B i (σ i)) a (fun i _ => (homogeneousComponent_entry hd₀ (σ i) (a i) i.1).1)).2.2]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), if_pos rfl]
      have hBr : MvPolynomial.homogeneousComponent (a r + 1) (B r (σ r)) =
          (-((a r : ℚ) / 2 + (r.1 : ℚ))) •
            (MvPolynomial.X (σ r) : MvPolynomial (Fin k) ℚ) ^ (a r + 1) :=
        (homogeneousComponent_entry hd₀ (σ r) (a r) r.1).2.2
      rw [hBr]
      have hrest :
          ∏ i ∈ Finset.univ.erase r,
            (if i = r then MvPolynomial.homogeneousComponent (a i + 1) (B i (σ i))
            else MvPolynomial.homogeneousComponent (a i) (B i (σ i))) =
          ∏ i ∈ Finset.univ.erase r,
            (MvPolynomial.X (σ i) : MvPolynomial (Fin k) ℚ) ^
              (Function.update a r (a r + 1) i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ r := (Finset.mem_erase.mp hi).1
        rw [if_neg hne, Function.update_of_ne hne]
        exact (homogeneousComponent_entry hd₀ (σ i) (a i) i.1).2.1
      rw [hrest, smul_mul_assoc, smul_comm, ← Finset.mul_prod_erase Finset.univ
        (fun i => (MvPolynomial.X (σ i) : MvPolynomial (Fin k) ℚ) ^
          (Function.update a r (a r + 1) i)) (Finset.mem_univ r), Function.update_self]
    rw [Finset.sum_congr rfl fun σ _ => hstep σ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    unfold alternant
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, Algebra.smul_def]
  have hQ_eq : ∀ c, MvPolynomial.homogeneousComponent (c + D) (uProd k d₀ * P.1 * vander k) =
      MvPolynomial.homogeneousComponent c (uProd k d₀ * P.1) * vander k := by
    intro c
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases he : e.degree = c + D
    · rw [if_pos he, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun uv huv => ?_
      rcases uv with ⟨u, v⟩
      have hadd : u + v = e := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hv : v ∈ (vander k).support
      · have hv_deg : v.degree = D := isHomogeneous_degree (isHomogeneous_vander k) hv
        have hu_deg : u.degree = c := by
          have := congr_arg Finsupp.degree hadd
          rw [finsupp_degree_add, hv_deg, he] at this
          omega
        rw [if_pos hu_deg]
      · rw [MvPolynomial.notMem_support_iff.mp hv]; simp
    · rw [if_neg he]
      symm
      rw [MvPolynomial.coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨u, v⟩ huv
      have hadd : u + v = e := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hv : v ∈ (vander k).support
      · have hv_deg : v.degree = D := isHomogeneous_degree (isHomogeneous_vander k) hv
        have hne : u.degree ≠ c := by
          intro h
          apply he
          rw [← hadd, finsupp_degree_add, h, hv_deg]
        rw [if_neg hne, zero_mul]
      · rw [MvPolynomial.notMem_support_iff.mp hv, mul_zero]
  have hUP_van : ∀ c < s, MvPolynomial.homogeneousComponent c (uProd k d₀ * P.1) = 0 := by
    intro c hc
    apply mul_right_cancel₀ (vander_ne_zero k)
    rw [zero_mul, ← hQ_eq c, hmaster]
    exact hB_van (c + D) (by omega)
  have hP_van : ∀ c < s, MvPolynomial.homogeneousComponent c P.1 = 0 := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih =>
        intro hc
        have h0 := hUP_van c hc
        have hu0 := (homogeneousComponent_uProd (k := k) hd₀).1
        -- Lower components of `P` vanish, so degree-`c` part of `uProd * P` is `1 * P_c`.
        have hmul_c : MvPolynomial.homogeneousComponent c (uProd k d₀ * P.1) =
            MvPolynomial.homogeneousComponent c P.1 := by
          have hm := (homogeneousComponent_mul_of_vanish
            (p := uProd k d₀) (q := P.1) (d := 0) (e := c)
            (fun m hm => by simp at hm) (fun m hm => ih m hm (lt_trans hm hc))).2.1
          simpa [hu0] using hm
        rwa [hmul_c] at h0
  obtain ⟨_, hUP_s, hUP_s1⟩ := homogeneousComponent_mul_of_vanish
    (p := uProd k d₀) (q := P.1) (d := 0) (e := s)
    (fun m hm => by simp at hm) hP_van
  simp only [zero_add, (homogeneousComponent_uProd (k := k) hd₀).1, one_mul,
    (homogeneousComponent_uProd (k := k) hd₀).2] at hUP_s hUP_s1
  have hP_s : MvPolynomial.homogeneousComponent s P.1 = (schurPoly k lam).1 := by
    apply mul_right_cancel₀ (vander_ne_zero k)
    rw [← hUP_s, ← hQ_eq s, hmaster, hB_lead]
  have hP_s1 : MvPolynomial.homogeneousComponent (s + 1) P.1 =
      ∑ r : Fin k,
        if ∀ i j : Fin k, i ≤ j → addBox lam r j ≤ addBox lam r i then
          (-(((lam r : ℚ) + (r.1 : ℚ)) / 2)) • (schurPoly k (addBox lam r)).1
        else 0 := by
    apply mul_right_cancel₀ (vander_ne_zero k)
    have hlhs :
        MvPolynomial.homogeneousComponent (s + 1) (uProd k d₀ * P.1) * vander k =
          MvPolynomial.homogeneousComponent (s + 1) P.1 * vander k +
            (-(((k : ℚ) - 1) / 2)) •
              ((∑ j : Fin k, (MvPolynomial.X j : MvPolynomial (Fin k) ℚ)) * alternant k a) := by
      rw [hUP_s1, hP_s, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, schurPoly_mul_vander,
        add_comm]
    have heq_s1 : MvPolynomial.homogeneousComponent (s + 1) (uProd k d₀ * P.1) * vander k =
        MvPolynomial.homogeneousComponent (s + D + 1) (Matrix.det B) := by
      have : s + 1 + D = s + D + 1 := by omega
      rw [← hQ_eq (s + 1), this, hmaster]
    rw [heq_s1, hB_next, psum_one_mul_alternant] at hlhs
    have hsolve : MvPolynomial.homogeneousComponent (s + 1) P.1 * vander k =
        ∑ r : Fin k, (-(((lam r : ℚ) + (r.1 : ℚ)) / 2)) •
          alternant k (Function.update a r (a r + 1)) := by
      have hmove : MvPolynomial.homogeneousComponent (s + 1) P.1 * vander k =
          (∑ r : Fin k, (-((a r : ℚ) / 2 + (r.1 : ℚ))) •
            alternant k (Function.update a r (a r + 1))) -
          (-(((k : ℚ) - 1) / 2)) •
            (∑ r : Fin k, alternant k (Function.update a r (a r + 1))) := by
        rw [hlhs]; ring
      rw [hmove, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← sub_smul]
      congr 1
      have har : (a r : ℚ) = (lam r : ℚ) + ((k : ℚ) - 1 - (r.1 : ℚ)) := by
        have hk1 : r.1 + 1 ≤ k := r.2
        simp only [a, rho]
        have h1 : k - 1 - r.1 + r.1 + 1 = k := by omega
        have h2 : ((k - 1 - r.1 : ℕ) : ℚ) + (r.1 : ℚ) + 1 = (k : ℚ) := by exact_mod_cast h1
        push_cast
        linarith
      rw [har]
      ring
    rw [hsolve, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hanti
    · rw [smul_mul_assoc, schurPoly_mul_vander]
      congr 2
      ext i
      by_cases hir : i = r
      · subst hir; simp [addBox, a]; omega
      · simp [addBox, a, hir]
    · rw [alternant_update_eq_zero_of_not_antitone hlam.1 r hanti, smul_zero, zero_mul]
  exact ⟨hP_van, hP_s, hP_s1⟩

private theorem main_proof :
    ∀ (k n : ℕ), k ≤ n →
      (LinearIndependent ℚ
        (fun lam : {lam : Fin k → ℕ // IsBoxPartition k n lam} =>
          schubertClass k n lam.1) ∧
      Submodule.span ℚ
        (Set.range fun lam : {lam : Fin k → ℕ // IsBoxPartition k n lam} =>
          schubertClass k n lam.1) = ⊤) ∧
      ∃ ch : K0Ring k n ≃ₐ[ℚ] ChowRing k n,
        (∀ d, k * (n - k) ≤ d → ∀ (p q : SymPoly k),
          q.1 = chernCharPoly k d p.1 →
            ch (Ideal.Quotient.mk (grassmannIdeal k n) p) =
              Ideal.Quotient.mk (grassmannIdeal k n) q) ∧
        (∀ ch' : K0Ring k n ≃ₐ[ℚ] ChowRing k n,
          (∀ d, k * (n - k) ≤ d → ∀ (p q : SymPoly k),
            q.1 = chernCharPoly k d p.1 →
              ch' (Ideal.Quotient.mk (grassmannIdeal k n) p) =
                Ideal.Quotient.mk (grassmannIdeal k n) q) →
          ch' = ch) ∧
        ∀ (lam : Fin k → ℕ), IsBoxPartition k n lam →
          ∃ α : ℕ → ChowRing k n,
            (∀ c, α c ∈ chowDegree k n c) ∧
            (∀ c, k * (n - k) < c → α c = 0) ∧
            ch (schubertStructureSheaf k n lam) =
              ∑ c ∈ Finset.range (k * (n - k) + 1), α c ∧
            (∀ β : ℕ → ChowRing k n,
              (∀ c, β c ∈ chowDegree k n c) →
              (∀ c, k * (n - k) < c → β c = 0) →
              ch (schubertStructureSheaf k n lam) =
                ∑ c ∈ Finset.range (k * (n - k) + 1), β c →
              β = α) ∧
            (∀ c < partSize lam, α c = 0) ∧
            α (partSize lam) = schubertClass k n lam ∧
            α (partSize lam + 1) =
              ∑ i : Fin k,
                if IsBoxPartition k n (addBox lam i) then
                  (-(((lam i : ℚ) + (i.1 : ℚ)) / 2)) • schubertClass k n (addBox lam i)
                else 0 := by
  intro k n hkn
  refine ⟨⟨schubertClass_linearIndependent hkn, schubertClass_span_eq_top hkn⟩, ?_⟩
  let ch : K0Ring k n ≃ₐ[ℚ] ChowRing k n :=
    AlgEquiv.ofBijective (chernCharAlgHom k n hkn) (chernCharAlgHom_bijective k n hkn)
  have hch_spec : ∀ d, k * (n - k) ≤ d → ∀ (p q : SymPoly k),
      q.1 = chernCharPoly k d p.1 →
        ch (Ideal.Quotient.mk (grassmannIdeal k n) p) =
          Ideal.Quotient.mk (grassmannIdeal k n) q := by
    intro d hd p q hq
    have hqp : q = chernCharSym k d p := Subtype.ext hq
    rw [hqp]
    exact chernCharAlgHom_mk k n hkn d hd p
  refine ⟨ch, hch_spec, ?_, ?_⟩
  · intro ch' hch'
    apply AlgEquiv.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hch' (k * (n - k)) le_rfl p (chernCharSym k (k * (n - k)) p) rfl,
      hch_spec (k * (n - k)) le_rfl p (chernCharSym k (k * (n - k)) p) rfl]
  · intro lam hlam
    let d₀ := k * (n - k) + 2
    let P := chernCharSym k d₀ (grothendieckPoly k lam)
    let α : ℕ → ChowRing k n := fun c =>
      Ideal.Quotient.mk (grassmannIdeal k n)
        ⟨MvPolynomial.homogeneousComponent c P.1, homogeneousComponent_isSymmetric P.2 c⟩
    have hα_mem : ∀ c, α c ∈ chowDegree k n c := fun c =>
      ⟨_, MvPolynomial.homogeneousComponent_isHomogeneous c P.1, rfl⟩
    have hα_zero : ∀ c, k * (n - k) < c → α c = 0 := fun c hc =>
      (Ideal.Quotient.eq_zero_iff_mem).mpr
        (isHomogeneous_mem_grassmannIdeal_of_gt hkn hc
          (MvPolynomial.homogeneousComponent_isHomogeneous c P.1))
    have hsum_α : ch (schubertStructureSheaf k n lam) =
        ∑ c ∈ Finset.range (k * (n - k) + 1), α c := by
      rw [schubertStructureSheaf, hch_spec d₀ (by omega) _ P rfl]
      have hP_sum : P = ∑ c ∈ Finset.range (P.1.totalDegree + 1),
          (⟨MvPolynomial.homogeneousComponent c P.1,
            homogeneousComponent_isSymmetric P.2 c⟩ : SymPoly k) := by
        apply Subtype.ext; rw [coe_sym_sum]
        exact (MvPolynomial.sum_homogeneousComponent P.1).symm
      have hmk1 : Ideal.Quotient.mk (grassmannIdeal k n) P =
          ∑ c ∈ Finset.range (P.1.totalDegree + 1), α c := by
        conv_lhs => rw [hP_sum]
        rw [map_sum]
      rw [hmk1]
      have hmax : ∑ c ∈ Finset.range (P.1.totalDegree + 1), α c =
          ∑ c ∈ Finset.range (max (P.1.totalDegree + 1) (k * (n - k) + 1)), α c := by
        refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun c _ hnot => ?_
        have hz : MvPolynomial.homogeneousComponent c P.1 = 0 := by
          ext e
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
          split_ifs with hdeg
          · by_contra hne
            have hle : e.degree ≤ _ :=
              MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
            simp only [Finset.mem_range, not_lt] at hnot
            omega
          · rfl
        have : (⟨MvPolynomial.homogeneousComponent c P.1,
            homogeneousComponent_isSymmetric P.2 c⟩ : SymPoly k) = 0 := Subtype.ext hz
        simp [α, this]
      rw [hmax]
      symm
      refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun c _ hnot => ?_
      simp only [Finset.mem_range, not_lt] at hnot
      exact hα_zero c (by omega)
    obtain ⟨hvan, hlead, hnext⟩ := chernChar_grothendieck_components hkn hlam
    refine ⟨α, hα_mem, hα_zero, hsum_α, ?_, ?_, ?_, ?_⟩
    · intro β hβ_mem hβ_zero hβ_sum
      exact chowDegree_decomp_unique hkn hα_mem hα_zero hβ_mem hβ_zero (hβ_sum.symm.trans hsum_α)
    · intro c hc
      have : (⟨MvPolynomial.homogeneousComponent c P.1,
          homogeneousComponent_isSymmetric P.2 c⟩ : SymPoly k) = 0 := Subtype.ext (hvan c hc)
      simp [α, this]
    · have : (⟨MvPolynomial.homogeneousComponent (partSize lam) P.1,
          homogeneousComponent_isSymmetric P.2 (partSize lam)⟩ : SymPoly k) =
          schurPoly k lam := Subtype.ext hlead
      simp [α, this, schubertClass]
    · have hnext_sym :
          (⟨MvPolynomial.homogeneousComponent (partSize lam + 1) P.1,
            homogeneousComponent_isSymmetric P.2 (partSize lam + 1)⟩ : SymPoly k) =
          ∑ r : Fin k,
            if ∀ i j : Fin k, i ≤ j → addBox lam r j ≤ addBox lam r i then
              (-(((lam r : ℚ) + (r.1 : ℚ)) / 2)) • schurPoly k (addBox lam r)
            else 0 := by
        apply Subtype.ext
        change MvPolynomial.homogeneousComponent (partSize lam + 1) P.1 = _
        rw [hnext, coe_sym_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> simp
      change Ideal.Quotient.mk (grassmannIdeal k n) _ = _
      rw [hnext_sym]
      have hmk_sum :
          Ideal.Quotient.mk (grassmannIdeal k n)
            (∑ r : Fin k,
              if ∀ i j : Fin k, i ≤ j → addBox lam r j ≤ addBox lam r i then
                (-(((lam r : ℚ) + (r.1 : ℚ)) / 2)) • schurPoly k (addBox lam r)
              else 0) =
          ∑ r : Fin k,
            if ∀ i j : Fin k, i ≤ j → addBox lam r j ≤ addBox lam r i then
              (-(((lam r : ℚ) + (r.1 : ℚ)) / 2)) • schubertClass k n (addBox lam r)
            else 0 := by
        change (Ideal.Quotient.mkₐ ℚ (grassmannIdeal k n)) _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs
        · rw [map_smul]; rfl
        · exact map_zero _
      rw [hmk_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hbox : IsBoxPartition k n (addBox lam r)
      · rw [if_pos hbox.1, if_pos hbox]
      · rw [if_neg hbox]
        split_ifs with hanti
        · have hnot : ¬ ∀ i, addBox lam r i ≤ n - k := fun h => hbox ⟨hanti, h⟩
          push Not at hnot
          rcases hnot with ⟨i, hi⟩
          have hkpos : 0 < k := Fin.pos i
          have hmem : schurPoly k (addBox lam r) ∈ grassmannIdeal k n :=
            schurPoly_mem_grassmannIdeal hkpos
              (lt_of_lt_of_le hi (hanti ⟨0, hkpos⟩ i (Nat.zero_le i.1)))
          have hz : schubertClass k n (addBox lam r) = 0 :=
            (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
          rw [hz, smul_zero]
        · rfl

end Proof_mo_195233

theorem OMA.solution : type_of% @OMA.S_mo_195233.main :=
  Proof_mo_195233.main_proof
