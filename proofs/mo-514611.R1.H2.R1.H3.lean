import OMAReductions.R_mo_514611_R1_H2_R1
import Mathlib

-- Proof of mo-514611.R1.H2.R1.H3: small prime degrees p in {2, 3, 5} for f_p(x) = x(x-1)...(x-p+1) + 1.
-- Case p = 2: irreducible quadratic has Galois group of order 2, whose unique non-identity element is a swap.
-- Case p = 3: cubic discriminant is -23 < 0 (not a square in Q), forcing an odd permutation in S_3, hence a swap.
-- Case p = 5: mod-79 factorization (X-26)(X-61)(X-69)(X^2+67X+54) lifts Frobenius via Ideal.Quotient.stabilizerHom_surjective.

namespace OMA_mo_514611_H3

open Polynomial OMA.S_mo_514611 OMA.R_mo_514611_R1

private lemma fin3_even_cases (τ : Equiv.Perm (Fin 3)) (heven : Equiv.Perm.sign τ = 1) :
    τ = 1 ∨ τ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ τ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
  revert τ heven
  decide

private lemma fin3_odd_cases (τ : Equiv.Perm (Fin 3)) (hodd : Equiv.Perm.sign τ = -1) :
    τ = Equiv.swap 0 1 ∨ τ = Equiv.swap 0 2 ∨ τ = Equiv.swap 1 2 := by
  revert τ hodd
  decide

private lemma fin3_even_preserves_disc {R : Type*} [CommRing R]
    (r : Fin 3 → R) (τ : Equiv.Perm (Fin 3)) (heven : Equiv.Perm.sign τ = 1) :
    (r (τ 0) - r (τ 1)) * (r (τ 0) - r (τ 2)) * (r (τ 1) - r (τ 2)) =
      (r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2) := by
  rcases fin3_even_cases τ heven with rfl | rfl | rfl
  · simp
  · let c1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have h0 : c1 0 = 1 := by decide
    have h1 : c1 1 = 2 := by decide
    have h2 : c1 2 = 0 := by decide
    change (r (c1 0) - r (c1 1)) * (r (c1 0) - r (c1 2)) * (r (c1 1) - r (c1 2)) = _
    rw [h0, h1, h2]
    ring
  · let c2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
    have h0 : c2 0 = 2 := by decide
    have h1 : c2 1 = 0 := by decide
    have h2 : c2 2 = 1 := by decide
    change (r (c2 0) - r (c2 1)) * (r (c2 0) - r (c2 2)) * (r (c2 1) - r (c2 2)) = _
    rw [h0, h1, h2]
    ring

private lemma fin3_isSwap_of_sign_neg_one (τ : Equiv.Perm (Fin 3))
    (hodd : Equiv.Perm.sign τ = -1) : τ.IsSwap := by
  rcases fin3_odd_cases τ hodd with rfl | rfl | rfl
  · exact ⟨0, 1, by decide, rfl⟩
  · exact ⟨0, 2, by decide, rfl⟩
  · exact ⟨1, 2, by decide, rfl⟩

private lemma quad79_no_root_zmod (k : Fin 79) :
    (k.val ^ 2 + 67 * k.val + 54) % 79 ≠ 0 := by
  revert k
  decide

private lemma f3_eq : f 3 = X ^ 3 - 3 * X ^ 2 + 2 * X + 1 := by
  unfold f
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, one_mul, C_0, sub_zero, C_1, map_ofNat]
  ring

private lemma f5_int_id :
    ((∏ i ∈ Finset.range 5, (X - C (i : ℤ))) + 1 : ℤ[X]) =
      (X - 26) * (X - 61) * (X - 69) * (X ^ 2 + 67 * X + 54) +
      79 * (X ^ 4 + 36 * X ^ 3 - 4945 * X ^ 2 + 87624 * X + 74803) := by
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, one_mul, C_0, sub_zero, C_1, map_ofNat]
  ring

open scoped Classical Pointwise

private lemma f_monic {p : ℕ} (hp : 0 < p) : (f p).Monic := by
  unfold f
  have hprod : (∏ i ∈ Finset.range p, (X - C (i : ℚ))).Monic :=
    monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hdeg : (∏ i ∈ Finset.range p, (X - C (i : ℚ))).natDegree = p := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]
  apply Monic.add_of_left hprod
  rw [degree_one, degree_eq_natDegree hprod.ne_zero, hdeg]
  exact_mod_cast hp

private lemma isSwap_of_card_eq_two {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 2) {τ : Equiv.Perm α} (hne : τ ≠ 1) : τ.IsSwap := by
  have hex : ∃ x : α, τ x ≠ x := by
    by_contra h
    push Not at h
    exact hne (Equiv.ext h)
  obtain ⟨x, hx⟩ := hex
  refine ⟨x, τ x, hx.symm, ?_⟩
  ext z
  have huniv : ({x, τ x} : Finset α) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hx.symm, hcard]
  have hz : z ∈ ({x, τ x} : Finset α) := huniv ▸ Finset.mem_univ z
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · simp [Equiv.swap_apply_left]
  · rw [Equiv.swap_apply_right]
    have hmem : τ (τ x) ∈ ({x, τ x} : Finset α) := huniv ▸ Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact h1
    · exact (hx (τ.injective h2)).elim

private lemma case_p2 :
    letI : Fact (((f 2).map (algebraMap ℚ (f 2).SplittingField)).Splits) :=
      ⟨SplittingField.splits (f 2)⟩
    ∃ σ : (f 2).Gal, (Gal.galActionHom (f 2) (f 2).SplittingField σ).IsSwap := by
  let P := f 2
  let E := P.SplittingField
  have : Fact ((P.map (algebraMap ℚ E)).Splits) := ⟨SplittingField.splits P⟩
  let ρ := Gal.galActionHom P E
  have hdeg : P.natDegree = 2 := f_degree (by norm_num)
  have hirr : Irreducible P := f_irreducible 2 Nat.prime_two
  have hcard : Fintype.card (P.rootSet E) = 2 :=
    (card_rootSet_eq_natDegree hirr.separable (SplittingField.splits P)).trans hdeg
  have hdvd : 2 ∣ Nat.card P.Gal := by
    rw [← hdeg]
    exact Gal.prime_degree_dvd_card hirr (hdeg ▸ Nat.prime_two)
  have hpos : 0 < Nat.card P.Gal := Nat.card_pos
  have hgt : 1 < Nat.card P.Gal := by
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  have hne_sub : ∃ σ : P.Gal, σ ≠ 1 := by
    by_contra hall
    push Not at hall
    have hsub : Subsingleton P.Gal := ⟨fun a b => by rw [hall a, hall b]⟩
    let : Fintype P.Gal := Fintype.ofFinite P.Gal
    have hle1 : Fintype.card P.Gal ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    rw [Nat.card_eq_fintype_card] at hgt
    omega
  obtain ⟨σ, hσ⟩ := hne_sub
  refine ⟨σ, isSwap_of_card_eq_two hcard ?_⟩
  intro h1
  exact hσ (Gal.galActionHom_injective P E (h1.trans (map_one ρ).symm))

private lemma map_eq_prod_rootSet {P : ℚ[X]} (hmon : P.Monic) (hsep : P.Separable) :
    P.map (algebraMap ℚ P.SplittingField) =
      ∏ r : P.rootSet P.SplittingField, (X - C r.val) := by
  let E := P.SplittingField
  have hmonE : (P.map (algebraMap ℚ E)).Monic := hmon.map (algebraMap ℚ E)
  have hspl : (P.map (algebraMap ℚ E)).Splits := SplittingField.splits P
  have hprod := hspl.eq_prod_roots_of_monic hmonE
  have hnodup : (P.map (algebraMap ℚ E)).roots.Nodup := nodup_roots hsep.map
  have htoFinset : (P.map (algebraMap ℚ E)).roots = (P.map (algebraMap ℚ E)).roots.toFinset.val :=
    (Multiset.dedup_eq_self.mpr hnodup).symm.trans (Multiset.toFinset_val _).symm
  rw [hprod, htoFinset, ← Finset.prod_eq_multiset_prod]
  refine Finset.prod_bij (fun a ha => ⟨a, ?_⟩) ?_ ?_ ?_ ?_
  · rw [mem_rootSet_of_ne hmon.ne_zero]
    have ha' := (mem_roots hmonE.ne_zero).mp (Multiset.mem_toFinset.mp ha)
    rw [aeval_def, eval₂_eq_eval_map]
    exact ha'
  · intro a _; exact Finset.mem_univ _
  · intro a _ b _ hab; exact congrArg Subtype.val hab
  · intro r _
    refine ⟨r.val, Multiset.mem_toFinset.mpr ((mem_roots hmonE.ne_zero).mpr ?_), rfl⟩
    have hr := (mem_rootSet_of_ne hmon.ne_zero).mp r.property
    rw [aeval_def, eval₂_eq_eval_map] at hr
    exact hr
  · intro a _; rfl

private lemma cubic_vieta {K : Type*} [Field K] {r0 r1 r2 : K}
    (heq : (X - C r0) * (X - C r1) * (X - C r2) =
      X ^ 3 - 3 * X ^ 2 + 2 * X + 1) :
    r0 + r1 + r2 = 3 ∧ r0 * r1 + r1 * r2 + r2 * r0 = 2 ∧ r0 * r1 * r2 = -1 := by
  have hexp : (X - C r0) * (X - C r1) * (X - C r2) =
      X ^ 3 - C (r0 + r1 + r2) * X ^ 2 +
      C (r0 * r1 + r1 * r2 + r2 * r0) * X - C (r0 * r1 * r2) := by
    simp only [map_add, map_mul]
    ring
  have h' : X ^ 3 - C (r0 + r1 + r2) * X ^ 2 +
      C (r0 * r1 + r1 * r2 + r2 * r0) * X - C (r0 * r1 * r2) =
      X ^ 3 - C (3 : K) * X ^ 2 + C (2 : K) * X + 1 := by
    rw [← hexp, heq, map_ofNat, map_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · have hc := congrArg (fun q => q.coeff 2) h'
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_one] at hc
    norm_num at hc
    linear_combination -hc
  · have hc := congrArg (fun q => q.coeff 1) h'
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_one] at hc
    norm_num at hc
    linear_combination hc
  · have hc := congrArg (fun q => q.coeff 0) h'
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_one] at hc
    norm_num at hc
    linear_combination -hc

private lemma case_p3 :
    letI : Fact (((f 3).map (algebraMap ℚ (f 3).SplittingField)).Splits) :=
      ⟨SplittingField.splits (f 3)⟩
    ∃ σ : (f 3).Gal, (Gal.galActionHom (f 3) (f 3).SplittingField σ).IsSwap := by
  let P := f 3
  let E := P.SplittingField
  have : Fact ((P.map (algebraMap ℚ E)).Splits) := ⟨SplittingField.splits P⟩
  have : IsSplittingField ℚ E P := Polynomial.IsSplittingField.splittingField P
  have : Normal ℚ E := Normal.of_isSplittingField P
  have : IsGalois ℚ E := IsGalois.mk
  let ρ := Gal.galActionHom P E
  have hdeg : P.natDegree = 3 := f_degree (by norm_num)
  have hirr : Irreducible P := f_irreducible 3 Nat.prime_three
  have hmon : P.Monic := f_monic (by norm_num)
  have hcard : Fintype.card (P.rootSet E) = 3 :=
    (card_rootSet_eq_natDegree hirr.separable (SplittingField.splits P)).trans hdeg
  let e : Fin 3 ≃ P.rootSet E := (Fintype.equivFinOfCardEq hcard).symm
  let r : Fin 3 → E := fun i => (e i).val
  have hP_map : P.map (algebraMap ℚ E) = (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) := by
    rw [map_eq_prod_rootSet hmon hirr.separable]
    rw [← Equiv.prod_comp e (fun x : P.rootSet E => X - C x.val)]
    simp only [Fin.prod_univ_three, r, mul_assoc]
  have hP_std : P.map (algebraMap ℚ E) = X ^ 3 - 3 * X ^ 2 + 2 * X + 1 := by
    have hm := congrArg (Polynomial.mapRingHom (algebraMap ℚ E)) f3_eq
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      Polynomial.coe_mapRingHom, Polynomial.map_X] at hm
    exact hm
  obtain ⟨hs1, hs2, hs3⟩ := cubic_vieta (hP_map.symm.trans hP_std)
  let δ : E := (r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2)
  have hδ2 : δ ^ 2 = -23 := by
    have hid : ((r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2)) ^ 2 =
        (r 0 + r 1 + r 2) ^ 2 * (r 0 * r 1 + r 1 * r 2 + r 2 * r 0) ^ 2 -
        4 * (r 0 * r 1 + r 1 * r 2 + r 2 * r 0) ^ 3 -
        4 * (r 0 + r 1 + r 2) ^ 3 * (r 0 * r 1 * r 2) -
        27 * (r 0 * r 1 * r 2) ^ 2 +
        18 * (r 0 + r 1 + r 2) * (r 0 * r 1 + r 1 * r 2 + r 2 * r 0) * (r 0 * r 1 * r 2) := by ring
    dsimp only [δ]
    rw [hid, hs1, hs2, hs3]
    norm_num
  have hex_odd : ∃ σ : P.Gal, Equiv.Perm.sign (ρ σ) = -1 := by
    by_contra hno
    have hall : ∀ σ : P.Gal, Equiv.Perm.sign (ρ σ) = 1 := by
      intro σ
      rcases Int.units_eq_one_or (Equiv.Perm.sign (ρ σ)) with h1 | hm1
      · exact h1
      · exact (hno ⟨σ, hm1⟩).elim
    have hfix : ∀ ϕ : E ≃ₐ[ℚ] E, ϕ δ = δ := by
      intro ϕ
      let σ : P.Gal := Gal.restrict P E ϕ
      let τ : Equiv.Perm (Fin 3) := e.symm.permCongr (ρ σ)
      have hsign : Equiv.Perm.sign τ = 1 := by
        rw [show τ = e.symm.permCongr (ρ σ) from rfl, Equiv.Perm.sign_permCongr, hall σ]
      have hact : ∀ i : Fin 3, ϕ (r i) = r (τ i) := by
        intro i
        have h1 : (ρ σ (e i)).val = ϕ (e i).val := Gal.galActionHom_restrict P E ϕ (e i)
        have h2 : e (τ i) = ρ σ (e i) := by simp [τ, Equiv.permCongr_apply]
        dsimp only [r]
        rw [h2, h1]
      dsimp only [δ]
      rw [map_mul, map_mul, map_sub, map_sub, map_sub, hact 0, hact 1, hact 2]
      exact fin3_even_preserves_disc r τ hsign
    have hmem : δ ∈ IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[ℚ] E)) := by
      intro ⟨σ, _⟩
      exact hfix σ
    rw [IsGalois.fixedField_top] at hmem
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
    have hq2 : (algebraMap ℚ E) (q ^ 2) = (algebraMap ℚ E) (-23) := by
      rw [map_pow, hq, hδ2, map_neg, map_ofNat]
    have hq2' : q ^ 2 = -23 := (algebraMap ℚ E).injective hq2
    nlinarith [sq_nonneg q]
  obtain ⟨σ, hσ⟩ := hex_odd
  refine ⟨σ, ?_⟩
  let τ : Equiv.Perm (Fin 3) := e.symm.permCongr (ρ σ)
  have hτ_odd : Equiv.Perm.sign τ = -1 := by
    rw [show τ = e.symm.permCongr (ρ σ) from rfl, Equiv.Perm.sign_permCongr, hσ]
  obtain ⟨i, j, hij, hswap⟩ := fin3_isSwap_of_sign_neg_one τ hτ_odd
  refine ⟨e i, e j, e.injective.ne hij, ?_⟩
  ext x
  have hx : ρ σ x = e (τ (e.symm x)) := by
    simp [τ, Equiv.permCongr_apply]
  rw [hx, hswap]
  simp only [Equiv.swap_apply_def]
  by_cases h1 : x = e i
  · subst h1; simp
  · by_cases h2 : x = e j
    · subst h2; simp [hij.symm]
    · have h1' : e.symm x ≠ i := fun h => h1 (by rw [← h, Equiv.apply_symm_apply])
      have h2' : e.symm x ≠ j := fun h => h2 (by rw [← h, Equiv.apply_symm_apply])
      simp [h1, h2, h1', h2']

private lemma case_p5 :
    letI : Fact (((f 5).map (algebraMap ℚ (f 5).SplittingField)).Splits) :=
      ⟨SplittingField.splits (f 5)⟩
    ∃ σ : (f 5).Gal, (Gal.galActionHom (f 5) (f 5).SplittingField σ).IsSwap := by
  let P := f 5
  let E := P.SplittingField
  have : Fact ((P.map (algebraMap ℚ E)).Splits) := ⟨SplittingField.splits P⟩
  have : IsSplittingField ℚ E P := Polynomial.IsSplittingField.splittingField P
  have : Normal ℚ E := Normal.of_isSplittingField P
  have : IsGalois ℚ E := IsGalois.mk
  have : NumberField E := ⟨⟩
  let ρ := Gal.galActionHom P E
  have hdeg : P.natDegree = 5 := f_degree (by norm_num)
  have hirr : Irreducible P := f_irreducible 5 (by norm_num)
  have hmon : P.Monic := f_monic (by norm_num)
  have hcard : Fintype.card (P.rootSet E) = 5 :=
    (card_rootSet_eq_natDegree hirr.separable (SplittingField.splits P)).trans hdeg
  let B := NumberField.RingOfIntegers E
  have : IsDedekindDomain B := inferInstance
  have : Module.Finite ℤ B := inferInstance
  have : IsFractionRing B E := inferInstance
  let : MulSemiringAction (E ≃ₐ[ℚ] E) B := IsIntegralClosure.MulSemiringAction ℤ ℚ E B
  have : IsGaloisGroup (E ≃ₐ[ℚ] E) ℤ B := IsGaloisGroup.of_isFractionRing _ _ _ ℚ E
  let p79 : Ideal ℤ := Ideal.span {(79 : ℤ)}
  have hp79_prime : Prime (79 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hp79_max : p79.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp79_prime.irreducible
  have hker : RingHom.ker (algebraMap ℤ B) ≤ p79 := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have hx0 : x = 0 := (FaithfulSMul.algebraMap_injective ℤ B) (hx.trans (map_zero _).symm)
    rw [hx0]
    exact Ideal.zero_mem p79
  obtain ⟨Q, hQ_max, hQ_comap⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral p79 hker
  have : Q.IsMaximal := hQ_max
  have : Q.IsPrime := hQ_max.isPrime
  have : Q.LiesOver p79 := ⟨hQ_comap.symm⟩
  let : Field (ℤ ⧸ p79) := Ideal.Quotient.field p79
  let : Field (B ⧸ Q) := Ideal.Quotient.field Q
  let eZ : (ℤ ⧸ p79) ≃+* ZMod 79 := Int.quotientSpanNatEquivZMod 79
  have : Fact (Nat.Prime 79) := ⟨by norm_num⟩
  have : Finite (ℤ ⧸ p79) := Finite.of_equiv (ZMod 79) eZ.symm.toEquiv
  have : CharP (ℤ ⧸ p79) 79 := charP_of_injective_ringHom (f := eZ.symm.toRingHom) eZ.symm.injective 79
  have : CharP (B ⧸ Q) 79 :=
    charP_of_injective_algebraMap (algebraMap (ℤ ⧸ p79) (B ⧸ Q)).injective 79
  have : Module.Finite (ℤ ⧸ p79) (B ⧸ Q) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Finite (B ⧸ Q) := Module.finite_of_finite (ℤ ⧸ p79)
  have hfrob_base : ∀ a : ℤ ⧸ p79, a ^ 79 = a := by
    intro a
    apply eZ.injective
    rw [map_pow]
    simpa only [ZMod.card] using FiniteField.pow_card (eZ a)
  let frobHom : (B ⧸ Q) →ₐ[ℤ ⧸ p79] (B ⧸ Q) :=
    { toRingHom := frobenius (B ⧸ Q) 79
      commutes' := fun a => by
        change (algebraMap (ℤ ⧸ p79) (B ⧸ Q) a) ^ 79 = algebraMap (ℤ ⧸ p79) (B ⧸ Q) a
        rw [← map_pow, hfrob_base a] }
  let frobEquiv : (B ⧸ Q) ≃ₐ[ℤ ⧸ p79] (B ⧸ Q) :=
    AlgEquiv.ofBijective frobHom (Finite.injective_iff_bijective.mp frobHom.toRingHom.injective)
  obtain ⟨σ_stab, hσ_stab⟩ := Ideal.Quotient.stabilizerHom_surjective (E ≃ₐ[ℚ] E) p79 Q frobEquiv
  let ϕ : E ≃ₐ[ℚ] E := σ_stab.val
  let σ : P.Gal := Gal.restrict P E ϕ
  let Fint : ℤ[X] := (∏ i ∈ Finset.range 5, (X - C (i : ℤ))) + 1
  have hFint_monic : Fint.Monic := by
    dsimp only [Fint]
    have hprod : (∏ i ∈ Finset.range 5, (X - C (i : ℤ))).Monic :=
      monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
    have hdeg' : (∏ i ∈ Finset.range 5, (X - C (i : ℤ))).natDegree = 5 := by
      rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]
    apply Monic.add_of_left hprod
    rw [degree_one, degree_eq_natDegree hprod.ne_zero, hdeg']
    decide
  have hFint_mapQ : Fint.map (algebraMap ℤ ℚ) = P := by
    dsimp only [Fint, P, f]
    change Polynomial.mapRingHom (algebraMap ℤ ℚ) ((∏ i ∈ Finset.range 5, (X - C (i : ℤ))) + 1) = _
    simp only [map_add, map_prod, map_sub, map_one, Polynomial.coe_mapRingHom, map_X,
      map_natCast]
  have hr_int : ∀ r : P.rootSet E, IsIntegral ℤ r.val := by
    intro r
    refine ⟨Fint, hFint_monic, ?_⟩
    have hr := (mem_rootSet_of_ne hmon.ne_zero).mp r.property
    have hm := congrArg (aeval r.val) hFint_mapQ
    rw [aeval_map_algebraMap] at hm
    have hev : aeval r.val Fint = 0 := hm.trans hr
    simpa [aeval_def] using hev
  let rB : P.rootSet E → B := fun r => ⟨r.val, hr_int r⟩
  let bar : P.rootSet E → (B ⧸ Q) := fun r => Ideal.Quotient.mk Q (rB r)
  have hσ_rB : ∀ r : P.rootSet E, ϕ • rB r = rB (ρ σ r) := by
    intro r
    apply Subtype.ext
    change algebraMap B E (ϕ • rB r) = (ρ σ r).val
    rw [algebraMap.smul', AlgEquiv.smul_def, Gal.galActionHom_restrict P E ϕ r]
    rfl
  have hbar_act : ∀ r : P.rootSet E, bar (ρ σ r) = (bar r) ^ 79 := by
    intro r
    dsimp only [bar]
    rw [← hσ_rB r]
    have h1 := AlgEquiv.congr_fun hσ_stab (Ideal.Quotient.mk Q (rB r))
    rw [Ideal.Quotient.stabilizerHom_apply] at h1
    exact h1
  have hFint_B : Fint.map (algebraMap ℤ B) = ∏ r : P.rootSet E, (X - C (rB r)) := by
    apply Polynomial.map_injective (algebraMap B E) (IsFractionRing.injective B E)
    have h1 : (Fint.map (algebraMap ℤ B)).map (algebraMap B E) = P.map (algebraMap ℚ E) := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ B E,
        IsScalarTower.algebraMap_eq ℤ ℚ E, ← Polynomial.map_map, hFint_mapQ]
    rw [h1, map_eq_prod_rootSet hmon hirr.separable, Polynomial.map_prod]
    refine Finset.prod_congr rfl (fun r _ => ?_)
    rw [Polynomial.map_sub, map_X, Polynomial.map_C]
    rfl
  have hFint_mod : Fint.map (algebraMap ℤ (B ⧸ Q)) = ∏ r : P.rootSet E, (X - C (bar r)) := by
    have hcomp : algebraMap ℤ (B ⧸ Q) = (Ideal.Quotient.mk Q).comp (algebraMap ℤ B) := rfl
    rw [hcomp, ← Polynomial.map_map, hFint_B, Polynomial.map_prod]
    refine Finset.prod_congr rfl (fun r _ => ?_)
    simp [bar]
  have h79_zero : (79 : B ⧸ Q) = 0 := by
    exact_mod_cast CharP.cast_eq_zero (B ⧸ Q) 79
  have hfac : ∏ r : P.rootSet E, (X - C (bar r)) =
      (X - C (26 : B ⧸ Q)) * (X - C (61 : B ⧸ Q)) * (X - C (69 : B ⧸ Q)) *
      (X ^ 2 + C (67 : B ⧸ Q) * X + C (54 : B ⧸ Q)) := by
    have hm : Fint.map (algebraMap ℤ (B ⧸ Q)) =
        (X - 26) * (X - 61) * (X - 69) * (X ^ 2 + 67 * X + 54) +
        79 * (X ^ 4 + 36 * X ^ 3 - 4945 * X ^ 2 + 87624 * X + 74803) := by
      calc Fint.map (algebraMap ℤ (B ⧸ Q))
          = Polynomial.mapRingHom (algebraMap ℤ (B ⧸ Q))
              ((X - 26) * (X - 61) * (X - 69) * (X ^ 2 + 67 * X + 54) +
                79 * (X ^ 4 + 36 * X ^ 3 - 4945 * X ^ 2 + 87624 * X + 74803)) := by
            rw [Polynomial.coe_mapRingHom]; exact congrArg _ f5_int_id
        _ = _ := by
            simp only [map_add, map_sub, map_mul, map_pow, map_ofNat,
              Polynomial.coe_mapRingHom, Polynomial.map_X]
    rw [← hFint_mod, hm]
    have h79p : (79 : (B ⧸ Q)[X]) = 0 := by rw [← map_ofNat C 79, h79_zero, C_0]
    rw [h79p, zero_mul, add_zero]
    simp only [map_ofNat]
  have hcast_inj : Function.Injective (fun k : Fin 79 => (k.val : B ⧸ Q)) := by
    intro a b hab
    have h0 : (((a.val : ℤ) - (b.val : ℤ) : ℤ) : B ⧸ Q) = 0 := by
      push_cast
      exact sub_eq_zero.mpr hab
    have hdvd : (79 : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ)) :=
      (CharP.intCast_eq_zero_iff (B ⧸ Q) 79 ((a.val : ℤ) - (b.val : ℤ))).mp h0
    obtain ⟨m, hm⟩ := hdvd
    ext
    omega
  have hfixed_iff_fin79 : ∀ y : B ⧸ Q, y ^ 79 = y → ∃ k : Fin 79, y = (k.val : B ⧸ Q) := by
    intro y hy
    let g : (B ⧸ Q)[X] := X ^ 79 - X
    have hg0 : g ≠ 0 := by
      intro h
      have hc := congrArg (fun q => q.coeff 79) h
      simp [g, coeff_X] at hc
    have hdeg_g : g.natDegree ≤ 79 := by
      dsimp only [g]
      exact (natDegree_sub_le _ _).trans (by simp [natDegree_X])
    let S : Finset (B ⧸ Q) := Finset.univ.image (fun k : Fin 79 => (k.val : B ⧸ Q))
    have hScard : S.card = 79 := by
      rw [Finset.card_image_of_injective _ hcast_inj, Finset.card_fin]
    have hSsub : ∀ z ∈ S, z ∈ g.roots.toFinset := by
      intro z hz
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, mem_roots hg0]
      dsimp only [g]
      rw [IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
      have hk : ((k.val : ℤ ⧸ p79)) ^ 79 = (k.val : ℤ ⧸ p79) := hfrob_base (k.val : ℤ ⧸ p79)
      have hmap := congrArg (algebraMap (ℤ ⧸ p79) (B ⧸ Q)) hk
      simpa only [map_pow, map_natCast] using hmap
    have hy_mem : y ∈ g.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hg0]
      dsimp only [g]
      rw [IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
      exact hy
    have hle : g.roots.toFinset.card ≤ 79 :=
      (Multiset.toFinset_card_le _).trans ((card_roots' g).trans hdeg_g)
    have hSeq : S = g.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hSsub (by omega)
    rw [← hSeq] at hy_mem
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hy_mem
    exact ⟨k, hk.symm⟩
  let q79 : (B ⧸ Q)[X] := X ^ 2 + C (67 : B ⧸ Q) * X + C (54 : B ⧸ Q)
  have hq79_no_fin : ∀ k : Fin 79, q79.eval (k.val : B ⧸ Q) ≠ 0 := by
    intro k h0
    have h1 : ((k.val ^ 2 + 67 * k.val + 54 : ℕ) : B ⧸ Q) = 0 := by
      simp only [q79, eval_add, eval_mul, eval_pow, eval_X, eval_C] at h0
      push_cast
      exact h0
    have hdvd := (CharP.cast_eq_zero_iff (B ⧸ Q) 79 _).mp h1
    exact quad79_no_root_zmod k (Nat.mod_eq_zero_of_dvd hdvd)
  have hq79_no_fix : ∀ y : B ⧸ Q, q79.eval y = 0 → y ^ 79 ≠ y := by
    intro y hy hfix
    obtain ⟨k, rfl⟩ := hfixed_iff_fin79 y hfix
    exact hq79_no_fin k hy
  have h26_61 : (26 : B ⧸ Q) ≠ 61 := fun h =>
    absurd (hcast_inj (show ((⟨26, by decide⟩ : Fin 79).val : B ⧸ Q) = (⟨61, by decide⟩ : Fin 79).val from h)) (by decide)
  have h26_69 : (26 : B ⧸ Q) ≠ 69 := fun h =>
    absurd (hcast_inj (show ((⟨26, by decide⟩ : Fin 79).val : B ⧸ Q) = (⟨69, by decide⟩ : Fin 79).val from h)) (by decide)
  have h61_69 : (61 : B ⧸ Q) ≠ 69 := fun h =>
    absurd (hcast_inj (show ((⟨61, by decide⟩ : Fin 79).val : B ⧸ Q) = (⟨69, by decide⟩ : Fin 79).val from h)) (by decide)
  let linRoots : Multiset (B ⧸ Q) := (26 : B ⧸ Q) ::ₘ (61 : B ⧸ Q) ::ₘ {(69 : B ⧸ Q)}
  have hroots_eq : (Finset.univ.val.map bar) = linRoots + q79.roots := by
    have hL : (∏ r : P.rootSet E, (X - C (bar r))).roots = Finset.univ.val.map bar := by
      have hne : ∀ r ∈ (Finset.univ : Finset (P.rootSet E)), (X - C (bar r)) ≠ 0 :=
        fun r _ => X_sub_C_ne_zero _
      rw [roots_prod (f := fun r : P.rootSet E => X - C (bar r)) Finset.univ
        (Finset.prod_ne_zero_iff.mpr hne)]
      simp [roots_X_sub_C]
    have hq0 : q79 ≠ 0 := by
      intro h; have := congrArg (fun p => p.coeff 2) h; simp [q79] at this
    have hR : ((X - C (26 : B ⧸ Q)) * (X - C (61 : B ⧸ Q)) * (X - C (69 : B ⧸ Q)) * q79).roots =
        linRoots + q79.roots := by
      have h1 := X_sub_C_ne_zero (26 : B ⧸ Q)
      have h2 := X_sub_C_ne_zero (61 : B ⧸ Q)
      have h3 := X_sub_C_ne_zero (69 : B ⧸ Q)
      rw [roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) hq0),
        roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
        roots_mul (mul_ne_zero h1 h2),
        roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
      simp [linRoots]
    rw [← hL, hfac, hR]
  have hq79_card : q79.roots.card = 2 := by
    have hc := congrArg Multiset.card hroots_eq
    simp [linRoots, hcard] at hc
    omega
  have hq79_nodup : q79.roots.Nodup := by
    obtain ⟨u, v, huv⟩ := Multiset.card_eq_two.mp hq79_card
    rw [huv]
    change (u ::ₘ {v}).Nodup
    rw [Multiset.nodup_cons, Multiset.mem_singleton]
    refine ⟨?_, Multiset.nodup_singleton v⟩
    intro heq
    subst heq
    have hq_mon : q79.Monic := by
      dsimp only [q79]
      apply Monic.add_of_left
      · apply Monic.add_of_left (monic_X_pow 2)
        rw [degree_X_pow]
        exact (degree_C_mul_X_le _).trans_lt (by decide)
      · exact degree_C_le.trans_lt (by
          rw [degree_add_eq_left_of_degree_lt]
          · simp
          · exact (degree_C_mul_X_le _).trans_lt (by simp))
    have hq_deg : q79.natDegree = 2 := by
      dsimp only [q79]
      compute_degree!
    have hq_spl : q79.Splits := splits_iff_card_roots.mpr (hq79_card.trans hq_deg.symm)
    have hq_fac := hq_spl.eq_prod_roots_of_monic hq_mon
    rw [huv] at hq_fac
    change q79 = ((u ::ₘ {u}).map (fun a => X - C a)).prod at hq_fac
    rw [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton] at hq_fac
    have hfac_exp : (X - C u) * (X - C u) = X ^ 2 - C (2 * u) * X + C (u * u) := by
      simp only [map_mul, map_ofNat]
      ring
    rw [hfac_exp] at hq_fac
    have hc1 := congrArg (fun p => p.coeff 1) hq_fac
    have hc0 := congrArg (fun p => p.coeff 0) hq_fac
    simp [q79, coeff_X, coeff_C] at hc1 hc0
    have h7' : (7 : B ⧸ Q) = 0 := by
      have h4273 : (4489 - 216 : B ⧸ Q) = 7 := by
        have hstep : (4273 : B ⧸ Q) = 54 * 79 + 7 := by norm_num
        rw [show (4489 - 216 : B ⧸ Q) = 4273 by norm_num, hstep, h79_zero]
        ring
      linear_combination (67 - 2 * u) * hc1 - 4 * hc0 - h4273
    exact absurd (hcast_inj (show ((⟨7, by decide⟩ : Fin 79).val : B ⧸ Q) = (⟨0, by decide⟩ : Fin 79).val by simpa using h7')) (by decide)
  have hroots_nodup : (Finset.univ.val.map bar).Nodup := by
    rw [hroots_eq, Multiset.nodup_add]
    refine ⟨?_, hq79_nodup, Multiset.disjoint_left.mpr ?_⟩
    · dsimp only [linRoots]
      rw [Multiset.nodup_cons, Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton,
        Multiset.mem_singleton]
      exact ⟨by push Not; exact ⟨h26_61, h26_69⟩, h61_69, Multiset.nodup_singleton _⟩
    · intro x hx hxq
      have hq0 : q79 ≠ 0 := by intro h; have := congrArg (fun p => p.coeff 2) h; simp [q79] at this
      have heval : q79.eval x = 0 := (mem_roots hq0).mp hxq
      dsimp only [linRoots] at hx
      rw [Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hq79_no_fin ⟨26, by decide⟩ heval
      · exact hq79_no_fin ⟨61, by decide⟩ heval
      · exact hq79_no_fin ⟨69, by decide⟩ heval
  have hbar_inj : Function.Injective bar := by
    intro a b hab
    by_contra hne
    have hnd := Multiset.nodup_map_iff_inj_on (f := bar) (Finset.univ : Finset (P.rootSet E)).nodup
    exact hne (hnd.mp hroots_nodup a (Finset.mem_univ a) b (Finset.mem_univ b) hab)
  let M : Finset (P.rootSet E) := Finset.univ.filter (fun r => ρ σ r ≠ r)
  have hM_iff : ∀ r : P.rootSet E, r ∈ M ↔ bar r ∈ q79.roots := by
    intro r
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmem : bar r ∈ linRoots + q79.roots := by
      rw [← hroots_eq]; exact Multiset.mem_map_of_mem bar (Finset.mem_univ r)
    constructor
    · intro hne
      rcases Multiset.mem_add.mp hmem with hlin | hq
      · exfalso
        apply hne
        apply hbar_inj
        rw [hbar_act r]
        dsimp only [linRoots] at hlin
        rw [Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_singleton] at hlin
        rcases hlin with h | h | h <;> rw [h]
        · have hf := congrArg (algebraMap (ℤ ⧸ p79) (B ⧸ Q)) (hfrob_base 26)
          simpa only [map_pow, map_ofNat] using hf
        · have hf := congrArg (algebraMap (ℤ ⧸ p79) (B ⧸ Q)) (hfrob_base 61)
          simpa only [map_pow, map_ofNat] using hf
        · have hf := congrArg (algebraMap (ℤ ⧸ p79) (B ⧸ Q)) (hfrob_base 69)
          simpa only [map_pow, map_ofNat] using hf
      · exact hq
    · intro hq heq
      have hq0 : q79 ≠ 0 := by intro h; have := congrArg (fun p => p.coeff 2) h; simp [q79] at this
      have hfix : (bar r) ^ 79 = bar r := by rw [← hbar_act r, heq]
      exact hq79_no_fix (bar r) ((mem_roots hq0).mp hq) hfix
  have hM_card : M.card = 2 := by
    have hmap : M.val.map bar = q79.roots := by
      apply Multiset.ext.mpr
      intro x
      have hnd1 : (M.val.map bar).Nodup :=
        Multiset.nodup_of_le (Multiset.map_le_map ((Multiset.le_iff_subset M.nodup).mpr (Finset.filter_subset _ _))) hroots_nodup
      by_cases hx : x ∈ q79.roots
      · have hx_in : x ∈ Finset.univ.val.map bar := by
          rw [hroots_eq]; exact Multiset.mem_add.mpr (Or.inr hx)
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx_in
        have hrM : r ∈ M := (hM_iff r).mpr hx
        rw [Multiset.count_eq_one_of_mem hnd1 (Multiset.mem_map_of_mem bar hrM),
          Multiset.count_eq_one_of_mem hq79_nodup hx]
      · have hnot : x ∉ M.val.map bar := by
          intro h
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp h
          exact hx ((hM_iff r).mp hr)
        rw [Multiset.count_eq_zero.mpr hnot, Multiset.count_eq_zero.mpr hx]
    rw [Finset.card_def, ← Multiset.card_map bar M.val, hmap, hq79_card]
  obtain ⟨u, v, huv, hM_eq⟩ := Finset.card_eq_two.mp hM_card
  have huM : u ∈ M := by rw [hM_eq]; simp
  have hvM : v ∈ M := by rw [hM_eq]; simp
  have hρM : ∀ r ∈ M, ρ σ r ∈ M := by
    intro r hr
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    intro hfix
    exact hr ((ρ σ).injective hfix)
  have hρu : ρ σ u = v := by
    have hmem := hρM u huM
    rw [hM_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact ((Finset.mem_filter.mp huM).2 h1).elim
    · exact h2
  have hρv : ρ σ v = u := by
    have hmem := hρM v hvM
    rw [hM_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact h1
    · exact ((Finset.mem_filter.mp hvM).2 h2).elim
  refine ⟨σ, u, v, huv, ?_⟩
  ext r
  by_cases hr : r ∈ M
  · rw [hM_eq, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · rw [hρu, Equiv.swap_apply_left]
    · rw [hρv, Equiv.swap_apply_right]
  · have hfix : ρ σ r = r := by
      by_contra hne
      exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
    have hru : r ≠ u := fun h => hr (h ▸ huM)
    have hrv : r ≠ v := fun h => hr (h ▸ hvM)
    rw [hfix, Equiv.swap_apply_of_ne_of_ne hru hrv]

end OMA_mo_514611_H3

theorem OMA.solution : OMA.R_mo_514611_R1_H2_R1.H3 := by
  intro p hp hlt
  interval_cases p
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact OMA_mo_514611_H3.case_p2
  · exact OMA_mo_514611_H3.case_p3
  · exact absurd hp (by decide)
  · exact OMA_mo_514611_H3.case_p5
  · exact absurd hp (by decide)
