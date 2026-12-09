import OMAStatements.S_mo_14751
import Mathlib

namespace MO14751Proof

open AlgebraicGeometry CategoryTheory Limits Opposite
open scoped TensorProduct

section GeneralHelpers

private lemma specMap_isIso {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) := by
  refine ⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom), ?_, ?_⟩
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : e.toRingHom.comp e.symm.toRingHom = RingHom.id B :=
      RingHom.ext e.apply_symm_apply
    rw [h, CommRingCat.ofHom_id, Spec.map_id]
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : e.symm.toRingHom.comp e.toRingHom = RingHom.id A :=
      RingHom.ext e.symm_apply_apply
    rw [h, CommRingCat.ofHom_id, Spec.map_id]

private lemma isIntegrallyClosed_of_ringEquiv {A B : Type} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [IsIntegrallyClosed A] (e : A ≃+* B) :
    IsIntegrallyClosed B := by
  rw [isIntegrallyClosed_iff (FractionRing B)]
  let eF : FractionRing A ≃+* FractionRing B :=
    IsFractionRing.ringEquivOfRingEquiv e
  intro x ⟨P, hPm, hPx⟩
  have hcomp : eF.toRingHom.comp
      ((algebraMap A (FractionRing A)).comp e.symm.toRingHom) =
      algebraMap B (FractionRing B) := by
    ext b
    simp [eF]
  have hA : IsIntegral A (eF.symm x) := by
    refine ⟨P.map e.symm.toRingHom, hPm.map e.symm.toRingHom, ?_⟩
    apply eF.injective
    rw [map_zero, Polynomial.eval₂_map]
    have hev := Polynomial.hom_eval₂ P ((algebraMap A (FractionRing A)).comp e.symm.toRingHom)
      eF.toRingHom (eF.symm x)
    change eF.toRingHom _ = 0
    rw [hev, hcomp]
    simpa using hPx
  rcases (isIntegrallyClosed_iff (FractionRing A)).mp inferInstance hA with ⟨a, ha⟩
  refine ⟨e a, ?_⟩
  rw [← IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := FractionRing A)
    (L := FractionRing B) e a]
  change eF (algebraMap A (FractionRing A) a) = x
  simp [ha]

private lemma isNormalScheme_of_affine_cover (Y : Scheme) [Nonempty Y] [IrreducibleSpace Y]
    (hcov : ∀ y : Y, ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : IsIntegrallyClosed A)
      (c : Spec (CommRingCat.of A) ⟶ Y) (_ : IsOpenImmersion c)
      (p : Spec (CommRingCat.of A)), c p = y) :
    OMA.S_mo_14751.IsNormalScheme Y := by
  have hstalk : ∀ y : Y, IsDomain (Y.presheaf.stalk y) ∧
      IsIntegrallyClosed (Y.presheaf.stalk y) := by
    intro y
    rcases hcov y with ⟨A, _, _, _, c, _, p, rfl⟩
    let p' : PrimeSpectrum A := p
    have _ : p'.asIdeal.IsPrime := p'.isPrime
    let iso1 : Y.presheaf.stalk (c p) ≅ (Spec (CommRingCat.of A)).presheaf.stalk p :=
      asIso (c.stalkMap p)
    let e : ((Spec.structureSheaf A).presheaf.stalk p') ≃+* Y.presheaf.stalk (c p) :=
      iso1.symm.commRingCatIsoToRingEquiv
    have hle : p'.asIdeal.primeCompl ≤ nonZeroDivisors A :=
      fun _ hs => mem_nonZeroDivisors_of_ne_zero fun h0 => hs (h0 ▸ p'.asIdeal.zero_mem)
    have _ : IsDomain (Localization.AtPrime p'.asIdeal) := inferInstance
    have _ : IsDomain ((Spec.structureSheaf A).presheaf.stalk p') :=
      (IsLocalization.algEquiv p'.asIdeal.primeCompl
        ((Spec.structureSheaf A).presheaf.stalk p')
        (Localization.AtPrime p'.asIdeal)).toMulEquiv.isDomain (Localization.AtPrime p'.asIdeal)
    have _ : IsIntegrallyClosed ((Spec.structureSheaf A).presheaf.stalk p') :=
      isIntegrallyClosed_of_isLocalization ((Spec.structureSheaf A).presheaf.stalk p')
        p'.asIdeal.primeCompl hle
    have hdomY : IsDomain (Y.presheaf.stalk (c p)) := e.symm.toMulEquiv.isDomain _
    exact ⟨hdomY, isIntegrallyClosed_of_ringEquiv e⟩
  have _ : ∀ y : Y, IsReduced (Y.presheaf.stalk y) := fun y => by
    have _ := (hstalk y).1
    infer_instance
  have _ : IsReduced Y := isReduced_of_isReduced_stalk Y
  exact ⟨isIntegral_of_irreducibleSpace_of_isReduced Y, fun y => (hstalk y).2⟩

private lemma range_specMap_of_isLocalization_away {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (h : A)
    (hloc : @IsLocalization.Away A _ h B _ φ.toAlgebra) :
    Set.range ⇑(Spec.map (CommRingCat.ofHom φ)) =
      {p : Spec (CommRingCat.of A) | h ∉ p.asIdeal} := by
  let _ : Algebra A B := φ.toAlgebra
  have hrm : Set.range (PrimeSpectrum.comap (algebraMap A B)) =
      {p : PrimeSpectrum A | Disjoint (Submonoid.powers h : Set A) (p.asIdeal : Set A)} :=
    PrimeSpectrum.localization_comap_range B (Submonoid.powers h)
  ext p
  let p' : PrimeSpectrum A := p
  have hmem : p' ∈ Set.range (PrimeSpectrum.comap (algebraMap A B)) ↔
      Disjoint (Submonoid.powers h : Set A) (p'.asIdeal : Set A) := by
    rw [hrm]; rfl
  change p' ∈ Set.range (PrimeSpectrum.comap (algebraMap A B)) ↔ h ∉ p'.asIdeal
  rw [hmem, Set.disjoint_left]
  constructor
  · intro hd hh
    exact hd ⟨1, pow_one h⟩ hh
  · rintro hh _ ⟨k, rfl⟩ hpk
    exact hh (p'.isPrime.mem_of_pow_mem k hpk)

private lemma preimage_range_chart {A B : Type} [CommRing A] [CommRing B] {Y : Scheme}
    (c : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion c]
    (φ : A →+* B) (h : A) (hloc : @IsLocalization.Away A _ h B _ φ.toAlgebra)
    (j : Spec (CommRingCat.of B) ⟶ Y) (hj : j = Spec.map (CommRingCat.ofHom φ) ≫ c) :
    c ⁻¹' (Set.range ⇑j) = {p : Spec (CommRingCat.of A) | h ∉ p.asIdeal} := by
  rw [hj, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.preimage_image_eq _ c.isOpenEmbedding.injective]
  exact range_specMap_of_isLocalization_away φ h hloc

private lemma isOpenImmersion_of_away {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (h : A) (hloc : @IsLocalization.Away A _ h B _ φ.toAlgebra) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) := by
  let _ : Algebra A B := φ.toAlgebra
  exact AlgebraicGeometry.IsOpenImmersion.of_isLocalization (R := A) (S := B) h

end GeneralHelpers

section LatticeAndTorus

private abbrev Lat3 : Type := Fin 3 → ℤ
private abbrev R3 : Type := AddMonoidAlgebra ℂ Lat3
private abbrev P3 : Type := MvPolynomial (Fin 3) ℂ
private abbrev P6 : Type := MvPolynomial (Fin 6) ℂ
private abbrev R1 : Type := AddMonoidAlgebra ℂ ℤ
private abbrev P1R : Type := Polynomial ℂ
private abbrev P2 : Type := MvPolynomial (Fin 2) ℂ

private def signZ (b : Bool) : ℤ := if b then 1 else -1

private lemma signZ_mul_self (b : Bool) : signZ b * signZ b = 1 := by
  cases b <;> rfl

private lemma signZ_ne_zero (b : Bool) : signZ b ≠ 0 := by
  cases b <;> simp [signZ]

private lemma signZ_not (b : Bool) : signZ (!b) = -signZ b := by
  cases b <;> rfl

private noncomputable def eUnit3 (v : Lat3) : R3ˣ where
  val := AddMonoidAlgebra.single v 1
  inv := AddMonoidAlgebra.single (-v) 1
  val_inv := by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]; rfl
  inv_val := by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]; rfl

private noncomputable def eUnit1 (k : ℤ) : R1ˣ where
  val := AddMonoidAlgebra.single k 1
  inv := AddMonoidAlgebra.single (-k) 1
  val_inv := by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]; rfl
  inv_val := by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]; rfl

private lemma r1_induction {P : R1 → Prop} (h0 : P 0)
    (hadd : ∀ (k : ℤ) (c : ℂ) (f : R1), k ∉ f.coeff.support → c ≠ 0 → P f →
      P (AddMonoidAlgebra.single k c + f)) (g : R1) : P g := by
  have h : P ⟨g.coeff⟩ := by
    refine Finsupp.induction g.coeff h0 ?_
    intro k c f hkf hc hf
    exact hadd k c ⟨f⟩ hkf hc hf
  exact h

private lemma r3_induction {P : R3 → Prop} (h0 : P 0)
    (hadd : ∀ (m : Lat3) (c : ℂ) (f : R3), m ∉ f.coeff.support → c ≠ 0 → P f →
      P (AddMonoidAlgebra.single m c + f)) (g : R3) : P g := by
  have h : P ⟨g.coeff⟩ := by
    refine Finsupp.induction g.coeff h0 ?_
    intro m c f hmf hc hf
    exact hadd m c ⟨f⟩ hmf hc hf
  exact h

private noncomputable def polyToR1 (b : Bool) : P1R →ₐ[ℂ] R1 :=
  Polynomial.aeval (AddMonoidAlgebra.single (signZ b) (1 : ℂ))

private lemma polyToR1_isLoc (b : Bool) :
    @IsLocalization.Away P1R _ Polynomial.X R1 _ (polyToR1 b).toRingHom.toAlgebra := by
  let _ : Algebra P1R R1 := (polyToR1 b).toRingHom.toAlgebra
  have hmap : ∀ f : P1R, algebraMap P1R R1 f = polyToR1 b f := fun _ => rfl
  have hpow : ∀ n : ℕ, polyToR1 b (Polynomial.X ^ n) =
      AddMonoidAlgebra.single ((n : ℤ) * signZ b) 1 := by
    intro n
    induction n with
    | zero => simp [polyToR1]
    | succ n ih =>
      rw [pow_succ, map_mul, ih, polyToR1, Polynomial.aeval_X,
        AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1; push_cast; ring
  refine IsLocalization.Away.mk Polynomial.X ?_ ?_ ?_
  · rw [hmap, polyToR1, Polynomial.aeval_X]
    exact (eUnit1 (signZ b)).isUnit
  · intro g
    classical
    let N : ℕ := g.coeff.support.sup fun k : ℤ => (-signZ b * k).toNat
    have hex : ∀ f : R1, (∀ k ∈ f.coeff.support, (-signZ b * k).toNat ≤ N) →
        ∃ q : P1R, f * AddMonoidAlgebra.single ((N : ℤ) * signZ b) 1 = polyToR1 b q := by
      intro f
      refine r1_induction (P := fun f : R1 =>
        (∀ k ∈ f.coeff.support, (-signZ b * k).toNat ≤ N) →
          ∃ q : P1R, f * AddMonoidAlgebra.single ((N : ℤ) * signZ b) 1 = polyToR1 b q)
        (fun _ => ⟨0, by simp⟩) ?_ f
      intro k c f' hkf' hc ih hsup
      have hk_le : (-signZ b * k).toNat ≤ N := by
        refine hsup k ?_
        rw [Finsupp.mem_support_iff]
        have hfk : f'.coeff k = 0 := Finsupp.notMem_support_iff.mp hkf'
        change Finsupp.single k c k + f'.coeff k ≠ 0
        simpa [hfk] using hc
      have hf'_sup : ∀ u ∈ f'.coeff.support, (-signZ b * u).toNat ≤ N := by
        intro u hu
        refine hsup u ?_
        have huk : u ≠ k := fun h => hkf' (h ▸ hu)
        rw [Finsupp.mem_support_iff] at hu ⊢
        change Finsupp.single k c u + f'.coeff u ≠ 0
        simpa [Finsupp.single_apply, Ne.symm huk] using hu
      rcases ih hf'_sup with ⟨q, hq⟩
      have hk : 0 ≤ signZ b * (k + (N : ℤ) * signZ b) := by
        have h1 : -signZ b * k ≤ (N : ℤ) := by omega
        have h1' : -(N : ℤ) ≤ signZ b * k := by linarith
        have h2 : signZ b * (k + (N : ℤ) * signZ b) =
            signZ b * k + (N : ℤ) * (signZ b * signZ b) := by ring
        rw [h2, signZ_mul_self]; linarith
      let m : ℕ := (signZ b * (k + (N : ℤ) * signZ b)).toNat
      have hm : (m : ℤ) * signZ b = k + (N : ℤ) * signZ b := by
        have h1 : (m : ℤ) = signZ b * (k + (N : ℤ) * signZ b) := Int.toNat_of_nonneg hk
        rw [h1]
        calc signZ b * (k + (N : ℤ) * signZ b) * signZ b
            = (signZ b * signZ b) * (k + (N : ℤ) * signZ b) := by ring
          _ = k + (N : ℤ) * signZ b := by rw [signZ_mul_self, one_mul]
      refine ⟨Polynomial.C c * Polynomial.X ^ m + q, ?_⟩
      rw [map_add, map_mul, hpow, ← hq, add_mul, AddMonoidAlgebra.single_mul_single, mul_one, hm]
      congr 1
      have hC : polyToR1 b (Polynomial.C c) = AddMonoidAlgebra.single 0 c := by
        rw [polyToR1, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
        change c • AddMonoidAlgebra.single (0 : ℤ) (1 : ℂ) = _
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hC, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rcases hex g (fun k hk =>
      Finset.le_sup (f := fun m : ℤ => (-signZ b * m).toNat) hk) with ⟨q, hq⟩
    refine ⟨N, q, ?_⟩
    rw [← map_pow, hmap, hmap, hpow, hq]
  · intro f₁ f₂ heq
    refine ⟨1, ?_⟩
    simp only [pow_one]
    have h0 : polyToR1 b (f₁ - f₂) = 0 := by
      rw [map_sub, ← hmap, ← hmap, heq, sub_self]
    suffices hzero : f₁ - f₂ = 0 by rw [sub_eq_zero.mp hzero]
    ext n
    have hcoeff : (polyToR1 b (f₁ - f₂)).coeff ((n : ℤ) * signZ b) = 0 := by rw [h0]; rfl
    have heval : (polyToR1 b (f₁ - f₂)).coeff ((n : ℤ) * signZ b) = (f₁ - f₂).coeff n := by
      conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow (f₁ - f₂), map_sum]
      have hsum_c : (∑ i ∈ (f₁ - f₂).support,
          polyToR1 b (Polynomial.C ((f₁ - f₂).coeff i) * Polynomial.X ^ i)).coeff
            ((n : ℤ) * signZ b) =
          ∑ i ∈ (f₁ - f₂).support,
            (polyToR1 b (Polynomial.C ((f₁ - f₂).coeff i) * Polynomial.X ^ i)).coeff
              ((n : ℤ) * signZ b) := by
        simp
      rw [hsum_c]
      have hterm : ∀ i : ℕ,
          (polyToR1 b (Polynomial.C ((f₁ - f₂).coeff i) * Polynomial.X ^ i)).coeff
            ((n : ℤ) * signZ b) = if i = n then (f₁ - f₂).coeff n else 0 := by
        intro i
        have hs : polyToR1 b (Polynomial.C ((f₁ - f₂).coeff i) * Polynomial.X ^ i) =
            AddMonoidAlgebra.single ((i : ℤ) * signZ b) ((f₁ - f₂).coeff i) := by
          rw [map_mul, hpow]
          have hC : polyToR1 b (Polynomial.C ((f₁ - f₂).coeff i)) =
              AddMonoidAlgebra.single 0 ((f₁ - f₂).coeff i) := by
            rw [polyToR1, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
            change ((f₁ - f₂).coeff i) • AddMonoidAlgebra.single (0 : ℤ) (1 : ℂ) = _
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hC, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
        rw [hs]
        change Finsupp.single ((i : ℤ) * signZ b) ((f₁ - f₂).coeff i) ((n : ℤ) * signZ b) = _
        rw [Finsupp.single_apply]
        by_cases hin : i = n
        · subst hin; simp
        · have hne : (i : ℤ) * signZ b ≠ (n : ℤ) * signZ b := fun h =>
            hin (Int.ofNat.inj (mul_right_cancel₀ (signZ_ne_zero b) h))
          simp [hin, hne]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      split_ifs with hmem
      · rfl
      · exact (Polynomial.notMem_support_iff.mp hmem).symm
    rw [← heval, hcoeff, Polynomial.coeff_zero]

private noncomputable def basisToR3 (v : Fin 3 → Lat3) : P3 →ₐ[ℂ] R3 :=
  MvPolynomial.aeval fun r => AddMonoidAlgebra.single (v r) (1 : ℂ)

private def linComb3 (v : Fin 3 → Lat3) (d : Fin 3 →₀ ℕ) : Lat3 :=
  (d 0 : ℤ) • v 0 + (d 1 : ℤ) • v 1 + (d 2 : ℤ) • v 2

private lemma basisToR3_monomial (v : Fin 3 → Lat3) (d : Fin 3 →₀ ℕ) (c : ℂ) :
    basisToR3 v (MvPolynomial.monomial d c) = AddMonoidAlgebra.single (linComb3 v d) c := by
  have hsingle : ∀ (k : ℕ) (w : Lat3),
      (AddMonoidAlgebra.single w (1 : ℂ)) ^ k = AddMonoidAlgebra.single ((k : ℤ) • w) 1 := by
    intro k w
    induction k with
    | zero => simp; rfl
    | succ k ih =>
      rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, mul_one]
      push_cast
      rw [add_smul, one_smul]
  rw [basisToR3, MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset d
    (Finset.subset_univ _) _ (fun _ _ => by simp), Fin.prod_univ_three,
    hsingle, hsingle, hsingle, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, mul_one, mul_one,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, linComb3]

private noncomputable def prodX3 : P3 :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2

private lemma basisToR3_prodX3 (v : Fin 3 → Lat3) :
    basisToR3 v prodX3 = AddMonoidAlgebra.single (v 0 + v 1 + v 2) 1 := by
  simp [prodX3, basisToR3, AddMonoidAlgebra.single_mul_single, add_assoc]

private lemma basisToR3_prodX3_pow (v : Fin 3 → Lat3) (N : ℕ) :
    basisToR3 v (prodX3 ^ N) = AddMonoidAlgebra.single ((N : ℤ) • (v 0 + v 1 + v 2)) 1 := by
  induction N with
  | zero => simp; rfl
  | succ N ih =>
    rw [map_pow] at ih ⊢
    rw [pow_succ, ih, basisToR3_prodX3, AddMonoidAlgebra.single_mul_single, mul_one]
    push_cast
    rw [add_smul, one_smul]

private lemma basisToR3_injective (v : Fin 3 → Lat3)
    (dual : Lat3 → Lat3)
    (hdual : ∀ d : Fin 3 →₀ ℕ, ∀ r : Fin 3, dual (linComb3 v d) r = (d r : ℤ)) :
    Function.Injective (basisToR3 v) := by
  intro f₁ f₂ heq
  have h0 : basisToR3 v (f₁ - f₂) = 0 := by rw [map_sub, heq, sub_self]
  suffices hz : f₁ - f₂ = 0 from sub_eq_zero.mp hz
  have hlin_inj : Function.Injective (linComb3 v) := by
    intro d₁ d₂ hd
    ext r
    have hr : (d₁ r : ℤ) = (d₂ r : ℤ) := by rw [← hdual d₁ r, ← hdual d₂ r, hd]
    exact_mod_cast hr
  ext d
  rw [MvPolynomial.coeff_zero]
  have hc : (basisToR3 v (f₁ - f₂)).coeff (linComb3 v d) = 0 := by rw [h0]; rfl
  rw [← hc]
  conv_rhs => rw [(f₁ - f₂).as_sum, map_sum]
  have hsum_c : (∑ e ∈ (f₁ - f₂).support,
      basisToR3 v (MvPolynomial.monomial e (MvPolynomial.coeff e (f₁ - f₂)))).coeff
        (linComb3 v d) =
      ∑ e ∈ (f₁ - f₂).support,
        (basisToR3 v (MvPolynomial.monomial e (MvPolynomial.coeff e (f₁ - f₂)))).coeff
          (linComb3 v d) := by simp
  rw [hsum_c]
  have hterm : ∀ e : Fin 3 →₀ ℕ,
      (basisToR3 v (MvPolynomial.monomial e (MvPolynomial.coeff e (f₁ - f₂)))).coeff
        (linComb3 v d) = if d = e then MvPolynomial.coeff e (f₁ - f₂) else 0 := by
    intro e
    rw [basisToR3_monomial]
    change Finsupp.single (linComb3 v e) _ (linComb3 v d) = _
    rw [Finsupp.single_apply]
    by_cases hde : d = e
    · subst hde; simp
    · have hne : linComb3 v e ≠ linComb3 v d := fun h => hde (hlin_inj h.symm)
      simp [hde, hne]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq]
  split_ifs with hd
  · rfl
  · exact MvPolynomial.notMem_support_iff.mp hd

private lemma basisToR3_isLoc (v : Fin 3 → Lat3) (dual : Lat3 → Lat3)
    (hdual_add : ∀ a b, dual (a + b) = dual a + dual b)
    (hdual_sum : ∀ r, dual (v 0 + v 1 + v 2) r = 1)
    (hdual_comb : ∀ d : Fin 3 →₀ ℕ, ∀ r, dual (linComb3 v d) r = (d r : ℤ))
    (hdual_inv : ∀ m : Lat3,
      (dual m 0) • v 0 + (dual m 1) • v 1 + (dual m 2) • v 2 = m) :
    @IsLocalization.Away P3 _ prodX3 R3 _ (basisToR3 v).toRingHom.toAlgebra := by
  let _ : Algebra P3 R3 := (basisToR3 v).toRingHom.toAlgebra
  have hmap : ∀ f : P3, algebraMap P3 R3 f = basisToR3 v f := fun _ => rfl
  have hdual_nsmul : ∀ (N : ℕ) (r : Fin 3),
      dual ((N : ℤ) • (v 0 + v 1 + v 2)) r = (N : ℤ) := by
    intro N r
    induction N with
    | zero =>
      have h0 := congr_fun (hdual_add 0 0) r
      simp only [add_zero, Pi.add_apply] at h0
      simp; omega
    | succ N ih =>
      push_cast
      rw [add_smul, one_smul, hdual_add, Pi.add_apply, ih, hdual_sum]
  refine IsLocalization.Away.mk prodX3 ?_ ?_ ?_
  · rw [hmap, basisToR3_prodX3]
    exact (eUnit3 (v 0 + v 1 + v 2)).isUnit
  · intro g
    classical
    let N : ℕ := g.coeff.support.sup fun m : Lat3 =>
      Finset.univ.sup fun r : Fin 3 => (-dual m r).toNat
    have hex : ∀ f : R3,
        (∀ m ∈ f.coeff.support, ∀ r : Fin 3, (-dual m r).toNat ≤ N) →
        ∃ q : P3, f * AddMonoidAlgebra.single ((N : ℤ) • (v 0 + v 1 + v 2)) 1 =
          basisToR3 v q := by
      intro f
      refine r3_induction (P := fun f : R3 =>
        (∀ m ∈ f.coeff.support, ∀ r : Fin 3, (-dual m r).toNat ≤ N) →
          ∃ q : P3, f * AddMonoidAlgebra.single ((N : ℤ) • (v 0 + v 1 + v 2)) 1 =
            basisToR3 v q)
        (fun _ => ⟨0, by simp⟩) ?_ f
      intro m c f' hmf' hc ih hsup
      have hm_le : ∀ r : Fin 3, (-dual m r).toNat ≤ N := by
        refine hsup m ?_
        rw [Finsupp.mem_support_iff]
        have hfm : f'.coeff m = 0 := Finsupp.notMem_support_iff.mp hmf'
        change (AddMonoidAlgebra.single m c + f').coeff m ≠ 0
        simpa [hfm] using hc
      have hf'_sup : ∀ u ∈ f'.coeff.support, ∀ r : Fin 3, (-dual u r).toNat ≤ N := by
        intro u hu
        refine hsup u ?_
        have hum : u ≠ m := fun h => hmf' (h ▸ hu)
        rw [Finsupp.mem_support_iff] at hu ⊢
        change (AddMonoidAlgebra.single m c + f').coeff u ≠ 0
        simpa [Finsupp.single_apply, Ne.symm hum] using hu
      rcases ih hf'_sup with ⟨q, hq⟩
      let w : Lat3 := m + (N : ℤ) • (v 0 + v 1 + v 2)
      have hw : ∀ r : Fin 3, 0 ≤ dual w r := by
        intro r
        have h2 := hm_le r
        have h3 : dual w r = dual m r + (N : ℤ) := by
          rw [hdual_add, Pi.add_apply, hdual_nsmul]
        omega
      let d : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun r => (dual w r).toNat
      have hd : linComb3 v d = w := by
        have hcoe : ∀ r : Fin 3, (d r : ℤ) = dual w r := fun r =>
          Int.toNat_of_nonneg (hw r)
        simp only [linComb3, hcoe]
        exact hdual_inv w
      refine ⟨MvPolynomial.monomial d c + q, ?_⟩
      rw [map_add, basisToR3_monomial, hd, ← hq, add_mul,
        AddMonoidAlgebra.single_mul_single, mul_one]
    rcases hex g (fun m hm r => le_trans
      (Finset.le_sup (f := fun i : Fin 3 => (-dual m i).toNat) (Finset.mem_univ r))
      (Finset.le_sup (f := fun x : Lat3 =>
        Finset.univ.sup fun i : Fin 3 => (-dual x i).toNat) hm)) with ⟨q, hq⟩
    refine ⟨N, q, ?_⟩
    rw [← map_pow, hmap, hmap, basisToR3_prodX3_pow, hq]
  · intro f₁ f₂ heq
    exact ⟨1, by rw [basisToR3_injective v dual hdual_comb heq]⟩

private def stdBasis (s : Fin 3 → Bool) (r : Fin 3) : Lat3 :=
  Pi.single r (signZ (s r))

private noncomputable def monChart (s : Fin 3 → Bool) : P3 →ₐ[ℂ] R3 :=
  basisToR3 (stdBasis s)

private lemma monChart_isLoc (s : Fin 3 → Bool) :
    @IsLocalization.Away P3 _ prodX3 R3 _ (monChart s).toRingHom.toAlgebra := by
  refine basisToR3_isLoc (stdBasis s) (fun m r => signZ (s r) * m r) ?_ ?_ ?_ ?_
  · intro a b; ext r; simp [mul_add]
  · intro r
    fin_cases r <;> simp [stdBasis, signZ_mul_self]
  · intro d r
    have hsq : ∀ b : Bool, signZ b ^ 2 = 1 := fun b => by rw [sq, signZ_mul_self]
    fin_cases r <;> (simp [linComb3, stdBasis]; ring_nf; simp [hsq])
  · intro m
    have hsq : ∀ b : Bool, signZ b ^ 2 = 1 := fun b => by rw [sq, signZ_mul_self]
    ext r
    fin_cases r <;> (simp [stdBasis]; ring_nf; simp [hsq])

private lemma isDomain_R3 : IsDomain R3 := by
  let s0 : Fin 3 → Bool := fun _ => true
  let _ : Algebra P3 R3 := (monChart s0).toRingHom.toAlgebra
  have _ : IsLocalization.Away prodX3 R3 := monChart_isLoc s0
  have hprod : prodX3 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> exact MvPolynomial.X_ne_zero _
  have hle : Submonoid.powers prodX3 ≤ nonZeroDivisors P3 := by
    rintro _ ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hprod)
  have _ : IsDomain (Localization.Away prodX3) :=
    IsLocalization.isDomain_localization (M := Submonoid.powers prodX3) hle
  exact (IsLocalization.algEquiv (Submonoid.powers prodX3) R3
    (Localization.Away prodX3)).toMulEquiv.isDomain (Localization.Away prodX3)

private lemma isIntegrallyClosed_R3 :
    let _ : IsDomain R3 := isDomain_R3
    IsIntegrallyClosed R3 := by
  let _ : IsDomain R3 := isDomain_R3
  let s0 : Fin 3 → Bool := fun _ => true
  let _ : Algebra P3 R3 := (monChart s0).toRingHom.toAlgebra
  have _ : IsLocalization.Away prodX3 R3 := monChart_isLoc s0
  have hprod : prodX3 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> exact MvPolynomial.X_ne_zero _
  have hle : Submonoid.powers prodX3 ≤ nonZeroDivisors P3 := by
    rintro _ ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hprod)
  exact isIntegrallyClosed_of_isLocalization R3 (Submonoid.powers prodX3) hle

end LatticeAndTorus

section SaturatedMonoidNormality

private def dotZ (w m : Lat3) : ℤ :=
  w 0 * m 0 + w 1 * m 1 + w 2 * m 2

private lemma dotZ_add (w a b : Lat3) : dotZ w (a + b) = dotZ w a + dotZ w b := by
  simp only [dotZ, Pi.add_apply]; ring

private lemma dotZ_zero (w : Lat3) : dotZ w 0 = 0 := by
  simp [dotZ]

private lemma dotZ_neg_left (w m : Lat3) : dotZ (-w) m = -dotZ w m := by
  simp only [dotZ, Pi.neg_apply]; ring

private lemma dotZ_neg_right (w m : Lat3) : dotZ w (-m) = -dotZ w m := by
  simp only [dotZ, Pi.neg_apply]; ring

private noncomputable def monSubring (M : AddSubmonoid Lat3) : Subring R3 where
  carrier := {p : R3 | ∀ m ∈ p.coeff.support, m ∈ M}
  mul_mem' {p q} hp hq m hm := by
    classical
    rcases Finset.mem_image₂.mp (AddMonoidAlgebra.support_coeff_mul_subset p q hm) with
      ⟨a, ha, b, hb, rfl⟩
    exact M.add_mem (hp a ha) (hq b hb)
  one_mem' m hm := by
    have h0 : m = 0 := Finset.mem_singleton.mp (AddMonoidAlgebra.support_coeff_one_subset hm)
    rw [h0]; exact M.zero_mem
  add_mem' {p q} hp hq m hm := by
    classical
    have hm' : m ∈ (p.coeff + q.coeff).support := hm
    rcases Finset.mem_union.mp (Finsupp.support_add hm') with h | h
    · exact hp m h
    · exact hq m h
  zero_mem' m hm := by
    have hm' : m ∈ (0 : Lat3 →₀ ℂ).support := hm
    simp at hm'
  neg_mem' {p} hp m hm := by
    have hm' : m ∈ (-p.coeff).support := hm
    exact hp m (by simpa using hm')

private lemma coeff_ne_zero_of_ne_zero {p : R3} (hp : p ≠ 0) : p.coeff ≠ 0 :=
  fun h => hp (by cases p; subst h; rfl)

private noncomputable def ordW (w : Lat3) (p : R3) (hp : p ≠ 0) : ℤ :=
  (p.coeff.support.image (dotZ w)).min'
    (Finset.Nonempty.image (Finsupp.support_nonempty_iff.mpr (coeff_ne_zero_of_ne_zero hp)) _)

private lemma ordW_le (w : Lat3) {p : R3} (hp : p ≠ 0) {m : Lat3} (hm : m ∈ p.coeff.support) :
    ordW w p hp ≤ dotZ w m :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hm)

private lemma le_ordW_iff (w : Lat3) {p : R3} (hp : p ≠ 0) (k : ℤ) :
    k ≤ ordW w p hp ↔ ∀ m ∈ p.coeff.support, k ≤ dotZ w m := by
  constructor
  · intro hk m hm; exact le_trans hk (ordW_le w hp hm)
  · intro h
    refine Finset.le_min' _ _ _ ?_
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
    exact h m hm

private lemma exists_min_lex_ordW (w : Lat3) {p : R3} (hp : p ≠ 0) :
    ∃ a₀ ∈ p.coeff.support, dotZ w a₀ = ordW w p hp ∧
      ∀ a ∈ p.coeff.support, dotZ w a = ordW w p hp → toLex a₀ ≤ toLex a := by
  let S : Finset (Lex Lat3) :=
    (p.coeff.support.filter fun a => dotZ w a = ordW w p hp).image toLex
  have hne : S.Nonempty := by
    have hmem : ordW w p hp ∈ p.coeff.support.image (dotZ w) := Finset.min'_mem _ _
    rcases Finset.mem_image.mp hmem with ⟨a, ha, hda⟩
    exact ⟨toLex a, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha, hda⟩)⟩
  let x₀ : Lex Lat3 := S.min' hne
  have hx₀ : x₀ ∈ S := Finset.min'_mem S hne
  rcases Finset.mem_image.mp hx₀ with ⟨a₀, ha₀, hxa⟩
  rcases Finset.mem_filter.mp ha₀ with ⟨ha₀s, ha₀d⟩
  refine ⟨a₀, ha₀s, ha₀d, fun a has had => ?_⟩
  rw [hxa]
  exact Finset.min'_le S (toLex a) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨has, had⟩))

private lemma ordW_mul (w : Lat3) {p q : R3} (hp : p ≠ 0) (hq : q ≠ 0) :
    let _ : IsDomain R3 := isDomain_R3
    ordW w (p * q) (mul_ne_zero hp hq) = ordW w p hp + ordW w q hq := by
  classical
  let _ : IsDomain R3 := isDomain_R3
  apply le_antisymm
  · rcases exists_min_lex_ordW w hp with ⟨a₀, ha₀, hda₀, hlex_a⟩
    rcases exists_min_lex_ordW w hq with ⟨b₀, hb₀, hdb₀, hlex_b⟩
    suffices hmem : a₀ + b₀ ∈ (p * q).coeff.support by
      simpa [dotZ_add, hda₀, hdb₀] using ordW_le w (mul_ne_zero hp hq) hmem
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul]
    have heq : (p.coeff.sum fun a pa => q.coeff.sum fun b qb =>
        if a + b = a₀ + b₀ then pa * qb else 0) = p.coeff a₀ * q.coeff b₀ := by
      rw [Finsupp.sum, Finset.sum_eq_single a₀]
      · rw [Finsupp.sum, Finset.sum_eq_single b₀]
        · simp
        · intro b _ hne
          have hab : a₀ + b ≠ a₀ + b₀ := fun h => hne (add_left_cancel h)
          simp [hab]
        · intro h; exact absurd hb₀ h
      · intro a has hne
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun b hbs => ?_
        split_ifs with hab
        · exfalso
          have h1 : ordW w p hp ≤ dotZ w a := ordW_le w hp has
          have h2 : ordW w q hq ≤ dotZ w b := ordW_le w hq hbs
          have h3 : dotZ w a + dotZ w b = ordW w p hp + ordW w q hq := by
            rw [← dotZ_add, hab, dotZ_add, hda₀, hdb₀]
          have hlt_a : toLex a₀ < toLex a :=
            lt_of_le_of_ne (hlex_a a has (by omega)) (fun h => hne (toLex.injective h.symm))
          have hle_b : toLex b₀ ≤ toLex b := hlex_b b hbs (by omega)
          have hlt_ab : toLex (a₀ + b₀) < toLex (a + b) := add_lt_add_of_lt_of_le hlt_a hle_b
          exact ne_of_lt hlt_ab (congrArg toLex hab).symm
        · rfl
      · intro h; exact absurd ha₀ h
    change (p.coeff.sum fun a pa => q.coeff.sum fun b qb =>
        if a + b = a₀ + b₀ then pa * qb else 0) ≠ 0
    rw [heq]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ha₀) (Finsupp.mem_support_iff.mp hb₀)
  · rw [le_ordW_iff]
    intro m hm
    rcases Finset.mem_image₂.mp (AddMonoidAlgebra.support_coeff_mul_subset p q hm) with
      ⟨a, ha, b, hb, rfl⟩
    rw [dotZ_add]
    exact add_le_add (ordW_le w hp ha) (ordW_le w hq hb)

private lemma ordW_pow (w : Lat3) {c : R3} (hc : c ≠ 0) (n : ℕ) :
    let _ : IsDomain R3 := isDomain_R3
    ordW w (c ^ n) (pow_ne_zero n hc) = (n : ℤ) * ordW w c hc := by
  let _ : IsDomain R3 := isDomain_R3
  induction n with
  | zero =>
    simp only [pow_zero, CharP.cast_eq_zero, zero_mul]
    apply le_antisymm
    · have h0 : (0 : Lat3) ∈ (1 : R3).coeff.support := by
        rw [Finsupp.mem_support_iff]
        change (Finsupp.single (0 : Lat3) (1 : ℂ)) 0 ≠ 0
        simp
      simpa [dotZ_zero] using ordW_le w (pow_ne_zero 0 hc) h0
    · rw [le_ordW_iff]
      intro m hm
      rw [Finset.mem_singleton.mp (AddMonoidAlgebra.support_coeff_one_subset hm), dotZ_zero]
  | succ n ih =>
    have hcn : c ^ n ≠ 0 := pow_ne_zero n hc
    have hmul : ordW w (c ^ n * c) (mul_ne_zero hcn hc) = ordW w (c ^ n) hcn + ordW w c hc :=
      ordW_mul w hcn hc
    simp only [pow_succ, hmul, ih]
    push_cast; ring

private lemma dotZ_nonneg_of_monic_eval {M : AddSubmonoid Lat3} (w : Lat3)
    (hw : ∀ m ∈ M, 0 ≤ dotZ w m) (c : R3)
    (P : Polynomial (monSubring M)) (hPm : P.Monic)
    (hPc : Polynomial.eval₂ (monSubring M).subtype c P = 0) :
    ∀ m ∈ c.coeff.support, 0 ≤ dotZ w m := by
  classical
  let _ : IsDomain R3 := isDomain_R3
  by_cases hc : c = 0
  · subst hc; simp
  · rw [← le_ordW_iff w hc 0]
    by_contra hge
    have hlt : ordW w c hc < 0 := lt_of_not_ge hge
    let d : ℕ := P.natDegree
    have hsum : c ^ d = - ∑ i ∈ Finset.range d, ((P.coeff i : monSubring M) : R3) * c ^ i := by
      have hexp : Polynomial.eval₂ (monSubring M).subtype c P =
          ∑ i ∈ Finset.range (d + 1), ((P.coeff i : monSubring M) : R3) * c ^ i := by
        rw [Polynomial.eval₂_eq_sum_range]; rfl
      rw [Finset.sum_range_succ, show P.coeff d = 1 from hPm.leadingCoeff] at hexp
      simp only [OneMemClass.coe_one, one_mul] at hexp
      exact eq_neg_of_add_eq_zero_right (hexp.symm.trans hPc)
    have hbig : ∀ m ∈ (c ^ d).coeff.support, (d : ℤ) * ordW w c hc + 1 ≤ dotZ w m := by
      intro m hm
      have hex_i : ∃ i ∈ Finset.range d,
          m ∈ (((P.coeff i : monSubring M) : R3) * c ^ i).coeff.support := by
        rw [Finsupp.mem_support_iff, hsum] at hm
        have hsum_c : ∀ S : Finset ℕ,
            (∑ i ∈ S, ((P.coeff i : monSubring M) : R3) * c ^ i).coeff m =
              ∑ i ∈ S, (((P.coeff i : monSubring M) : R3) * c ^ i).coeff m := by
          intro S
          induction S using Finset.induction_on with
          | empty => rfl
          | insert a S ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
        have hneg : (-(∑ i ∈ Finset.range d,
            ((P.coeff i : monSubring M) : R3) * c ^ i)).coeff m =
            -((∑ i ∈ Finset.range d, ((P.coeff i : monSubring M) : R3) * c ^ i).coeff m) := rfl
        rw [hneg, neg_ne_zero, hsum_c] at hm
        rcases Finset.exists_ne_zero_of_sum_ne_zero hm with ⟨i, hi, hne⟩
        exact ⟨i, hi, Finsupp.mem_support_iff.mpr hne⟩
      rcases hex_i with ⟨i, hi, hmi⟩
      have hne_r : ((P.coeff i : monSubring M) : R3) ≠ 0 := fun hr => by simp [hr] at hmi
      have hne_ci : c ^ i ≠ 0 := pow_ne_zero i hc
      have hle1 : ordW w (((P.coeff i : monSubring M) : R3) * c ^ i)
          (mul_ne_zero hne_r hne_ci) ≤ dotZ w m := ordW_le w _ hmi
      rw [ordW_mul w hne_r hne_ci, ordW_pow w hc i] at hle1
      have hr0 : 0 ≤ ordW w ((P.coeff i : monSubring M) : R3) hne_r :=
        (le_ordW_iff w hne_r 0).mpr fun u hu => hw u ((P.coeff i).2 u hu)
      have hid : (i : ℤ) < (d : ℤ) := by exact_mod_cast Finset.mem_range.mp hi
      have hmul_lt : (d : ℤ) * ordW w c hc < (i : ℤ) * ordW w c hc :=
        mul_lt_mul_of_neg_right hid hlt
      omega
    have hle2 : (d : ℤ) * ordW w c hc + 1 ≤ ordW w (c ^ d) (pow_ne_zero d hc) :=
      (le_ordW_iff w (pow_ne_zero d hc) _).mpr hbig
    rw [ordW_pow w hc d] at hle2
    omega

private lemma isIntegrallyClosed_monSubring (M : AddSubmonoid Lat3)
    (hfac : ∃ F : Finset Lat3, ∀ m : Lat3, m ∈ M ↔ ∀ w ∈ F, 0 ≤ dotZ w m) :
    let _ : IsDomain R3 := isDomain_R3
    IsIntegrallyClosed (monSubring M) := by
  let _ : IsDomain R3 := isDomain_R3
  have _ : IsIntegrallyClosed R3 := isIntegrallyClosed_R3
  rcases hfac with ⟨F, hF⟩
  rw [isIntegrallyClosed_iff (FractionRing (monSubring M))]
  intro x ⟨P, hPm, hPx⟩
  obtain ⟨⟨a, s⟩, rfl⟩ : ∃ p : monSubring M × nonZeroDivisors (monSubring M),
      IsLocalization.mk' (FractionRing (monSubring M)) p.1 p.2 = x :=
    IsLocalization.mk'_surjective (nonZeroDivisors (monSubring M)) x
  let sM : monSubring M := s.1
  have hs0 : (sM.1 : R3) ≠ 0 := fun h0 =>
    mem_nonZeroDivisors_iff_ne_zero.mp s.2 (Subtype.ext h0)
  let d : ℕ := P.natDegree
  have hclearM : ∑ i ∈ Finset.range (d + 1),
      P.coeff i * a ^ i * (s : monSubring M) ^ (d - i) = 0 := by
    let FM := FractionRing (monSubring M)
    apply IsFractionRing.injective (monSubring M) FM
    rw [map_zero, map_sum]
    have hmul : algebraMap (monSubring M) FM ((s : monSubring M) ^ d) *
        Polynomial.eval₂ (algebraMap (monSubring M) FM) (IsLocalization.mk' FM a s) P = 0 := by
      rw [hPx, mul_zero]
    rw [← hmul, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hmk : algebraMap (monSubring M) FM (s : monSubring M) * IsLocalization.mk' FM a s =
        algebraMap (monSubring M) FM a := IsLocalization.mk'_spec' FM a s
    have hmkp : algebraMap (monSubring M) FM (s : monSubring M) ^ i *
        IsLocalization.mk' FM a s ^ i = algebraMap (monSubring M) FM a ^ i := by
      rw [← mul_pow, hmk]
    have hsd : (s : monSubring M) ^ d = (s : monSubring M) ^ (d - i) * (s : monSubring M) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hid]
    simp only [map_mul, map_pow]
    calc (algebraMap (monSubring M) FM (P.coeff i) * algebraMap (monSubring M) FM a ^ i) *
            algebraMap (monSubring M) FM s ^ (d - i)
        = algebraMap (monSubring M) FM (P.coeff i) *
            (algebraMap (monSubring M) FM s ^ i * IsLocalization.mk' FM a s ^ i) *
            algebraMap (monSubring M) FM s ^ (d - i) := by rw [hmkp]
      _ = (algebraMap (monSubring M) FM s ^ (d - i) * algebraMap (monSubring M) FM s ^ i) *
            (algebraMap (monSubring M) FM (P.coeff i) * IsLocalization.mk' FM a s ^ i) := by ring
      _ = algebraMap (monSubring M) FM s ^ d *
            (algebraMap (monSubring M) FM (P.coeff i) * IsLocalization.mk' FM a s ^ i) := by
          rw [← map_pow, ← map_pow, ← map_mul, ← hsd, map_pow]
  have hclearR : ∑ i ∈ Finset.range (d + 1),
      (P.coeff i).1 * a.1 ^ i * sM.1 ^ (d - i) = (0 : R3) := by
    have h1 := congrArg Subtype.val hclearM
    simpa only [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, Subring.coe_pow,
      ZeroMemClass.coe_zero] using h1
  let sR : nonZeroDivisors R3 := ⟨sM.1, mem_nonZeroDivisors_of_ne_zero hs0⟩
  let xR : FractionRing R3 :=
    @IsLocalization.mk' R3 _ (nonZeroDivisors R3) (FractionRing R3) _ _ _ a.1 sR
  have hsu : IsUnit (algebraMap R3 (FractionRing R3) sM.1) :=
    IsLocalization.map_units (FractionRing R3) sR
  have hR : IsIntegral R3 xR := by
    refine ⟨P.map (monSubring M).subtype, hPm.map _, ?_⟩
    apply (hsu.pow d).mul_left_cancel
    rw [mul_zero, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    have h0 : algebraMap R3 (FractionRing R3)
        (∑ i ∈ Finset.range (d + 1), (P.coeff i).1 * a.1 ^ i * sM.1 ^ (d - i)) = 0 := by
      rw [hclearR, map_zero]
    rw [← h0, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hmkp : algebraMap R3 (FractionRing R3) sM.1 ^ i * xR ^ i =
        algebraMap R3 (FractionRing R3) a.1 ^ i := by
      rw [← mul_pow]
      exact congrArg (· ^ i)
        (@IsLocalization.mk'_spec' R3 _ (nonZeroDivisors R3) (FractionRing R3) _ _ _ a.1 sR)
    have hsd : sM.1 ^ d = sM.1 ^ (d - i) * sM.1 ^ i := by rw [← pow_add, Nat.sub_add_cancel hid]
    simp only [map_mul, map_pow, RingHom.comp_apply, Subring.coe_subtype]
    calc algebraMap R3 (FractionRing R3) sM.1 ^ d *
            (algebraMap R3 (FractionRing R3) (P.coeff i).1 * xR ^ i)
        = (algebraMap R3 (FractionRing R3) sM.1 ^ (d - i) *
            algebraMap R3 (FractionRing R3) sM.1 ^ i) *
            (algebraMap R3 (FractionRing R3) (P.coeff i).1 * xR ^ i) := by
          rw [← map_pow (algebraMap R3 (FractionRing R3)) sM.1 d, hsd, map_mul, map_pow, map_pow]
      _ = algebraMap R3 (FractionRing R3) (P.coeff i).1 *
            (algebraMap R3 (FractionRing R3) sM.1 ^ i * xR ^ i) *
            algebraMap R3 (FractionRing R3) sM.1 ^ (d - i) := by ring
      _ = _ := by rw [hmkp]
  rcases (isIntegrallyClosed_iff (FractionRing R3)).mp inferInstance hR with ⟨c, hc⟩
  have hacR : a.1 = c * sM.1 := by
    apply IsFractionRing.injective R3 (FractionRing R3)
    rw [map_mul, hc]
    exact (@IsLocalization.mk'_spec R3 _ (nonZeroDivisors R3) (FractionRing R3) _ _ _ a.1 sR).symm
  have hPc : Polynomial.eval₂ (monSubring M).subtype c P = 0 := by
    have hmul : Polynomial.eval₂ (monSubring M).subtype c P * sM.1 ^ d = 0 := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_mul, ← hclearR]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsd : sM.1 ^ d = sM.1 ^ i * sM.1 ^ (d - i) := by rw [← pow_add, Nat.add_sub_cancel' hid]
      rw [hacR, mul_pow, Subring.coe_subtype]
      conv_lhs => rw [hsd]
      ring
    exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero d hs0)
  have hcM : c ∈ monSubring M := by
    intro m hm
    rw [hF]
    intro w hw
    exact dotZ_nonneg_of_monic_eval w (fun u hu => (hF u).mp hu w hw) c P hPm hPc m hm
  refine ⟨⟨c, hcM⟩, ?_⟩
  have hac : a = ⟨c, hcM⟩ * s := Subtype.ext hacR
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, hac]

end SaturatedMonoidNormality

section ChartMonoidSaturation

private def chartGen (s₁ s₂ : Fin 3 → Bool) : Fin 6 → Lat3
  | 0 => ![signZ (s₁ 0), 0, 0]
  | 1 => ![0, signZ (s₁ 1), 0]
  | 2 => ![0, 0, signZ (s₁ 2)]
  | 3 => ![0, -signZ (s₂ 0), signZ (s₂ 0)]
  | 4 => ![signZ (s₂ 1), signZ (s₂ 1), 0]
  | 5 => ![0, signZ (s₂ 2), 0]

private def chartMonoid (s₁ s₂ : Fin 3 → Bool) : AddSubmonoid Lat3 :=
  AddSubmonoid.closure (Set.range (chartGen s₁ s₂))

private lemma chartGen_mem (s₁ s₂ : Fin 3 → Bool) (i : Fin 6) :
    chartGen s₁ s₂ i ∈ chartMonoid s₁ s₂ :=
  AddSubmonoid.subset_closure ⟨i, rfl⟩

private lemma chartGen_not (s₁ s₂ : Fin 3 → Bool) (i : Fin 6) :
    chartGen (fun r => !(s₁ r)) (fun r => !(s₂ r)) i = -chartGen s₁ s₂ i := by
  fin_cases i <;> ext r <;> fin_cases r <;> simp [chartGen, signZ_not]

private lemma mem_chartMonoid_not (s₁ s₂ : Fin 3 → Bool) (m : Lat3) :
    m ∈ chartMonoid (fun r => !(s₁ r)) (fun r => !(s₂ r)) ↔ -m ∈ chartMonoid s₁ s₂ := by
  have hsub : ∀ a b : Fin 3 → Bool, ∀ u ∈ chartMonoid a b,
      -u ∈ chartMonoid (fun r => !(a r)) (fun r => !(b r)) := by
    intro a b u hu
    refine AddSubmonoid.closure_induction ?_ (by simp) ?_ hu
    · rintro _ ⟨i, rfl⟩
      have h := chartGen_mem (fun r => !(a r)) (fun r => !(b r)) i
      rwa [chartGen_not] at h
    · intro x y _ _ hx hy
      rw [neg_add]
      exact AddSubmonoid.add_mem _ hx hy
  constructor
  · intro hm
    have h := hsub _ _ m hm
    simpa [Bool.not_not] using h
  · intro hm
    simpa using hsub s₁ s₂ (-m) hm

private lemma nsmul_gen_mem (s₁ s₂ : Fin 3 → Bool) (c : Fin 6 → ℕ) :
    (∑ i : Fin 6, (c i : ℤ) • chartGen s₁ s₂ i) ∈ chartMonoid s₁ s₂ := by
  refine sum_mem fun i _ => ?_
  rw [natCast_zsmul]
  exact nsmul_mem (chartGen_mem s₁ s₂ i) (c i)

private lemma dotZ_simp (a b c : ℤ) (m : Lat3) :
    dotZ ![a, b, c] m = a * m 0 + b * m 1 + c * m 2 := rfl

private lemma exists_nat_combo_of_facets_pos (a₀ a₂ b₀ b₁ : Bool) :
    ∃ F : Finset Lat3,
      (∀ i : Fin 6, ∀ w ∈ F,
        0 ≤ dotZ w (chartGen ![a₀, true, a₂] ![b₀, b₁, true] i)) ∧
      (∀ m : Lat3, (∀ w ∈ F, 0 ≤ dotZ w m) →
        ∃ c₀ c₁ c₂ c₃ c₄ : ℕ,
          m 0 = (c₀ : ℤ) * signZ a₀ + (c₄ : ℤ) * signZ b₁ ∧
          m 1 = (c₁ : ℤ) + (c₄ : ℤ) * signZ b₁ - (c₃ : ℤ) * signZ b₀ ∧
          m 2 = (c₂ : ℤ) * signZ a₂ + (c₃ : ℤ) * signZ b₀) := by
  classical
  let xDom : Finset Lat3 := if a₀ = b₁ then {![signZ a₀, 0, 0]} else ∅
  let zDom : Finset Lat3 := if a₂ = b₀ then {![0, 0, signZ a₂]} else ∅
  by_cases hunb : (a₀ = true ∧ b₁ = false) ∨ (a₂ = false ∧ b₀ = true)
  · refine ⟨xDom ∪ zDom, ?_, ?_⟩
    · intro i w hw
      fin_cases i <;>
        (cases a₀ <;> cases a₂ <;> cases b₀ <;> cases b₁ <;>
          simp [xDom, zDom] at hw <;>
          (rcases hw with rfl | rfl <;> simp [chartGen, dotZ, signZ]))
    · intro m hm
      rcases hunb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hz : ∃ c₂ c₃ : ℕ, m 2 = (c₂ : ℤ) * signZ a₂ + (c₃ : ℤ) * signZ b₀ := by
          cases a₂ <;> cases b₀
          · have h := hm ![0, 0, -1] (by simp [zDom, signZ])
            simp only [dotZ_simp] at h
            exact ⟨(-m 2).toNat, 0, by simp [signZ]; omega⟩
          · exact ⟨(-m 2).toNat, (m 2).toNat, by simp [signZ]; omega⟩
          · exact ⟨(m 2).toNat, (-m 2).toNat, by simp [signZ]; omega⟩
          · have h := hm ![0, 0, 1] (by simp [zDom, signZ])
            simp only [dotZ_simp] at h
            exact ⟨(m 2).toNat, 0, by simp [signZ]; omega⟩
        rcases hz with ⟨c₂, c₃, hz⟩
        let c₄ : ℕ := max (-m 0).toNat (-m 1 - (c₃ : ℤ) * signZ b₀).toNat
        have hc₄x : -m 0 ≤ (c₄ : ℤ) := by
          have : (-m 0).toNat ≤ c₄ := le_max_left _ _; omega
        have hc₄y : -m 1 - (c₃ : ℤ) * signZ b₀ ≤ (c₄ : ℤ) := by
          have : (-m 1 - (c₃ : ℤ) * signZ b₀).toNat ≤ c₄ := le_max_right _ _; omega
        have hsF : signZ false = -1 := rfl
        exact ⟨(m 0 + (c₄ : ℤ)).toNat, (m 1 + (c₄ : ℤ) + (c₃ : ℤ) * signZ b₀).toNat,
          c₂, c₃, c₄, by change m 0 = ↑((m 0 + (c₄ : ℤ)).toNat) * 1 + (c₄ : ℤ) * (-1); omega,
          by rw [hsF]; omega, hz⟩
      · have hx : ∃ c₀ c₄ : ℕ, m 0 = (c₀ : ℤ) * signZ a₀ + (c₄ : ℤ) * signZ b₁ := by
          cases a₀ <;> cases b₁
          · have h := hm ![-1, 0, 0] (by simp [xDom, signZ])
            simp only [dotZ_simp] at h
            exact ⟨(-m 0).toNat, 0, by simp [signZ]; omega⟩
          · exact ⟨(-m 0).toNat, (m 0).toNat, by simp [signZ]; omega⟩
          · exact ⟨(m 0).toNat, (-m 0).toNat, by simp [signZ]; omega⟩
          · have h := hm ![1, 0, 0] (by simp [xDom, signZ])
            simp only [dotZ_simp] at h
            exact ⟨(m 0).toNat, 0, by simp [signZ]; omega⟩
        rcases hx with ⟨c₀, c₄, hx⟩
        let c₃ : ℕ := max (m 2).toNat ((c₄ : ℤ) * signZ b₁ - m 1).toNat
        have hc₃z : m 2 ≤ (c₃ : ℤ) := by
          have : (m 2).toNat ≤ c₃ := le_max_left _ _; omega
        have hc₃y : (c₄ : ℤ) * signZ b₁ - m 1 ≤ (c₃ : ℤ) := by
          have : ((c₄ : ℤ) * signZ b₁ - m 1).toNat ≤ c₃ := le_max_right _ _; omega
        have hsT : signZ true = 1 := rfl
        exact ⟨c₀, (m 1 - (c₄ : ℤ) * signZ b₁ + (c₃ : ℤ)).toNat,
          ((c₃ : ℤ) - m 2).toNat, c₃, c₄, hx, by rw [hsT]; omega,
          by change m 2 = ↑(((c₃ : ℤ) - m 2).toNat) * (-1) + (c₃ : ℤ) * 1; omega⟩
  · let xL : Finset ℤ :=
      if b₁ = true then (if a₀ = true then {0} else {0, 1}) else {1}
    let zL : Finset ℤ :=
      if b₀ = true then {-1} else (if a₂ = true then {0, -1} else {0})
    let yFac : Finset Lat3 :=
      xL.biUnion fun u => zL.image fun v => ![-u, 1, -v]
    refine ⟨(xDom ∪ zDom) ∪ yFac, ?_, ?_⟩
    · intro i w hw
      have hcases : (a₀ = true ∧ b₁ = true ∨ a₀ = false ∧ b₁ = true ∨ a₀ = false ∧ b₁ = false) ∧
          (a₂ = true ∧ b₀ = true ∨ a₂ = true ∧ b₀ = false ∨ a₂ = false ∧ b₀ = false) := by
        cases a₀ <;> cases b₁ <;> cases a₂ <;> cases b₀ <;> simp at hunb ⊢
      rcases hcases with ⟨hxC, hzC⟩
      rcases Finset.mem_union.mp hw with hxz | hy
      · fin_cases i <;>
          (rcases hxC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hzC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [xDom, zDom] at hxz <;>
            (try rcases hxz with rfl | rfl) <;>
            simp [chartGen, dotZ, signZ])
      · rcases Finset.mem_biUnion.mp hy with ⟨u, hu, hy'⟩
        rcases Finset.mem_image.mp hy' with ⟨v, hv, rfl⟩
        have hu' : (a₀ = true ∧ b₁ = true ∧ u = 0) ∨
            (a₀ = false ∧ b₁ = true ∧ (u = 0 ∨ u = 1)) ∨
            (a₀ = false ∧ b₁ = false ∧ u = 1) := by
          rcases hxC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [xL] at hu ⊢ <;> exact hu
        have hv' : (a₂ = true ∧ b₀ = true ∧ v = -1) ∨
            (a₂ = true ∧ b₀ = false ∧ (v = 0 ∨ v = -1)) ∨
            (a₂ = false ∧ b₀ = false ∧ v = 0) := by
          rcases hzC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [zL] at hv ⊢ <;> exact hv
        fin_cases i <;>
          (rcases hu' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            rcases hv' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            simp [chartGen, dotZ, signZ])
    · intro m hm
      have hxC : ∃ c₀ c₄ : ℕ, m 0 = (c₀ : ℤ) * signZ a₀ + (c₄ : ℤ) * signZ b₁ ∧
          ∃ u ∈ xL, (c₄ : ℤ) * signZ b₁ = u * m 0 := by
        cases a₀ <;> cases b₁
        · have h := hm ![-1, 0, 0] (by simp [xDom, signZ])
          simp only [dotZ_simp] at h
          exact ⟨0, (-m 0).toNat, by simp [signZ]; omega, 1, by simp [xL], by simp [signZ]; omega⟩
        · by_cases h0 : 0 ≤ m 0
          · exact ⟨0, (m 0).toNat, by simp [signZ]; omega, 1, by simp [xL],
              by simp [signZ]; omega⟩
          · exact ⟨(-m 0).toNat, 0, by simp [signZ]; omega, 0, by simp [xL], by simp⟩
        · exfalso; exact hunb (Or.inl ⟨rfl, rfl⟩)
        · have h := hm ![1, 0, 0] (by simp [xDom, signZ])
          simp only [dotZ_simp] at h
          exact ⟨(m 0).toNat, 0, by simp [signZ]; omega, 0, by simp [xL], by simp⟩
      have hzC : ∃ c₂ c₃ : ℕ, m 2 = (c₂ : ℤ) * signZ a₂ + (c₃ : ℤ) * signZ b₀ ∧
          ∃ v ∈ zL, -(c₃ : ℤ) * signZ b₀ = v * m 2 := by
        cases a₂ <;> cases b₀
        · have h := hm ![0, 0, -1] (by simp [zDom, signZ])
          simp only [dotZ_simp] at h
          exact ⟨(-m 2).toNat, 0, by simp [signZ]; omega, 0, by simp [zL], by simp⟩
        · exfalso; exact hunb (Or.inr ⟨rfl, rfl⟩)
        · by_cases h2 : 0 ≤ m 2
          · exact ⟨(m 2).toNat, 0, by simp [signZ]; omega, 0, by simp [zL], by simp⟩
          · exact ⟨0, (-m 2).toNat, by simp [signZ]; omega, -1, by simp [zL],
              by simp [signZ]; omega⟩
        · have h := hm ![0, 0, 1] (by simp [zDom, signZ])
          simp only [dotZ_simp] at h
          exact ⟨0, (m 2).toNat, by simp [signZ]; omega, -1, by simp [zL], by simp [signZ]; omega⟩
      rcases hxC with ⟨c₀, c₄, hx, u, hu, hux⟩
      rcases hzC with ⟨c₂, c₃, hz, v, hv, hvz⟩
      have hy : 0 ≤ dotZ ![-u, 1, -v] m :=
        hm ![-u, 1, -v] (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image_of_mem _ hv⟩))
      rw [dotZ_simp] at hy
      have hc₁ : 0 ≤ m 1 - (c₄ : ℤ) * signZ b₁ + (c₃ : ℤ) * signZ b₀ := by linarith
      exact ⟨c₀, (m 1 - (c₄ : ℤ) * signZ b₁ + (c₃ : ℤ) * signZ b₀).toNat, c₂, c₃, c₄,
        hx, by omega, hz⟩

private lemma chartMonoid_has_facets (s₁ s₂ : Fin 3 → Bool) :
    ∃ F : Finset Lat3, ∀ m : Lat3, m ∈ chartMonoid s₁ s₂ ↔ ∀ w ∈ F, 0 ≤ dotZ w m := by
  classical
  by_cases h12 : s₁ 1 = s₂ 2
  · cases hs : s₁ 1
    · have hs₂ : s₂ 2 = false := h12.symm.trans hs
      have hpos : (fun r => !(s₁ r)) = ![!(s₁ 0), true, !(s₁ 2)] := by
        ext r; fin_cases r <;> simp [hs]
      have hpos2 : (fun r => !(s₂ r)) = ![!(s₂ 0), !(s₂ 1), true] := by
        ext r; fin_cases r <;> simp [hs₂]
      rcases exists_nat_combo_of_facets_pos (!(s₁ 0)) (!(s₁ 2)) (!(s₂ 0)) (!(s₂ 1)) with
        ⟨F, hFgen, hFmem⟩
      refine ⟨F.image fun w => -w, fun m => ?_⟩
      constructor
      · intro hm
        have hm' : -m ∈ chartMonoid ![!(s₁ 0), true, !(s₁ 2)] ![!(s₂ 0), !(s₂ 1), true] := by
          rw [← hpos, ← hpos2, mem_chartMonoid_not, neg_neg]; exact hm
        intro w' hw'
        rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
        rw [dotZ_neg_left, ← dotZ_neg_right]
        refine AddSubmonoid.closure_induction ?_ (by simp [dotZ_zero]) ?_ hm'
        · rintro _ ⟨i, rfl⟩; exact hFgen i w hw
        · intro x y _ _ hx hy; rw [dotZ_add]; omega
      · intro hm
        have hm' : ∀ w ∈ F, 0 ≤ dotZ w (-m) := by
          intro w hw
          have h := hm (-w) (Finset.mem_image_of_mem _ hw)
          rwa [dotZ_neg_left, ← dotZ_neg_right] at h
        rcases hFmem (-m) hm' with ⟨c₀, c₁, c₂, c₃, c₄, hx, hy, hz⟩
        have hsum : -m = ∑ i : Fin 6, (![c₀, c₁, c₂, c₃, c₄, 0] i : ℤ) •
            chartGen ![!(s₁ 0), true, !(s₁ 2)] ![!(s₂ 0), !(s₂ 1), true] i := by
          have hs1 : signZ true = 1 := rfl
          ext r
          simp only [Fin.sum_univ_six, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          fin_cases r
          · dsimp [chartGen]; simp only [Pi.neg_apply] at hx ⊢; linarith
          · dsimp [chartGen]; simp only [hs1, Pi.neg_apply] at hy ⊢; linarith
          · dsimp [chartGen]; simp only [Pi.neg_apply] at hz ⊢; linarith
        have hmem : -m ∈ chartMonoid (fun r => !(s₁ r)) (fun r => !(s₂ r)) := by
          rw [hpos, hpos2, hsum]
          exact nsmul_gen_mem _ _ _
        rwa [mem_chartMonoid_not, neg_neg] at hmem
    · have hs₂ : s₂ 2 = true := h12.symm.trans hs
      have hpos : s₁ = ![s₁ 0, true, s₁ 2] := by ext r; fin_cases r <;> simp [hs]
      have hpos2 : s₂ = ![s₂ 0, s₂ 1, true] := by ext r; fin_cases r <;> simp [hs₂]
      rw [hpos, hpos2]
      rcases exists_nat_combo_of_facets_pos (s₁ 0) (s₁ 2) (s₂ 0) (s₂ 1) with ⟨F, hFgen, hFmem⟩
      refine ⟨F, fun m => ⟨?_, ?_⟩⟩
      · intro hm w hw
        refine AddSubmonoid.closure_induction ?_ (by simp [dotZ_zero]) ?_ hm
        · rintro _ ⟨i, rfl⟩; exact hFgen i w hw
        · intro x y _ _ hx hy; rw [dotZ_add]; omega
      · intro hm
        rcases hFmem m hm with ⟨c₀, c₁, c₂, c₃, c₄, hx, hy, hz⟩
        have hsum : m = ∑ i : Fin 6, (![c₀, c₁, c₂, c₃, c₄, 0] i : ℤ) •
            chartGen ![s₁ 0, true, s₁ 2] ![s₂ 0, s₂ 1, true] i := by
          have hs1 : signZ true = 1 := rfl
          ext r
          simp only [Fin.sum_univ_six, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          fin_cases r
          · dsimp [chartGen]; linarith
          · dsimp [chartGen]; simp only [hs1]; linarith
          · dsimp [chartGen]; linarith
        rw [hsum]
        exact nsmul_gen_mem _ _ _
  · let xDom : Finset Lat3 := if s₁ 0 = s₂ 1 then {![signZ (s₁ 0), 0, 0]} else ∅
    let zDom : Finset Lat3 := if s₁ 2 = s₂ 0 then {![0, 0, signZ (s₁ 2)]} else ∅
    refine ⟨xDom ∪ zDom, fun m => ⟨?_, ?_⟩⟩
    · intro hm w hw
      refine AddSubmonoid.closure_induction ?_ (by simp [dotZ_zero]) ?_ hm
      · rintro _ ⟨i, rfl⟩
        fin_cases i <;>
          (cases h0 : s₁ 0 <;> cases h2 : s₁ 2 <;> cases k0 : s₂ 0 <;> cases k1 : s₂ 1 <;>
            simp [xDom, zDom, h0, h2, k0, k1] at hw <;>
            (try rcases hw with rfl | rfl) <;>
            simp [chartGen, dotZ, signZ, h0, h2, k0, k1])
      · intro x y _ _ hx hy; rw [dotZ_add]; omega
    · intro hm
      have hx : ∃ c₀ c₄ : ℕ, m 0 = (c₀ : ℤ) * signZ (s₁ 0) + (c₄ : ℤ) * signZ (s₂ 1) := by
        cases h0 : s₁ 0 <;> cases k1 : s₂ 1
        · have h := hm ![-1, 0, 0] (by simp [xDom, h0, k1, signZ])
          simp only [dotZ_simp] at h
          exact ⟨(-m 0).toNat, 0, by simp [signZ]; omega⟩
        · exact ⟨(-m 0).toNat, (m 0).toNat, by simp [signZ]; omega⟩
        · exact ⟨(m 0).toNat, (-m 0).toNat, by simp [signZ]; omega⟩
        · have h := hm ![1, 0, 0] (by simp [xDom, h0, k1, signZ])
          simp only [dotZ_simp] at h
          exact ⟨(m 0).toNat, 0, by simp [signZ]; omega⟩
      have hz : ∃ c₂ c₃ : ℕ, m 2 = (c₂ : ℤ) * signZ (s₁ 2) + (c₃ : ℤ) * signZ (s₂ 0) := by
        cases h2 : s₁ 2 <;> cases k0 : s₂ 0
        · have h := hm ![0, 0, -1] (by simp [zDom, h2, k0, signZ])
          simp only [dotZ_simp] at h
          exact ⟨(-m 2).toNat, 0, by simp [signZ]; omega⟩
        · exact ⟨(-m 2).toNat, (m 2).toNat, by simp [signZ]; omega⟩
        · exact ⟨(m 2).toNat, (-m 2).toNat, by simp [signZ]; omega⟩
        · have h := hm ![0, 0, 1] (by simp [zDom, h2, k0, signZ])
          simp only [dotZ_simp] at h
          exact ⟨(m 2).toNat, 0, by simp [signZ]; omega⟩
      rcases hx with ⟨c₀, c₄, hx⟩
      rcases hz with ⟨c₂, c₃, hz⟩
      let rem : ℤ := m 1 - (c₄ : ℤ) * signZ (s₂ 1) + (c₃ : ℤ) * signZ (s₂ 0)
      have hy : ∃ c₁ c₅ : ℕ, rem = (c₁ : ℤ) * signZ (s₁ 1) + (c₅ : ℤ) * signZ (s₂ 2) := by
        cases h1 : s₁ 1 <;> cases k2 : s₂ 2
        · exact absurd (h1.trans k2.symm) h12
        · exact ⟨(-rem).toNat, rem.toNat, by simp [signZ]; omega⟩
        · exact ⟨rem.toNat, (-rem).toNat, by simp [signZ]; omega⟩
        · exact absurd (h1.trans k2.symm) h12
      rcases hy with ⟨c₁, c₅, hy⟩
      have hsum : m = ∑ i : Fin 6, (![c₀, c₁, c₂, c₃, c₄, c₅] i : ℤ) • chartGen s₁ s₂ i := by
        ext r
        simp only [Fin.sum_univ_six, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        fin_cases r <;> simp [chartGen] at hx hy hz ⊢ <;> linarith
      rw [hsum]
      exact nsmul_gen_mem _ _ _

private noncomputable def phi6 (s₁ s₂ : Fin 3 → Bool) : P6 →ₐ[ℂ] R3 :=
  MvPolynomial.aeval fun i => AddMonoidAlgebra.single (chartGen s₁ s₂ i) (1 : ℂ)

private lemma range_phi6 (s₁ s₂ : Fin 3 → Bool) :
    (phi6 s₁ s₂).toRingHom.range = monSubring (chartMonoid s₁ s₂) := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    change phi6 s₁ s₂ q ∈ monSubring (chartMonoid s₁ s₂)
    induction q using MvPolynomial.induction_on with
    | C z =>
      intro m hm
      have hs : phi6 s₁ s₂ (MvPolynomial.C z) = AddMonoidAlgebra.single 0 z := by
        rw [phi6, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
        change z • AddMonoidAlgebra.single (0 : Lat3) (1 : ℂ) = _
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hs] at hm
      have hm' : m ∈ (Finsupp.single (0 : Lat3) z).support := hm
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hm')]
      exact (chartMonoid s₁ s₂).zero_mem
    | add f g hf hg =>
      rw [map_add]
      exact (monSubring (chartMonoid s₁ s₂)).add_mem hf hg
    | mul_X f i hf =>
      rw [map_mul]
      refine (monSubring (chartMonoid s₁ s₂)).mul_mem hf ?_
      intro m hm
      have hs : phi6 s₁ s₂ (MvPolynomial.X i) = AddMonoidAlgebra.single (chartGen s₁ s₂ i) 1 :=
        by simp [phi6]
      rw [hs] at hm
      have hm' : m ∈ (Finsupp.single (chartGen s₁ s₂ i) (1 : ℂ)).support := hm
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hm')]
      exact chartGen_mem s₁ s₂ i
  · refine r3_induction (P := fun p : R3 =>
      p ∈ monSubring (chartMonoid s₁ s₂) → p ∈ (phi6 s₁ s₂).toRingHom.range)
      (fun _ => ⟨0, map_zero _⟩) ?_ p
    intro m c f hmf hc ih hp
    have hm : m ∈ chartMonoid s₁ s₂ := by
      refine hp m ?_
      rw [Finsupp.mem_support_iff]
      have hfm : f.coeff m = 0 := Finsupp.notMem_support_iff.mp hmf
      change (AddMonoidAlgebra.single m c + f).coeff m ≠ 0
      simpa [hfm] using hc
    have hf : f ∈ monSubring (chartMonoid s₁ s₂) := by
      intro u hu
      refine hp u ?_
      have hum : u ≠ m := fun h => hmf (h ▸ hu)
      rw [Finsupp.mem_support_iff] at hu ⊢
      change (AddMonoidAlgebra.single m c + f).coeff u ≠ 0
      simpa [Finsupp.single_apply, Ne.symm hum] using hu
    rcases ih hf with ⟨qf, hqf⟩
    have hmon : ∃ qm : P6, phi6 s₁ s₂ qm = AddMonoidAlgebra.single m 1 := by
      refine AddSubmonoid.closure_induction ?_ ?_ ?_ hm
      · rintro _ ⟨i, rfl⟩
        exact ⟨MvPolynomial.X i, by simp [phi6]⟩
      · exact ⟨1, by rw [map_one]; rfl⟩
      · intro x y _ _ ⟨qx, hqx⟩ ⟨qy, hqy⟩
        exact ⟨qx * qy, by rw [map_mul, hqx, hqy, AddMonoidAlgebra.single_mul_single, mul_one]⟩
    rcases hmon with ⟨qm, hqm⟩
    refine ⟨MvPolynomial.C c * qm + qf, ?_⟩
    change phi6 s₁ s₂ (MvPolynomial.C c * qm + qf) = AddMonoidAlgebra.single m c + f
    rw [map_add, map_mul, hqm]
    have hqf' : phi6 s₁ s₂ qf = f := hqf
    have hC : phi6 s₁ s₂ (MvPolynomial.C c) = AddMonoidAlgebra.single 0 c := by
      rw [phi6, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      change c • AddMonoidAlgebra.single (0 : Lat3) (1 : ℂ) = _
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hqf', hC, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

end ChartMonoidSaturation

section TorusScheme

private noncomputable abbrev S0 : Scheme := Spec (CommRingCat.of ℂ)

private noncomputable def specAlg (A : Type) [CommRing A] [Algebra ℂ A] :
    Spec (CommRingCat.of A) ⟶ S0 :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ A))

private noncomputable abbrev XTorus : Scheme := Spec (CommRingCat.of R3)

private noncomputable def pXTorus : XTorus ⟶ S0 := specAlg R3

private lemma isNormalScheme_XTorus : OMA.S_mo_14751.IsNormalScheme XTorus := by
  let _ : IsDomain R3 := isDomain_R3
  have _ : IsIntegrallyClosed R3 := isIntegrallyClosed_R3
  have _ : IsIntegral XTorus := isIntegral_of_isAffine_of_isDomain XTorus
  exact isNormalScheme_of_affine_cover XTorus fun x =>
    ⟨R3, inferInstance, isDomain_R3, isIntegrallyClosed_R3, 𝟙 XTorus, inferInstance, x, rfl⟩

private lemma isNormalVarietyOver_XTorus :
    OMA.S_mo_14751.IsNormalVarietyOver ℂ XTorus pXTorus := by
  refine ⟨isNormalScheme_XTorus, ?_, inferInstance, inferInstance⟩
  dsimp [pXTorus, specAlg]
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  change RingHom.FiniteType (algebraMap ℂ R3)
  rw [RingHom.finiteType_algebraMap]
  classical
  let G : Finset R3 :=
    (Finset.univ.image fun r : Fin 3 =>
      AddMonoidAlgebra.single (Pi.single r (1 : ℤ)) (1 : ℂ)) ∪
    (Finset.univ.image fun r : Fin 3 =>
      AddMonoidAlgebra.single (Pi.single r (-1 : ℤ)) (1 : ℂ))
  refine ⟨⟨G, ?_⟩⟩
  rw [eq_top_iff]
  intro p _
  refine r3_induction (Subalgebra.zero_mem _) ?_ p
  intro m c f _ _ hf
  refine Subalgebra.add_mem _ ?_ hf
  have hcoord : ∀ (r : Fin 3) (k : ℤ),
      AddMonoidAlgebra.single (Pi.single r k) (1 : ℂ) ∈ Algebra.adjoin ℂ (G : Set R3) := by
    intro r k
    induction k using Int.induction_on with
    | zero =>
      have h0 : (AddMonoidAlgebra.single (Pi.single r (0 : ℤ)) (1 : ℂ) : R3) = 1 := by
        simp; rfl
      rw [h0]
      exact Subalgebra.one_mem _
    | succ n ih =>
      have h1 : Pi.single (M := fun _ => ℤ) r ((n : ℤ) + 1) =
          Pi.single r (n : ℤ) + Pi.single r (1 : ℤ) := by
        simp [Pi.single_add]
      have hs : AddMonoidAlgebra.single (Pi.single r ((n : ℤ) + 1)) (1 : ℂ) =
          AddMonoidAlgebra.single (Pi.single r (n : ℤ)) 1 *
            AddMonoidAlgebra.single (Pi.single (M := fun _ => ℤ) r 1) 1 := by
        rw [AddMonoidAlgebra.single_mul_single, mul_one, h1]
      rw [hs]
      exact Subalgebra.mul_mem _ ih (Algebra.subset_adjoin (by simp [G]))
    | pred n ih =>
      have h1 : Pi.single (M := fun _ => ℤ) r (-(n : ℤ) - 1) =
          Pi.single r (-(n : ℤ)) + Pi.single r (-1 : ℤ) := by
        rw [sub_eq_add_neg, Pi.single_add]
      have hs : AddMonoidAlgebra.single (Pi.single r (-(n : ℤ) - 1)) (1 : ℂ) =
          AddMonoidAlgebra.single (Pi.single r (-(n : ℤ))) 1 *
            AddMonoidAlgebra.single (Pi.single (M := fun _ => ℤ) r (-1)) 1 := by
        rw [AddMonoidAlgebra.single_mul_single, mul_one, h1]
      rw [hs]
      exact Subalgebra.mul_mem _ ih (Algebra.subset_adjoin (by simp [G]))
  have hm : m = Pi.single 0 (m 0) + Pi.single 1 (m 1) + Pi.single 2 (m 2) := by
    ext r; fin_cases r <;> simp
  have hsingle : AddMonoidAlgebra.single m c =
      algebraMap ℂ R3 c * (AddMonoidAlgebra.single (Pi.single 0 (m 0)) 1 *
        AddMonoidAlgebra.single (Pi.single 1 (m 1)) 1 *
        AddMonoidAlgebra.single (Pi.single 2 (m 2)) 1) := by
    have hc0 : algebraMap ℂ R3 c = AddMonoidAlgebra.single 0 c := by
      rw [Algebra.algebraMap_eq_smul_one]
      change c • AddMonoidAlgebra.single (0 : Lat3) (1 : ℂ) = _
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    simp [hc0, AddMonoidAlgebra.single_mul_single, ← hm]
  rw [hsingle]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
    (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hcoord 0 _) (hcoord 1 _)) (hcoord 2 _))

private lemma isPrime_chain_P3 (k : Fin 4) :
    (Ideal.span {f : P3 | ∃ r : Fin 3, r.1 < k.1 ∧ f = MvPolynomial.X r - 1}).IsPrime := by
  let I : Ideal P3 := Ideal.span {f : P3 | ∃ r : Fin 3, r.1 < k.1 ∧ f = MvPolynomial.X r - 1}
  let Sub : Type := {r : Fin 3 // k.1 ≤ r.1}
  let ev : P3 →+* MvPolynomial Sub ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun r : Fin 3 =>
      if h : k.1 ≤ r.1 then MvPolynomial.X ⟨r, h⟩ else 1
  let liftF : MvPolynomial Sub ℂ →+* P3 :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun u : Sub => MvPolynomial.X u.1
  let qmk : P3 →+* P3 ⧸ I := Ideal.Quotient.mk I
  have hmod : qmk.comp (liftF.comp ev) = qmk := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp [ev, liftF]
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, ev, MvPolynomial.eval₂Hom_X']
      by_cases hr : k.1 ≤ r.1
      · simp [liftF, hr]
      · simp only [dif_neg hr, map_one]
        symm
        change Ideal.Quotient.mk I (MvPolynomial.X r) = Ideal.Quotient.mk I 1
        rw [Ideal.Quotient.eq]
        exact Ideal.subset_span ⟨r, lt_of_not_ge hr, rfl⟩
  have hker : I = RingHom.ker ev := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨r, hr, rfl⟩
      have hnr : ¬ k.1 ≤ r.1 := not_le.mpr hr
      simp [RingHom.mem_ker, ev, hnr]
    · intro f hf
      have h0 := RingHom.congr_fun hmod f
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.mem_ker.mp hf, map_zero, qmk] at h0
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0.symm
  change I.IsPrime
  rw [hker]
  exact RingHom.ker_isPrime ev

private lemma krullDim_XTorus : topologicalKrullDim XTorus = (3 : ℕ) := by
  let s0 : Fin 3 → Bool := fun _ => true
  let φ : P3 →+* R3 := (monChart s0).toRingHom
  have hloc : @IsLocalization.Away P3 _ prodX3 R3 _ φ.toAlgebra := monChart_isLoc s0
  have hdimP3 : ringKrullDim P3 = 3 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field ℂ]
    simp
  apply le_antisymm
  · have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) :=
      isOpenImmersion_of_away φ prodX3 hloc
    have hle : topologicalKrullDim XTorus ≤ topologicalKrullDim (Spec (CommRingCat.of P3)) :=
      (Spec.map (CommRingCat.ofHom φ)).isOpenEmbedding.isInducing.topologicalKrullDim_le
    have hspec : topologicalKrullDim (Spec (CommRingCat.of P3)) = ringKrullDim P3 :=
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim P3
    rw [hspec, hdimP3] at hle
    exact hle
  · let q : Fin 4 → PrimeSpectrum P3 := fun k =>
      ⟨Ideal.span {f : P3 | ∃ r : Fin 3, r.1 < k.1 ∧ f = MvPolynomial.X r - 1},
        isPrime_chain_P3 k⟩
    have hq_basic : ∀ k : Fin 4, prodX3 ∉ (q k).asIdeal := by
      intro k hmem
      let ev1 : P3 →+* ℂ := (MvPolynomial.aeval (fun _ : Fin 3 => (1 : ℂ))).toRingHom
      have hle : (q k).asIdeal ≤ RingHom.ker ev1 := by
        rw [Ideal.span_le]
        rintro _ ⟨r, _, rfl⟩
        simp [ev1]
      have h1 : ev1 prodX3 = 0 := hle hmem
      simp [ev1, prodX3] at h1
    have hq_lt : ∀ i : Fin 3, (q i.castSucc).asIdeal < (q i.succ).asIdeal := by
      intro i
      refine lt_of_le_of_ne ?_ ?_
      · refine Ideal.span_mono ?_
        rintro _ ⟨r, hr, rfl⟩
        exact ⟨r, Nat.lt_succ_of_lt hr, rfl⟩
      · intro heq
        have hmem : MvPolynomial.X i - 1 ∈ (q i.castSucc).asIdeal := by
          rw [heq]
          exact Ideal.subset_span ⟨i, Nat.lt_succ_self i.1, rfl⟩
        let ev2 : P3 →+* ℂ :=
          (MvPolynomial.aeval fun r : Fin 3 => if r = i then (2 : ℂ) else 1).toRingHom
        have hle : (q i.castSucc).asIdeal ≤ RingHom.ker ev2 := by
          rw [Ideal.span_le]
          rintro _ ⟨r, hr, rfl⟩
          have hne : r ≠ i := fun h => by subst h; exact Nat.lt_irrefl _ hr
          simp [ev2, hne]
        have h2 : ev2 (MvPolynomial.X i - 1) = 0 := hle hmem
        norm_num [ev2] at h2
    have hsurj : ∀ k : Fin 4, ∃ p : XTorus, Spec.map (CommRingCat.ofHom φ) p = q k := by
      intro k
      have hk : q k ∈ Set.range (Spec.map (CommRingCat.ofHom φ)) := by
        rw [range_specMap_of_isLocalization_away φ prodX3 hloc]
        exact hq_basic k
      exact hk
    choose p hp using hsurj
    let s : LTSeries (TopologicalSpace.IrreducibleCloseds XTorus) :=
      { length := 3
        toFun := fun k =>
          { carrier := closure {p (Fin.rev k)}
            isIrreducible' := (isIrreducible_singleton (x := p (Fin.rev k))).closure
            isClosed' := isClosed_closure }
        step := by
          intro i
          have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) :=
            isOpenImmersion_of_away φ prodX3 hloc
          let j : Fin 3 := ⟨2 - i.1, by omega⟩
          have hj1 : Fin.rev i.succ = j.castSucc := by ext; simp [Fin.rev, j]
          have hj2 : Fin.rev i.castSucc = j.succ := by ext; simp [Fin.rev, j]; omega
          have hrev_lt : (q (Fin.rev i.succ)).asIdeal < (q (Fin.rev i.castSucc)).asIdeal := by
            rw [hj1, hj2]; exact hq_lt j
          have hspec : Specializes (p (Fin.rev i.succ)) (p (Fin.rev i.castSucc)) := by
            have hspQ : Specializes (q (Fin.rev i.succ)) (q (Fin.rev i.castSucc)) :=
              (PrimeSpectrum.le_iff_specializes _ _).mp (le_of_lt hrev_lt)
            have hspQ' : Specializes (Spec.map (CommRingCat.ofHom φ) (p (Fin.rev i.succ)))
                (Spec.map (CommRingCat.ofHom φ) (p (Fin.rev i.castSucc))) := by
              rw [hp, hp]; exact hspQ
            exact (Spec.map (CommRingCat.ofHom φ)).isOpenEmbedding.isInducing.specializes_iff.mp
              hspQ'
          have hnsp : ¬ Specializes (p (Fin.rev i.castSucc)) (p (Fin.rev i.succ)) := by
            intro hc
            have hcQ : Specializes (q (Fin.rev i.castSucc)) (q (Fin.rev i.succ)) := by
              rw [← hp, ← hp]; exact hc.map (Spec.map (CommRingCat.ofHom φ)).base.hom.continuous
            exact not_le_of_gt hrev_lt ((PrimeSpectrum.le_iff_specializes _ _).mpr hcQ)
          change closure {p (Fin.rev i.castSucc)} < closure {p (Fin.rev i.succ)}
          refine lt_of_le_of_ne ?_ ?_
          · exact closure_minimal (Set.singleton_subset_iff.mpr hspec.mem_closure) isClosed_closure
          · intro heq
            have hmem : p (Fin.rev i.succ) ∈ closure {p (Fin.rev i.castSucc)} := by
              rw [heq]; exact subset_closure rfl
            exact hnsp (specializes_iff_mem_closure.mpr hmem) }
    have _ : Nonempty (TopologicalSpace.IrreducibleCloseds XTorus) := ⟨s.head⟩
    change (3 : WithBot ℕ∞) ≤ Order.krullDim (TopologicalSpace.IrreducibleCloseds XTorus)
    rw [Order.krullDim_eq_iSup_length]
    exact WithBot.coe_le_coe.mpr
      (le_iSup (fun t : LTSeries (TopologicalSpace.IrreducibleCloseds XTorus) =>
        (t.length : ℕ∞)) s)

end TorusScheme

section ProjectiveLine

private noncomputable abbrev GradP2 : ℕ → Submodule ℂ P2 :=
  MvPolynomial.homogeneousSubmodule (Fin 2) ℂ

private noncomputable local instance instGradP2 : GradedAlgebra GradP2 :=
  MvPolynomial.gradedAlgebra

private noncomputable def degZeroEquiv : ℂ ≃+* GradP2 0 where
  toFun z := ⟨MvPolynomial.C z, MvPolynomial.isHomogeneous_C (Fin 2) z⟩
  invFun x := MvPolynomial.constantCoeff x.1
  left_inv z := by simp
  right_inv x := by
    apply Subtype.ext
    change MvPolynomial.C (MvPolynomial.constantCoeff x.1) = x.1
    have hx : x.1.IsHomogeneous 0 := x.2
    ext d
    by_cases hd : d = 0
    · subst hd; simp [MvPolynomial.coeff_C]; rfl
    · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hd)]
      by_contra hne
      have hne' : MvPolynomial.coeff d x.1 ≠ 0 := fun h => hne h.symm
      have hw : ∑ i ∈ d.support, d i = 0 := by
        have h1 := hx hne'
        simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum] using h1
      have hd0 : d = 0 := by
        ext i
        by_cases hi : i ∈ d.support
        · have hle : d i ≤ ∑ j ∈ d.support, d j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
          exact Nat.eq_zero_of_le_zero (hw ▸ hle)
        · exact Finsupp.notMem_support_iff.mp hi
      exact hd hd0
  map_mul' a b := by apply Subtype.ext; simp
  map_add' a b := by apply Subtype.ext; simp

private noncomputable abbrev P1Scheme : Scheme := Proj GradP2

private noncomputable def pP1 : P1Scheme ⟶ S0 :=
  Proj.toSpecZero GradP2 ≫ Spec.map (CommRingCat.ofHom degZeroEquiv.toRingHom)

private lemma finiteType_GradP2 : Algebra.FiniteType (GradP2 0) P2 := by
  refine ⟨⟨{MvPolynomial.X 0, MvPolynomial.X 1}, ?_⟩⟩
  rw [eq_top_iff]
  intro f _
  refine MvPolynomial.induction_on f
    (fun z => Subalgebra.algebraMap_mem _ (degZeroEquiv z))
    (fun a b ha hb => Subalgebra.add_mem _ ha hb) ?_
  intro a i ha
  refine Subalgebra.mul_mem _ ha (Algebra.subset_adjoin ?_)
  fin_cases i <;> simp

private lemma isProper_pP1 : IsProper pP1 := by
  have _ : Algebra.FiniteType (GradP2 0) P2 := finiteType_GradP2
  have _ : IsIso (Spec.map (CommRingCat.ofHom degZeroEquiv.toRingHom)) :=
    specMap_isIso degZeroEquiv
  exact MorphismProperty.comp_mem @IsProper (Proj.toSpecZero GradP2)
    (Spec.map (CommRingCat.ofHom degZeroEquiv.toRingHom)) inferInstance inferInstance

private def idxNum (b : Bool) : Fin 2 := if b then 0 else 1
private def idxDen (b : Bool) : Fin 2 := if b then 1 else 0

private lemma homX2 (i : Fin 2) : MvPolynomial.X i ∈ GradP2 1 :=
  MvPolynomial.isHomogeneous_X ℂ i

private noncomputable abbrev AwayP1 (b : Bool) : Type :=
  HomogeneousLocalization.Away GradP2 (MvPolynomial.X (idxDen b))

private noncomputable def polyToAway (b : Bool) : P1R →+* AwayP1 b :=
  Polynomial.eval₂RingHom
    ((HomogeneousLocalization.fromZeroRingHom GradP2 _).comp degZeroEquiv.toRingHom)
    (HomogeneousLocalization.Away.mk GradP2 (homX2 (idxDen b)) 1 (MvPolynomial.X (idxNum b))
      (by simpa using homX2 (idxNum b)))

private lemma polyToAway_bijective (b : Bool) : Function.Bijective (polyToAway b) := by
  constructor
  · let ev : P2 →+* P1R :=
      (MvPolynomial.aeval fun i : Fin 2 =>
        if i = idxDen b then (1 : P1R) else Polynomial.X).toRingHom
    let dX : P2 := MvPolynomial.X (idxDen b)
    have hunit : IsUnit (ev dX) := by simp [ev, dX]
    let ret : Localization.Away dX →+* P1R :=
      IsLocalization.Away.lift (x := dX) hunit
    let vHom : AwayP1 b →+* Localization.Away dX :=
      { toFun := HomogeneousLocalization.val
        map_one' := HomogeneousLocalization.val_one
        map_mul' := fun _ _ => HomogeneousLocalization.val_mul _ _
        map_zero' := HomogeneousLocalization.val_zero
        map_add' := fun _ _ => HomogeneousLocalization.val_add _ _ }
    let lhs : AwayP1 b →+* P1R := ret.comp vHom
    have hcomp : lhs.comp (polyToAway b) = RingHom.id P1R := by
      apply Polynomial.ringHom_ext
      · intro z
        have h1 : (polyToAway b (Polynomial.C z)).val =
            Localization.mk (MvPolynomial.C z) 1 := by
          have hc : polyToAway b (Polynomial.C z) =
              ((HomogeneousLocalization.fromZeroRingHom GradP2 _).comp degZeroEquiv.toRingHom) z :=
            Polynomial.eval₂_C _ _
          rw [hc]; rfl
        change ret (polyToAway b (Polynomial.C z)).val = Polynomial.C z
        rw [h1, Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq]
        simp [ev]
      · let dPow1 : Submonoid.powers dX := ⟨dX ^ 1, 1, rfl⟩
        have h1 : (polyToAway b Polynomial.X).val =
            Localization.mk (MvPolynomial.X (idxNum b)) dPow1 := by
          simp [polyToAway, HomogeneousLocalization.Away.val_mk, dX, dPow1]
        change ret (polyToAway b Polynomial.X).val = Polynomial.X
        rw [h1, Localization.mk_eq_mk']
        dsimp only [ret, IsLocalization.Away.lift]
        rw [IsLocalization.lift_mk'_spec]
        have hne : idxNum b ≠ idxDen b := by cases b <;> simp [idxNum, idxDen]
        simp [ev, dX, dPow1, hne]
    exact Function.LeftInverse.injective (g := lhs) fun f =>
      show (lhs.comp (polyToAway b)) f = f from RingHom.congr_fun hcomp f
  · intro y
    rcases HomogeneousLocalization.Away.mk_surjective GradP2 (homX2 (idxDen b)) y with
      ⟨n, a, ha, rfl⟩
    have ha' : a ∈ GradP2 n := by simpa using ha
    classical
    let vHom : AwayP1 b →+* Localization.Away (MvPolynomial.X (idxDen b) : P2) :=
      { toFun := HomogeneousLocalization.val
        map_one' := HomogeneousLocalization.val_one
        map_mul' := fun _ _ => HomogeneousLocalization.val_mul _ _
        map_zero' := HomogeneousLocalization.val_zero
        map_add' := fun _ _ => HomogeneousLocalization.val_add _ _ }
    refine ⟨∑ d ∈ a.support,
      Polynomial.C (MvPolynomial.coeff d a) * Polynomial.X ^ (d (idxNum b)), ?_⟩
    rw [map_sum]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.Away.val_mk]
    have hval_sum :
        (∑ d ∈ a.support, polyToAway b
          (Polynomial.C (MvPolynomial.coeff d a) * Polynomial.X ^ d (idxNum b))).val =
        ∑ d ∈ a.support,
          (polyToAway b
            (Polynomial.C (MvPolynomial.coeff d a) * Polynomial.X ^ d (idxNum b))).val :=
      map_sum vHom _ _
    rw [hval_sum, Localization.mk_eq_mk', IsLocalization.eq_mk'_iff_mul_eq, Finset.sum_mul]
    conv_rhs => rw [a.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdeg : d (idxNum b) + d (idxDen b) = n := by
      have hw : ∑ i ∈ d.support, d i = n := by
        have h1 := ha' (MvPolynomial.mem_support_iff.mp hd)
        simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum] using h1
      have hsum2 : ∑ i ∈ d.support, d i = d 0 + d 1 := by
        rw [Finset.sum_subset (Finset.subset_univ d.support)
            (fun i _ hi => Finsupp.notMem_support_iff.mp hi), Fin.sum_univ_two]
      cases b <;> simp [idxNum, idxDen] <;> omega
    have hpow_val : ∀ k : ℕ,
        (polyToAway b (Polynomial.X ^ k)).val =
          IsLocalization.mk' (Localization.Away (MvPolynomial.X (idxDen b) : P2))
            (MvPolynomial.X (idxNum b) ^ k : P2)
            (⟨(MvPolynomial.X (idxDen b) : P2) ^ k, k, rfl⟩ :
              Submonoid.powers (MvPolynomial.X (idxDen b) : P2)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hX : (polyToAway b Polynomial.X).val =
            IsLocalization.mk' (Localization.Away (MvPolynomial.X (idxDen b) : P2))
              (MvPolynomial.X (idxNum b) : P2)
              (⟨(MvPolynomial.X (idxDen b) : P2) ^ 1, 1, rfl⟩ :
                Submonoid.powers (MvPolynomial.X (idxDen b) : P2)) := by
          have h1 : polyToAway b Polynomial.X =
              HomogeneousLocalization.Away.mk GradP2 (homX2 (idxDen b)) 1
                (MvPolynomial.X (idxNum b)) (by simpa using homX2 (idxNum b)) :=
            Polynomial.eval₂_X _ _
          rw [h1, HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']
        rw [pow_succ, map_mul, HomogeneousLocalization.val_mul, ih, hX, ← IsLocalization.mk'_mul]
        exact IsLocalization.mk'_eq_of_eq (by
          change ((MvPolynomial.X (idxDen b) : P2) ^ k * (MvPolynomial.X (idxDen b) : P2) ^ 1) *
              (MvPolynomial.X (idxNum b) : P2) ^ (k + 1) =
            (MvPolynomial.X (idxDen b) : P2) ^ (k + 1) *
              ((MvPolynomial.X (idxNum b) : P2) ^ k * MvPolynomial.X (idxNum b))
          simp only [pow_succ, pow_zero, one_mul])
    rw [map_mul, HomogeneousLocalization.val_mul, hpow_val]
    have hC : (polyToAway b (Polynomial.C (MvPolynomial.coeff d a))).val =
        algebraMap P2 (Localization.Away (MvPolynomial.X (idxDen b) : P2))
          (MvPolynomial.C (MvPolynomial.coeff d a)) := by
      have h1 : polyToAway b (Polynomial.C (MvPolynomial.coeff d a)) =
          ((HomogeneousLocalization.fromZeroRingHom GradP2 _).comp degZeroEquiv.toRingHom)
            (MvPolynomial.coeff d a) := Polynomial.eval₂_C _ _
      rw [h1, ← Localization.mk_one_eq_algebraMap]; rfl
    rw [hC, IsLocalization.mul_mk'_eq_mk'_of_mul]
    have hdn : (MvPolynomial.X (idxDen b) : P2) ^ n =
        (MvPolynomial.X (idxDen b) : P2) ^ d (idxNum b) *
          (MvPolynomial.X (idxDen b) : P2) ^ d (idxDen b) := by
      rw [← pow_add, hdeg]
    have hmk : IsLocalization.mk' (Localization.Away (MvPolynomial.X (idxDen b) : P2))
        (MvPolynomial.C (MvPolynomial.coeff d a) * MvPolynomial.X (idxNum b) ^ d (idxNum b) : P2)
        (⟨(MvPolynomial.X (idxDen b) : P2) ^ d (idxNum b), d (idxNum b), rfl⟩ :
          Submonoid.powers (MvPolynomial.X (idxDen b) : P2)) *
        algebraMap P2 (Localization.Away (MvPolynomial.X (idxDen b) : P2))
          ((MvPolynomial.X (idxDen b) : P2) ^ n) =
        algebraMap P2 (Localization.Away (MvPolynomial.X (idxDen b) : P2))
          (MvPolynomial.C (MvPolynomial.coeff d a) *
            MvPolynomial.X (idxNum b) ^ d (idxNum b) *
            MvPolynomial.X (idxDen b) ^ d (idxDen b)) := by
      rw [hdn, map_mul, ← mul_assoc, IsLocalization.mk'_spec, ← map_mul]
    refine hmk.trans (congrArg (algebraMap P2 _) ?_)
    rw [MvPolynomial.monomial_eq]
    change MvPolynomial.C (MvPolynomial.coeff d a) *
        MvPolynomial.X (idxNum b) ^ d (idxNum b) *
        MvPolynomial.X (idxDen b) ^ d (idxDen b) =
      MvPolynomial.C (MvPolynomial.coeff d a) * ∏ i ∈ d.support, MvPolynomial.X i ^ d i
    rw [Finset.prod_subset (Finset.subset_univ d.support)
        (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero]), Fin.prod_univ_two]
    cases b
    · change MvPolynomial.C (MvPolynomial.coeff d a) *
          MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 0 ^ d 0 = _
      ring
    · change MvPolynomial.C (MvPolynomial.coeff d a) *
          MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 = _
      exact mul_assoc _ _ _

private noncomputable def polyEquivAway (b : Bool) : P1R ≃+* AwayP1 b :=
  RingEquiv.ofBijective (polyToAway b) (polyToAway_bijective b)

private noncomputable def c1 (b : Bool) : Spec (CommRingCat.of P1R) ⟶ P1Scheme :=
  Spec.map (CommRingCat.ofHom (polyEquivAway b).symm.toRingHom) ≫
    Proj.awayι GradP2 (MvPolynomial.X (idxDen b)) (homX2 (idxDen b)) Nat.zero_lt_one

private lemma isOpenImmersion_c1 (b : Bool) : IsOpenImmersion (c1 b) := by
  have _ : IsIso (Spec.map (CommRingCat.ofHom (polyEquivAway b).symm.toRingHom)) :=
    specMap_isIso (polyEquivAway b).symm
  exact MorphismProperty.comp_mem @IsOpenImmersion
    (Spec.map (CommRingCat.ofHom (polyEquivAway b).symm.toRingHom))
    (Proj.awayι GradP2 (MvPolynomial.X (idxDen b)) (homX2 (idxDen b)) Nat.zero_lt_one)
    inferInstance inferInstance

private lemma c1_comp_pP1 (b : Bool) : c1 b ≫ pP1 = specAlg P1R := by
  dsimp [c1, pP1, specAlg]
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply RingHom.ext
  intro z
  apply (polyEquivAway b).injective
  change polyEquivAway b ((polyEquivAway b).symm
    (HomogeneousLocalization.fromZeroRingHom GradP2 _ (degZeroEquiv z))) =
    polyToAway b (Polynomial.C z)
  rw [RingEquiv.apply_symm_apply]
  simp [polyToAway]

private lemma cover_c1 (y : P1Scheme) : ∃ b : Bool, y ∈ Set.range (c1 b) := by
  have htop : (⨆ b : Bool, Proj.basicOpen GradP2 (MvPolynomial.X (idxDen b))) = ⊤ := by
    apply Proj.iSup_basicOpen_eq_top'
    · intro b; exact ⟨1, homX2 (idxDen b)⟩
    · have hft : Set.range (fun b : Bool => MvPolynomial.X (idxDen b) : Bool → P2) =
          {MvPolynomial.X 0, MvPolynomial.X 1} := by
        ext f; constructor
        · rintro ⟨b, rfl⟩; cases b <;> simp [idxDen]
        · rintro (rfl | rfl)
          · exact ⟨false, rfl⟩
          · exact ⟨true, rfl⟩
      rw [hft, eq_top_iff]
      intro f _
      refine MvPolynomial.induction_on f
        (fun z => Subalgebra.algebraMap_mem _ (degZeroEquiv z))
        (fun a b ha hb => Subalgebra.add_mem _ ha hb) ?_
      intro a i ha
      refine Subalgebra.mul_mem _ ha (Algebra.subset_adjoin ?_)
      fin_cases i <;> simp
  have hy : y ∈ (⨆ b : Bool, Proj.basicOpen GradP2 (MvPolynomial.X (idxDen b))) := by
    rw [htop]; trivial
  rcases TopologicalSpace.Opens.mem_iSup.mp hy with ⟨b, hb⟩
  refine ⟨b, ?_⟩
  have hrange : Set.range (c1 b) = (Proj.basicOpen GradP2 (MvPolynomial.X (idxDen b)) : Set _) := by
    have _ : IsIso (Spec.map (CommRingCat.ofHom (polyEquivAway b).symm.toRingHom)) :=
      specMap_isIso (polyEquivAway b).symm
    change ((Spec.map (CommRingCat.ofHom (polyEquivAway b).symm.toRingHom) ≫
      Proj.awayι GradP2 (MvPolynomial.X (idxDen b)) (homX2 (idxDen b))
        Nat.zero_lt_one).opensRange : Set P1Scheme) = _
    rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]
  rwa [hrange]

private noncomputable def j1 : Spec (CommRingCat.of R1) ⟶ P1Scheme :=
  Spec.map (CommRingCat.ofHom (polyToR1 true).toRingHom) ≫ c1 true

private lemma j1_eq_chart (b : Bool) :
    j1 = Spec.map (CommRingCat.ofHom (polyToR1 b).toRingHom) ≫ c1 b := by
  cases b
  · dsimp [j1, c1]
    let x01 : P2 := MvPolynomial.X 0 * MvPolynomial.X 1
    have hx01 : x01 ∈ GradP2 2 := SetLike.mul_mem_graded (homX2 0) (homX2 1)
    let A01 : Type := HomogeneousLocalization.Away GradP2 x01
    let f01 : Fin 2 → R1 := fun i =>
      if i = 0 then (AddMonoidAlgebra.single 1 1 : R1) else 1
    let ev01 : P2 →+* R1 := (MvPolynomial.aeval f01).toRingHom
    have he0 : ev01 (MvPolynomial.X 0) = AddMonoidAlgebra.single 1 1 :=
      MvPolynomial.aeval_X f01 0
    have he1 : ev01 (MvPolynomial.X 1) = 1 := MvPolynomial.aeval_X f01 1
    have hunit01 : IsUnit (ev01 x01) := by
      have hev : ev01 x01 = AddMonoidAlgebra.single 1 1 := by
        change ev01 (MvPolynomial.X 0 * MvPolynomial.X 1) = _
        rw [map_mul, he0, he1, mul_one]
      rw [hev]
      exact (eUnit1 1).isUnit
    let ret01 : Localization.Away x01 →+* R1 := IsLocalization.Away.lift x01 hunit01
    have hret01_mk : ∀ (num : P2) (r : R1),
        ev01 num = r * ev01 x01 →
        ret01 (IsLocalization.mk' (Localization.Away x01) num
          (⟨x01 ^ 1, 1, rfl⟩ : Submonoid.powers x01)) = r := by
      intro num r hnr
      apply hunit01.mul_right_cancel
      have h1 : ret01 (IsLocalization.mk' (Localization.Away x01) num
            (⟨x01 ^ 1, 1, rfl⟩ : Submonoid.powers x01)) *
          ret01 (algebraMap P2 (Localization.Away x01) (x01 ^ 1)) =
          ret01 (algebraMap P2 (Localization.Away x01) num) := by
        rw [← map_mul, IsLocalization.mk'_spec]
      have h1a : ret01 (algebraMap P2 (Localization.Away x01) (x01 ^ 1)) = ev01 x01 :=
        (IsLocalization.Away.lift_eq x01 hunit01 (x01 ^ 1)).trans (by rw [pow_one])
      have h1b : ret01 (algebraMap P2 (Localization.Away x01) num) = ev01 num :=
        IsLocalization.Away.lift_eq x01 hunit01 num
      rw [h1a, h1b] at h1
      exact h1.trans hnr
    let val01 : A01 →+* Localization.Away x01 :=
      { toFun := HomogeneousLocalization.val
        map_one' := HomogeneousLocalization.val_one
        map_mul' := fun _ _ => HomogeneousLocalization.val_mul _ _
        map_zero' := HomogeneousLocalization.val_zero
        map_add' := fun _ _ => HomogeneousLocalization.val_add _ _ }
    let a01ToR1 : A01 →+* R1 := ret01.comp val01
    have hpoly_C : ∀ (b : Bool) (z : ℂ),
        polyToR1 b (Polynomial.C z) = AddMonoidAlgebra.single 0 z := by
      intro b z
      rw [polyToR1, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      change z • AddMonoidAlgebra.single (0 : ℤ) (1 : ℂ) = _
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have hev_C : ∀ z : ℂ, ev01 (MvPolynomial.C z) = AddMonoidAlgebra.single 0 z := by
      intro z
      change (MvPolynomial.aeval _) (MvPolynomial.C z) = _
      rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      change z • AddMonoidAlgebra.single (0 : ℤ) (1 : ℂ) = _
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have htrue : a01ToR1.comp
        ((HomogeneousLocalization.awayMap GradP2 (homX2 0)
          (mul_comm (MvPolynomial.X 0) (MvPolynomial.X 1))).comp
          (polyEquivAway true).toRingHom) = (polyToR1 true).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro z
        change ret01 (HomogeneousLocalization.awayMap GradP2 (homX2 0)
          (mul_comm (MvPolynomial.X 0) (MvPolynomial.X 1))
          (polyEquivAway true (Polynomial.C z))).val = polyToR1 true (Polynomial.C z)
        have hv : (HomogeneousLocalization.awayMap GradP2 (homX2 0)
            (mul_comm (MvPolynomial.X 0) (MvPolynomial.X 1))
            (polyEquivAway true (Polynomial.C z))).val =
            Localization.mk (MvPolynomial.C z) 1 := by
          have hc0 : polyEquivAway true (Polynomial.C z) =
              HomogeneousLocalization.mk
                { deg := 0
                  num := degZeroEquiv z
                  den := ⟨(MvPolynomial.X 1 : P2) ^ 0, by
                    rw [pow_zero]; exact SetLike.one_mem_graded GradP2⟩
                  den_mem := (show (MvPolynomial.X 1 : P2) ^ 0 ∈
                    Submonoid.powers (MvPolynomial.X 1) from ⟨0, rfl⟩) } :=
            Polynomial.eval₂_C _ _
          rw [hc0, HomogeneousLocalization.val_awayMap_mk]
          simp [degZeroEquiv, Localization.mk_eq_mk']; rfl
        rw [hv, Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq, hpoly_C, hev_C]
      · change ret01 (HomogeneousLocalization.awayMap GradP2 (homX2 0)
          (mul_comm (MvPolynomial.X 0) (MvPolynomial.X 1))
          (polyEquivAway true Polynomial.X)).val = polyToR1 true Polynomial.X
        have hPX : polyEquivAway true Polynomial.X =
            HomogeneousLocalization.Away.mk GradP2 (homX2 1) 1 (MvPolynomial.X 0)
              (by simpa using homX2 0) := Polynomial.eval₂_X _ _
        let x01Pow1 : Submonoid.powers x01 := ⟨x01 ^ 1, 1, rfl⟩
        have hv : (HomogeneousLocalization.awayMap GradP2 (homX2 0)
            (mul_comm (MvPolynomial.X 0) (MvPolynomial.X 1))
            (polyEquivAway true Polynomial.X)).val =
            IsLocalization.mk' (Localization.Away x01) (MvPolynomial.X 0 ^ 2) x01Pow1 := by
          rw [hPX, HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk,
            Localization.mk_eq_mk']
          congr 1; simp [sq]
        have heqT : ev01 (MvPolynomial.X 0 ^ 2) =
            polyToR1 true Polynomial.X * ev01 x01 := by
          have hpX : polyToR1 true Polynomial.X = AddMonoidAlgebra.single 1 1 :=
            Polynomial.aeval_X _
          change ev01 (MvPolynomial.X 0 ^ 2) =
            polyToR1 true Polynomial.X * ev01 (MvPolynomial.X 0 * MvPolynomial.X 1)
          rw [hpX, sq, map_mul, map_mul, he0, he1, mul_one]
        rw [hv]
        exact hret01_mk _ _ heqT
    have hfalse : a01ToR1.comp
        ((HomogeneousLocalization.awayMap GradP2 (homX2 1)
          (rfl : x01 = MvPolynomial.X 0 * MvPolynomial.X 1)).comp
          (polyEquivAway false).toRingHom) = (polyToR1 false).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro z
        change ret01 (HomogeneousLocalization.awayMap GradP2 (homX2 1)
          (rfl : x01 = MvPolynomial.X 0 * MvPolynomial.X 1)
          (polyEquivAway false (Polynomial.C z))).val = polyToR1 false (Polynomial.C z)
        have hv : (HomogeneousLocalization.awayMap GradP2 (homX2 1)
            (rfl : x01 = MvPolynomial.X 0 * MvPolynomial.X 1)
            (polyEquivAway false (Polynomial.C z))).val =
            Localization.mk (MvPolynomial.C z) 1 := by
          have hc0 : polyEquivAway false (Polynomial.C z) =
              HomogeneousLocalization.mk
                { deg := 0
                  num := degZeroEquiv z
                  den := ⟨(MvPolynomial.X 0 : P2) ^ 0, by
                    rw [pow_zero]; exact SetLike.one_mem_graded GradP2⟩
                  den_mem := (show (MvPolynomial.X 0 : P2) ^ 0 ∈
                    Submonoid.powers (MvPolynomial.X 0) from ⟨0, rfl⟩) } :=
            Polynomial.eval₂_C _ _
          rw [hc0, HomogeneousLocalization.val_awayMap_mk]
          simp [degZeroEquiv, Localization.mk_eq_mk']; rfl
        rw [hv, Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq, hpoly_C, hev_C]
      · change ret01 (HomogeneousLocalization.awayMap GradP2 (homX2 1)
          (rfl : x01 = MvPolynomial.X 0 * MvPolynomial.X 1)
          (polyEquivAway false Polynomial.X)).val = polyToR1 false Polynomial.X
        have hPX : polyEquivAway false Polynomial.X =
            HomogeneousLocalization.Away.mk GradP2 (homX2 0) 1 (MvPolynomial.X 1)
              (by simpa using homX2 1) := Polynomial.eval₂_X _ _
        let x01Pow1 : Submonoid.powers x01 := ⟨x01 ^ 1, 1, rfl⟩
        have hv : (HomogeneousLocalization.awayMap GradP2 (homX2 1)
            (rfl : x01 = MvPolynomial.X 0 * MvPolynomial.X 1)
            (polyEquivAway false Polynomial.X)).val =
            IsLocalization.mk' (Localization.Away x01) (MvPolynomial.X 1 ^ 2) x01Pow1 := by
          rw [hPX, HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk,
            Localization.mk_eq_mk']
          congr 1; simp [sq]
        have heqF : ev01 (MvPolynomial.X 1 ^ 2) =
            polyToR1 false Polynomial.X * ev01 x01 := by
          have hpX : polyToR1 false Polynomial.X = AddMonoidAlgebra.single (-1) 1 :=
            Polynomial.aeval_X _
          change ev01 (MvPolynomial.X 1 ^ 2) =
            polyToR1 false Polynomial.X * ev01 (MvPolynomial.X 0 * MvPolynomial.X 1)
          rw [hpX, sq, map_mul, map_mul, he0, he1, mul_one, mul_one,
            AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]
          rfl
        rw [hv]
        exact hret01_mk _ _ heqF
    have hspecT : Spec.map (CommRingCat.ofHom (polyToR1 true).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (polyEquivAway true).symm.toRingHom) ≫
        Proj.awayι GradP2 (MvPolynomial.X (idxDen true)) (homX2 (idxDen true)) Nat.zero_lt_one =
        Spec.map (CommRingCat.ofHom a01ToR1) ≫
        Proj.awayι GradP2 x01 hx01 (by omega) := by
      have h1 : Proj.awayι GradP2 x01 hx01 (by omega) =
          Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap GradP2 (homX2 0)
            (mul_comm (MvPolynomial.X 0) (MvPolynomial.X 1)))) ≫
          Proj.awayι GradP2 (MvPolynomial.X 1) (homX2 1) Nat.zero_lt_one :=
        (Proj.SpecMap_awayMap_awayι GradP2 (x := x01) (homX2 1) Nat.zero_lt_one
          (homX2 0) (mul_comm (MvPolynomial.X 0) (MvPolynomial.X 1))).symm
      rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, h1, ← Spec.map_comp_assoc,
        ← CommRingCat.ofHom_comp]
      change Spec.map (CommRingCat.ofHom ((polyToR1 true).toRingHom.comp
          (polyEquivAway true).symm.toRingHom)) ≫
          Proj.awayι GradP2 (MvPolynomial.X 1) (homX2 1) Nat.zero_lt_one = _
      let pT := Proj.awayι GradP2 (MvPolynomial.X 1) (homX2 1) Nat.zero_lt_one
      refine congrArg (fun φ : AwayP1 true →+* R1 => Spec.map (CommRingCat.ofHom φ) ≫ pT)
        (RingHom.ext fun y => ?_)
      have hy := RingHom.congr_fun htrue ((polyEquivAway true).symm y)
      dsimp only [RingHom.comp_apply] at hy ⊢
      exact hy.symm.trans (congrArg (fun w => a01ToR1 (HomogeneousLocalization.awayMap GradP2
        (homX2 0) (mul_comm (MvPolynomial.X 0) (MvPolynomial.X 1)) w))
        ((polyEquivAway true).apply_symm_apply y))
    have hspecF : Spec.map (CommRingCat.ofHom (polyToR1 false).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (polyEquivAway false).symm.toRingHom) ≫
        Proj.awayι GradP2 (MvPolynomial.X (idxDen false)) (homX2 (idxDen false)) Nat.zero_lt_one =
        Spec.map (CommRingCat.ofHom a01ToR1) ≫
        Proj.awayι GradP2 x01 hx01 (by omega) := by
      have h1 : Proj.awayι GradP2 x01 hx01 (by omega) =
          Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap GradP2 (homX2 1)
            (rfl : x01 = MvPolynomial.X 0 * MvPolynomial.X 1))) ≫
          Proj.awayι GradP2 (MvPolynomial.X 0) (homX2 0) Nat.zero_lt_one :=
        (Proj.SpecMap_awayMap_awayι GradP2 (x := x01) (homX2 0) Nat.zero_lt_one
          (homX2 1) (rfl : x01 = MvPolynomial.X 0 * MvPolynomial.X 1)).symm
      rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, h1, ← Spec.map_comp_assoc,
        ← CommRingCat.ofHom_comp]
      change Spec.map (CommRingCat.ofHom ((polyToR1 false).toRingHom.comp
          (polyEquivAway false).symm.toRingHom)) ≫
          Proj.awayι GradP2 (MvPolynomial.X 0) (homX2 0) Nat.zero_lt_one = _
      let pF := Proj.awayι GradP2 (MvPolynomial.X 0) (homX2 0) Nat.zero_lt_one
      refine congrArg (fun φ : AwayP1 false →+* R1 => Spec.map (CommRingCat.ofHom φ) ≫ pF)
        (RingHom.ext fun y => ?_)
      have hy := RingHom.congr_fun hfalse ((polyEquivAway false).symm y)
      dsimp only [RingHom.comp_apply] at hy ⊢
      exact hy.symm.trans (congrArg (fun w => a01ToR1 (HomogeneousLocalization.awayMap GradP2
        (homX2 1) (rfl : x01 = MvPolynomial.X 0 * MvPolynomial.X 1) w))
        ((polyEquivAway false).apply_symm_apply y))
    exact hspecT.trans hspecF.symm
  · rfl

end ProjectiveLine

section FiberProductCharts

private noncomputable def prodChart {YA YB : Scheme} (pA : YA ⟶ S0) (pB : YB ⟶ S0)
    {A B C : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [CommRing C] [Algebra ℂ C]
    (cA : Spec (CommRingCat.of A) ⟶ YA) (hcA : cA ≫ pA = specAlg A)
    (cB : Spec (CommRingCat.of B) ⟶ YB) (hcB : cB ≫ pB = specAlg B)
    (e : A ⊗[ℂ] B ≃ₐ[ℂ] C) :
    Spec (CommRingCat.of C) ⟶ pullback pA pB :=
  Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    (pullbackSpecIso ℂ A B).inv ≫
    pullback.map (specAlg A) (specAlg B) pA pB cA cB (𝟙 S0)
      (by simp [hcA]) (by simp [hcB])

private lemma isOpenImmersion_prodChart {YA YB : Scheme} (pA : YA ⟶ S0) (pB : YB ⟶ S0)
    {A B C : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [CommRing C] [Algebra ℂ C]
    (cA : Spec (CommRingCat.of A) ⟶ YA) (hcA : cA ≫ pA = specAlg A)
    [IsOpenImmersion cA]
    (cB : Spec (CommRingCat.of B) ⟶ YB) (hcB : cB ≫ pB = specAlg B)
    [IsOpenImmersion cB]
    (e : A ⊗[ℂ] B ≃ₐ[ℂ] C) :
    IsOpenImmersion (prodChart pA pB cA hcA cB hcB e) := by
  have _ : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) :=
    specMap_isIso e.toRingEquiv
  refine MorphismProperty.comp_mem @IsOpenImmersion
    (Spec.map (CommRingCat.ofHom e.toRingHom)) _ inferInstance ?_
  exact MorphismProperty.comp_mem @IsOpenImmersion
    (pullbackSpecIso ℂ A B).inv _ inferInstance
    (Scheme.pullback_map_isOpenImmersion (specAlg A) (specAlg B) pA pB cA cB (𝟙 S0)
      (by simp [hcA]) (by simp [hcB]))

private lemma prodChart_fst {YA YB : Scheme} (pA : YA ⟶ S0) (pB : YB ⟶ S0)
    {A B C : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [CommRing C] [Algebra ℂ C]
    (cA : Spec (CommRingCat.of A) ⟶ YA) (hcA : cA ≫ pA = specAlg A)
    (cB : Spec (CommRingCat.of B) ⟶ YB) (hcB : cB ≫ pB = specAlg B)
    (e : A ⊗[ℂ] B ≃ₐ[ℂ] C) :
    prodChart pA pB cA hcA cB hcB e ≫ pullback.fst pA pB =
      Spec.map (CommRingCat.ofHom
        (e.toAlgHom.comp Algebra.TensorProduct.includeLeft).toRingHom) ≫ cA := by
  calc prodChart pA pB cA hcA cB hcB e ≫ pullback.fst pA pB
      = Spec.map (CommRingCat.ofHom e.toRingHom) ≫
          (pullbackSpecIso ℂ A B).inv ≫
          (pullback.map (specAlg A) (specAlg B) pA pB cA cB (𝟙 S0)
            (by simp [hcA]) (by simp [hcB]) ≫ pullback.fst pA pB) := by
        unfold prodChart; exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
    _ = Spec.map (CommRingCat.ofHom e.toRingHom) ≫
          ((pullbackSpecIso ℂ A B).inv ≫ pullback.fst (specAlg A) (specAlg B)) ≫ cA := by
        exact congrArg (fun m => Spec.map (CommRingCat.ofHom e.toRingHom) ≫ m)
          ((congrArg (fun m => (pullbackSpecIso ℂ A B).inv ≫ m) (pullback.lift_fst _ _ _)).trans
            (Category.assoc _ _ _).symm)
    _ = Spec.map (CommRingCat.ofHom e.toRingHom) ≫
          Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ cA := by
        dsimp only [specAlg]; rw [pullbackSpecIso_inv_fst]
    _ = _ := by
        rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
        exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ) ≫ cA) (RingHom.ext fun _ => rfl)

private lemma prodChart_snd {YA YB : Scheme} (pA : YA ⟶ S0) (pB : YB ⟶ S0)
    {A B C : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [CommRing C] [Algebra ℂ C]
    (cA : Spec (CommRingCat.of A) ⟶ YA) (hcA : cA ≫ pA = specAlg A)
    (cB : Spec (CommRingCat.of B) ⟶ YB) (hcB : cB ≫ pB = specAlg B)
    (e : A ⊗[ℂ] B ≃ₐ[ℂ] C) :
    prodChart pA pB cA hcA cB hcB e ≫ pullback.snd pA pB =
      Spec.map (CommRingCat.ofHom
        (e.toAlgHom.comp Algebra.TensorProduct.includeRight).toRingHom) ≫ cB := by
  calc prodChart pA pB cA hcA cB hcB e ≫ pullback.snd pA pB
      = Spec.map (CommRingCat.ofHom e.toRingHom) ≫
          (pullbackSpecIso ℂ A B).inv ≫
          (pullback.map (specAlg A) (specAlg B) pA pB cA cB (𝟙 S0)
            (by simp [hcA]) (by simp [hcB]) ≫ pullback.snd pA pB) := by
        unfold prodChart; exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
    _ = Spec.map (CommRingCat.ofHom e.toRingHom) ≫
          ((pullbackSpecIso ℂ A B).inv ≫ pullback.snd (specAlg A) (specAlg B)) ≫ cB := by
        exact congrArg (fun m => Spec.map (CommRingCat.ofHom e.toRingHom) ≫ m)
          ((congrArg (fun m => (pullbackSpecIso ℂ A B).inv ≫ m) (pullback.lift_snd _ _ _)).trans
            (Category.assoc _ _ _).symm)
    _ = Spec.map (CommRingCat.ofHom e.toRingHom) ≫
          Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) ≫ cB := by
        dsimp only [specAlg]; rw [pullbackSpecIso_inv_snd]; rfl
    _ = _ := by
        rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
        exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ) ≫ cB) (RingHom.ext fun _ => rfl)

private lemma prodChart_comp_base {YA YB : Scheme} (pA : YA ⟶ S0) (pB : YB ⟶ S0)
    {A B C : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [CommRing C] [Algebra ℂ C]
    (cA : Spec (CommRingCat.of A) ⟶ YA) (hcA : cA ≫ pA = specAlg A)
    (cB : Spec (CommRingCat.of B) ⟶ YB) (hcB : cB ≫ pB = specAlg B)
    (e : A ⊗[ℂ] B ≃ₐ[ℂ] C) :
    prodChart pA pB cA hcA cB hcB e ≫ (pullback.fst pA pB ≫ pA) = specAlg C := by
  rw [← Category.assoc, prodChart_fst, Category.assoc, hcA]
  dsimp [specAlg]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext z
  exact AlgHom.commutes (e.toAlgHom.comp Algebra.TensorProduct.includeLeft) z

private lemma prodChart_cover {YA YB : Scheme} (pA : YA ⟶ S0) (pB : YB ⟶ S0)
    {A B C : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [CommRing C] [Algebra ℂ C]
    (cA : Spec (CommRingCat.of A) ⟶ YA) (hcA : cA ≫ pA = specAlg A) [IsOpenImmersion cA]
    (cB : Spec (CommRingCat.of B) ⟶ YB) (hcB : cB ≫ pB = specAlg B) [IsOpenImmersion cB]
    (e : A ⊗[ℂ] B ≃ₐ[ℂ] C)
    (z : ↥(pullback pA pB))
    (hzA : pullback.fst pA pB z ∈ Set.range cA)
    (hzB : pullback.snd pA pB z ∈ Set.range cB) :
    z ∈ Set.range (prodChart pA pB cA hcA cB hcB e) := by
  rcases hzA with ⟨xA, hxA⟩
  rcases hzB with ⟨xB, hxB⟩
  let kZ := (pullback pA pB).residueField z
  let gA : Spec (CommRingCat.of kZ) ⟶ Spec (CommRingCat.of A) :=
    IsOpenImmersion.lift cA ((pullback pA pB).fromSpecResidueField z ≫ pullback.fst pA pB) (by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.range_fromSpecResidueField,
        Set.image_singleton, Set.singleton_subset_iff]
      exact ⟨xA, hxA⟩)
  let gB : Spec (CommRingCat.of kZ) ⟶ Spec (CommRingCat.of B) :=
    IsOpenImmersion.lift cB ((pullback pA pB).fromSpecResidueField z ≫ pullback.snd pA pB) (by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.range_fromSpecResidueField,
        Set.image_singleton, Set.singleton_subset_iff]
      exact ⟨xB, hxB⟩)
  have hgAB : gA ≫ specAlg A = gB ≫ specAlg B := by
    dsimp [gA, gB]
    rw [← hcA, ← hcB, IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac_assoc,
      Category.assoc, Category.assoc, pullback.condition]
  let gP : Spec (CommRingCat.of kZ) ⟶ Spec (CommRingCat.of C) :=
    pullback.lift gA gB hgAB ≫ (pullbackSpecIso ℂ A B).hom ≫
      Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  have hcomm : gP ≫ prodChart pA pB cA hcA cB hcB e =
      (pullback pA pB).fromSpecResidueField z := by
    apply pullback.hom_ext
    · rw [Category.assoc, prodChart_fst]
      have h1 : Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
          Spec.map (CommRingCat.ofHom
            (e.toAlgHom.comp Algebra.TensorProduct.includeLeft).toRingHom) =
          (pullbackSpecIso ℂ A B).inv ≫ pullback.fst (specAlg A) (specAlg B) := by
        dsimp only [specAlg]
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, pullbackSpecIso_inv_fst ℂ A B]
        congr 2; exact RingHom.ext fun x => by simp
      have h1c : Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
            Spec.map (CommRingCat.ofHom
              (e.toAlgHom.comp Algebra.TensorProduct.includeLeft).toRingHom) ≫ cA =
          (pullbackSpecIso ℂ A B).inv ≫ pullback.fst (specAlg A) (specAlg B) ≫ cA :=
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ cA) h1)).trans (Category.assoc _ _ _)
      have hhi : (pullbackSpecIso ℂ A B).hom ≫
          ((pullbackSpecIso ℂ A B).inv ≫ pullback.fst (specAlg A) (specAlg B) ≫ cA) =
          pullback.fst (specAlg A) (specAlg B) ≫ cA := by
        dsimp only [specAlg]; exact Iso.hom_inv_id_assoc _ _
      calc gP ≫ Spec.map (CommRingCat.ofHom
              (e.toAlgHom.comp Algebra.TensorProduct.includeLeft).toRingHom) ≫ cA
          = pullback.lift gA gB hgAB ≫
              ((pullbackSpecIso ℂ A B).hom ≫
                (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
                  Spec.map (CommRingCat.ofHom
                    (e.toAlgHom.comp Algebra.TensorProduct.includeLeft).toRingHom) ≫ cA)) := by
            exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
        _ = pullback.lift gA gB hgAB ≫ (pullback.fst (specAlg A) (specAlg B) ≫ cA) :=
            congrArg (fun m => pullback.lift gA gB hgAB ≫ m)
              ((congrArg (fun m => (pullbackSpecIso ℂ A B).hom ≫ m) h1c).trans hhi)
        _ = _ := (pullback.lift_fst_assoc gA gB hgAB cA).trans (IsOpenImmersion.lift_fac _ _ _)
    · rw [Category.assoc, prodChart_snd]
      have h1 : Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
          Spec.map (CommRingCat.ofHom
            (e.toAlgHom.comp Algebra.TensorProduct.includeRight).toRingHom) =
          (pullbackSpecIso ℂ A B).inv ≫ pullback.snd (specAlg A) (specAlg B) := by
        dsimp only [specAlg]
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, pullbackSpecIso_inv_snd ℂ A B]
        congr 2; exact RingHom.ext fun x => by simp
      have h1c : Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
            Spec.map (CommRingCat.ofHom
              (e.toAlgHom.comp Algebra.TensorProduct.includeRight).toRingHom) ≫ cB =
          (pullbackSpecIso ℂ A B).inv ≫ pullback.snd (specAlg A) (specAlg B) ≫ cB :=
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ cB) h1)).trans (Category.assoc _ _ _)
      have hhi : (pullbackSpecIso ℂ A B).hom ≫
          ((pullbackSpecIso ℂ A B).inv ≫ pullback.snd (specAlg A) (specAlg B) ≫ cB) =
          pullback.snd (specAlg A) (specAlg B) ≫ cB := by
        dsimp only [specAlg]; exact Iso.hom_inv_id_assoc _ _
      calc gP ≫ Spec.map (CommRingCat.ofHom
              (e.toAlgHom.comp Algebra.TensorProduct.includeRight).toRingHom) ≫ cB
          = pullback.lift gA gB hgAB ≫
              ((pullbackSpecIso ℂ A B).hom ≫
                (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
                  Spec.map (CommRingCat.ofHom
                    (e.toAlgHom.comp Algebra.TensorProduct.includeRight).toRingHom) ≫ cB)) := by
            exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
        _ = pullback.lift gA gB hgAB ≫ (pullback.snd (specAlg A) (specAlg B) ≫ cB) :=
            congrArg (fun m => pullback.lift gA gB hgAB ≫ m)
              ((congrArg (fun m => (pullbackSpecIso ℂ A B).hom ≫ m) h1c).trans hhi)
        _ = _ := (pullback.lift_snd_assoc gA gB hgAB cB).trans (IsOpenImmersion.lift_fac _ _ _)
  let pt : Spec (CommRingCat.of kZ) := Classical.arbitrary _
  refine ⟨gP pt, ?_⟩
  have hpt : (gP ≫ prodChart pA pB cA hcA cB hcB e) pt =
      (pullback pA pB).fromSpecResidueField z pt := by rw [hcomm]
  simpa using hpt

private lemma prodChart_lift {YA YB : Scheme} (pA : YA ⟶ S0) (pB : YB ⟶ S0)
    {A B C D : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [CommRing C] [Algebra ℂ C] [CommRing D] [Algebra ℂ D]
    (cA : Spec (CommRingCat.of A) ⟶ YA) (hcA : cA ≫ pA = specAlg A)
    (cB : Spec (CommRingCat.of B) ⟶ YB) (hcB : cB ≫ pB = specAlg B)
    (e : A ⊗[ℂ] B ≃ₐ[ℂ] C)
    (φA : A →ₐ[ℂ] D) (φB : B →ₐ[ℂ] D)
    (fA : Spec (CommRingCat.of D) ⟶ YA) (hfA : fA = Spec.map (CommRingCat.ofHom φA.toRingHom) ≫ cA)
    (fB : Spec (CommRingCat.of D) ⟶ YB) (hfB : fB = Spec.map (CommRingCat.ofHom φB.toRingHom) ≫ cB)
    (hcond : fA ≫ pA = fB ≫ pB)
    (ψ : C →ₐ[ℂ] D)
    (hψA : ψ.comp (e.toAlgHom.comp Algebra.TensorProduct.includeLeft) = φA)
    (hψB : ψ.comp (e.toAlgHom.comp Algebra.TensorProduct.includeRight) = φB) :
    pullback.lift fA fB hcond =
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ prodChart pA pB cA hcA cB hcB e := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, prodChart_fst, ← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp, hfA]
    congr 3
    exact congrArg AlgHom.toRingHom hψA.symm
  · rw [pullback.lift_snd, Category.assoc, prodChart_snd, ← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp, hfB]
    congr 3
    exact congrArg AlgHom.toRingHom hψB.symm

private noncomputable def polyTensorMvEquiv (m : ℕ) :
    P1R ⊗[ℂ] MvPolynomial (Fin m) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift
      (Polynomial.aeval (MvPolynomial.X (0 : Fin (m + 1))))
      (MvPolynomial.aeval fun i : Fin m => MvPolynomial.X i.succ)
      (fun _ _ => mul_comm _ _))
    (MvPolynomial.aeval fun j : Fin (m + 1) =>
      Fin.cases (Polynomial.X ⊗ₜ[ℂ] 1) (fun i => 1 ⊗ₜ[ℂ] MvPolynomial.X i) j)
    (by
      apply MvPolynomial.algHom_ext
      intro j
      refine Fin.cases ?_ ?_ j <;> simp)
    (by
      apply Algebra.TensorProduct.ext
      · apply Polynomial.algHom_ext; simp
      · apply MvPolynomial.algHom_ext; intro i; simp)

private noncomputable def polyTensorPolyEquiv : P1R ⊗[ℂ] P1R ≃ₐ[ℂ] P2 :=
  let fwd : P1R ⊗[ℂ] P1R →ₐ[ℂ] P2 :=
    Algebra.TensorProduct.lift
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)))
      (Polynomial.aeval (MvPolynomial.X (1 : Fin 2)))
      (fun _ _ => mul_comm _ _)
  let bwd : P2 →ₐ[ℂ] P1R ⊗[ℂ] P1R :=
    MvPolynomial.aeval fun i : Fin 2 =>
      if i = 0 then Polynomial.X ⊗ₜ[ℂ] (1 : P1R) else (1 : P1R) ⊗ₜ[ℂ] Polynomial.X
  AlgEquiv.ofAlgHom fwd bwd
    (MvPolynomial.algHom_ext fun i => by
      have hb : bwd (MvPolynomial.X i) =
          if i = 0 then Polynomial.X ⊗ₜ[ℂ] (1 : P1R) else (1 : P1R) ⊗ₜ[ℂ] Polynomial.X :=
        MvPolynomial.aeval_X _ i
      change fwd (bwd (MvPolynomial.X i)) = MvPolynomial.X i
      rw [hb]
      fin_cases i
      · change Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) Polynomial.X *
          Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) 1 = MvPolynomial.X 0
        simp
      · change Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) 1 *
          Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) Polynomial.X = MvPolynomial.X 1
        simp)
    (Algebra.TensorProduct.ext
      (Polynomial.algHom_ext (by
        have hf : fwd (Polynomial.X ⊗ₜ[ℂ] (1 : P1R)) = MvPolynomial.X 0 := by
          change Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) Polynomial.X *
            Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) 1 = _
          simp
        change bwd (fwd (Polynomial.X ⊗ₜ[ℂ] (1 : P1R))) = Polynomial.X ⊗ₜ[ℂ] (1 : P1R)
        rw [hf]; exact MvPolynomial.aeval_X _ 0))
      (Polynomial.algHom_ext (by
        have hf : fwd ((1 : P1R) ⊗ₜ[ℂ] Polynomial.X) = MvPolynomial.X 1 := by
          change Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) 1 *
            Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) Polynomial.X = _
          simp
        change bwd (fwd ((1 : P1R) ⊗ₜ[ℂ] Polynomial.X)) = (1 : P1R) ⊗ₜ[ℂ] Polynomial.X
        rw [hf]; exact MvPolynomial.aeval_X _ 1)))

private lemma polyTensorPolyEquiv_tmul (f g : P1R) :
    polyTensorPolyEquiv (f ⊗ₜ[ℂ] g) =
      Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) f *
        Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) g := rfl

private noncomputable def p3TensorP3Equiv : P3 ⊗[ℂ] P3 ≃ₐ[ℂ] P6 :=
  let fwd : P3 ⊗[ℂ] P3 →ₐ[ℂ] P6 :=
    Algebra.TensorProduct.lift
      (MvPolynomial.aeval fun r : Fin 3 => MvPolynomial.X (Fin.castAdd 3 r))
      (MvPolynomial.aeval fun r : Fin 3 => MvPolynomial.X (Fin.natAdd 3 r))
      (fun _ _ => mul_comm _ _)
  let bwd : P6 →ₐ[ℂ] P3 ⊗[ℂ] P3 :=
    MvPolynomial.aeval (Fin.addCases (m := 3) (n := 3) (motive := fun _ => P3 ⊗[ℂ] P3)
      (fun r : Fin 3 => MvPolynomial.X r ⊗ₜ[ℂ] (1 : P3))
      (fun r : Fin 3 => (1 : P3) ⊗ₜ[ℂ] MvPolynomial.X r))
  AlgEquiv.ofAlgHom fwd bwd
    (MvPolynomial.algHom_ext fun i => by
      have hb := MvPolynomial.aeval_X (R := ℂ)
        (Fin.addCases (m := 3) (n := 3) (motive := fun _ => P3 ⊗[ℂ] P3)
          (fun r : Fin 3 => (MvPolynomial.X r : P3) ⊗ₜ[ℂ] (1 : P3))
          (fun r : Fin 3 => (1 : P3) ⊗ₜ[ℂ] (MvPolynomial.X r : P3))) i
      change fwd (bwd (MvPolynomial.X i)) = MvPolynomial.X i
      rw [show bwd (MvPolynomial.X i) = _ from hb]
      refine Fin.addCases (m := 3) (n := 3) (fun r => ?_) (fun r => ?_) i
      · rw [Fin.addCases_left]
        change (MvPolynomial.aeval fun s : Fin 3 => MvPolynomial.X (Fin.castAdd 3 s))
            (MvPolynomial.X r) *
          (MvPolynomial.aeval fun s : Fin 3 => MvPolynomial.X (Fin.natAdd 3 s)) 1 = _
        simp
      · rw [Fin.addCases_right]
        change (MvPolynomial.aeval fun s : Fin 3 => MvPolynomial.X (Fin.castAdd 3 s)) 1 *
          (MvPolynomial.aeval fun s : Fin 3 => MvPolynomial.X (Fin.natAdd 3 s))
            (MvPolynomial.X r) = _
        simp)
    (Algebra.TensorProduct.ext
      (MvPolynomial.algHom_ext fun r => by
        have hf : fwd (MvPolynomial.X r ⊗ₜ[ℂ] (1 : P3)) = MvPolynomial.X (Fin.castAdd 3 r) := by
          change (MvPolynomial.aeval fun s : Fin 3 => MvPolynomial.X (Fin.castAdd 3 s))
              (MvPolynomial.X r) *
            (MvPolynomial.aeval fun s : Fin 3 => MvPolynomial.X (Fin.natAdd 3 s)) 1 = _
          simp
        change bwd (fwd (MvPolynomial.X r ⊗ₜ[ℂ] (1 : P3))) = MvPolynomial.X r ⊗ₜ[ℂ] (1 : P3)
        rw [hf]; exact (MvPolynomial.aeval_X _ (Fin.castAdd 3 r)).trans (Fin.addCases_left _))
      (MvPolynomial.algHom_ext fun r => by
        have hf : fwd ((1 : P3) ⊗ₜ[ℂ] MvPolynomial.X r) = MvPolynomial.X (Fin.natAdd 3 r) := by
          change (MvPolynomial.aeval fun s : Fin 3 => MvPolynomial.X (Fin.castAdd 3 s)) 1 *
            (MvPolynomial.aeval fun s : Fin 3 => MvPolynomial.X (Fin.natAdd 3 s))
              (MvPolynomial.X r) = _
          simp
        change bwd (fwd ((1 : P3) ⊗ₜ[ℂ] MvPolynomial.X r)) = (1 : P3) ⊗ₜ[ℂ] MvPolynomial.X r
        rw [hf]; exact (MvPolynomial.aeval_X _ (Fin.natAdd 3 r)).trans (Fin.addCases_right _)))

private lemma p3TensorP3Equiv_X_left (r : Fin 3) :
    p3TensorP3Equiv (MvPolynomial.X r ⊗ₜ[ℂ] (1 : P3)) = MvPolynomial.X (Fin.castAdd 3 r) := by
  change (MvPolynomial.aeval fun i : Fin 3 => MvPolynomial.X (Fin.castAdd 3 i)) (MvPolynomial.X r) *
    (MvPolynomial.aeval fun i : Fin 3 => MvPolynomial.X (Fin.natAdd 3 i)) 1 = _
  simp

private lemma p3TensorP3Equiv_X_right (r : Fin 3) :
    p3TensorP3Equiv ((1 : P3) ⊗ₜ[ℂ] MvPolynomial.X r) = MvPolynomial.X (Fin.natAdd 3 r) := by
  change (MvPolynomial.aeval fun i : Fin 3 => MvPolynomial.X (Fin.castAdd 3 i)) 1 *
    (MvPolynomial.aeval fun i : Fin 3 => MvPolynomial.X (Fin.natAdd 3 i)) (MvPolynomial.X r) = _
  simp

end FiberProductCharts

section ThreefoldCompletion

private noncomputable abbrev P12 : Scheme := pullback pP1 pP1
private noncomputable def pP12 : P12 ⟶ S0 := pullback.fst pP1 pP1 ≫ pP1

private noncomputable def c2 (b₁ b₂ : Bool) : Spec (CommRingCat.of P2) ⟶ P12 :=
  prodChart pP1 pP1 (c1 b₁) (c1_comp_pP1 b₁) (c1 b₂) (c1_comp_pP1 b₂) polyTensorPolyEquiv

private lemma isOpenImmersion_c2 (b₁ b₂ : Bool) : IsOpenImmersion (c2 b₁ b₂) := by
  have _ := isOpenImmersion_c1 b₁
  have _ := isOpenImmersion_c1 b₂
  exact isOpenImmersion_prodChart pP1 pP1 (c1 b₁) (c1_comp_pP1 b₁) (c1 b₂) (c1_comp_pP1 b₂)
    polyTensorPolyEquiv

private lemma c2_comp_pP12 (b₁ b₂ : Bool) : c2 b₁ b₂ ≫ pP12 = specAlg P2 :=
  prodChart_comp_base pP1 pP1 (c1 b₁) (c1_comp_pP1 b₁) (c1 b₂) (c1_comp_pP1 b₂)
    polyTensorPolyEquiv

private lemma cover_c2 (z : P12) : ∃ b₁ b₂ : Bool, z ∈ Set.range (c2 b₁ b₂) := by
  rcases cover_c1 (pullback.fst pP1 pP1 z) with ⟨b₁, hb₁⟩
  rcases cover_c1 (pullback.snd pP1 pP1 z) with ⟨b₂, hb₂⟩
  have _ := isOpenImmersion_c1 b₁
  have _ := isOpenImmersion_c1 b₂
  exact ⟨b₁, b₂, prodChart_cover pP1 pP1 (c1 b₁) (c1_comp_pP1 b₁) (c1 b₂) (c1_comp_pP1 b₂)
    polyTensorPolyEquiv z hb₁ hb₂⟩

private noncomputable abbrev P13 : Scheme := pullback pP1 pP12
private noncomputable def pP13 : P13 ⟶ S0 := pullback.fst pP1 pP12 ≫ pP1

private lemma isProper_pP13 : IsProper pP13 := by
  have _ : IsProper pP1 := isProper_pP1
  have _ : IsProper pP12 := by dsimp [pP12]; infer_instance
  dsimp [pP13]
  infer_instance

private noncomputable def c3 (s : Fin 3 → Bool) : Spec (CommRingCat.of P3) ⟶ P13 :=
  prodChart pP1 pP12 (c1 (s 0)) (c1_comp_pP1 (s 0))
    (c2 (s 1) (s 2)) (c2_comp_pP12 (s 1) (s 2)) (polyTensorMvEquiv 2)

private lemma isOpenImmersion_c3 (s : Fin 3 → Bool) : IsOpenImmersion (c3 s) := by
  have _ := isOpenImmersion_c1 (s 0)
  have _ := isOpenImmersion_c2 (s 1) (s 2)
  exact isOpenImmersion_prodChart pP1 pP12 (c1 (s 0)) (c1_comp_pP1 (s 0))
    (c2 (s 1) (s 2)) (c2_comp_pP12 (s 1) (s 2)) (polyTensorMvEquiv 2)

private lemma c3_comp_pP13 (s : Fin 3 → Bool) : c3 s ≫ pP13 = specAlg P3 :=
  prodChart_comp_base pP1 pP12 (c1 (s 0)) (c1_comp_pP1 (s 0))
    (c2 (s 1) (s 2)) (c2_comp_pP12 (s 1) (s 2)) (polyTensorMvEquiv 2)

private lemma cover_c3 (z : P13) : ∃ s : Fin 3 → Bool, z ∈ Set.range (c3 s) := by
  rcases cover_c1 (pullback.fst pP1 pP12 z) with ⟨b₀, hb₀⟩
  rcases cover_c2 (pullback.snd pP1 pP12 z) with ⟨b₁, b₂, hb₁₂⟩
  have _ := isOpenImmersion_c1 b₀
  have _ := isOpenImmersion_c2 b₁ b₂
  refine ⟨![b₀, b₁, b₂], prodChart_cover pP1 pP12 (c1 b₀) (c1_comp_pP1 b₀)
    (c2 b₁ b₂) (c2_comp_pP12 b₁ b₂) (polyTensorMvEquiv 2) z hb₀ hb₁₂⟩

private noncomputable def r1ToR3 (r : Fin 3) : R1 →ₐ[ℂ] R3 :=
  AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId ℂ R3)
    { toFun := fun k => (eUnit3 (Pi.single (M := fun _ => ℤ) r (Multiplicative.toAdd k))).1
      map_one' := by
        change AddMonoidAlgebra.single (Pi.single (M := fun _ => ℤ) r (0 : ℤ)) 1 = 1
        rw [Pi.single_zero]; rfl
      map_mul' := fun a b => by
        change AddMonoidAlgebra.single (Pi.single (M := fun _ => ℤ) r (Multiplicative.toAdd a +
            Multiplicative.toAdd b)) 1 =
          AddMonoidAlgebra.single (Pi.single (M := fun _ => ℤ) r (Multiplicative.toAdd a)) 1 *
          AddMonoidAlgebra.single (Pi.single (M := fun _ => ℤ) r (Multiplicative.toAdd b)) 1
        rw [AddMonoidAlgebra.single_mul_single, mul_one, Pi.single_add] }
    (fun _ _ => Commute.all _ _)

private lemma r1ToR3_single (r : Fin 3) (k : ℤ) :
    r1ToR3 r (AddMonoidAlgebra.single k 1) =
      AddMonoidAlgebra.single (Pi.single (M := fun _ => ℤ) r k) 1 :=
  (AddMonoidAlgebra.liftNC_single (Algebra.ofId ℂ R3).toRingHom.toAddMonoidHom _ k 1).trans
    ((congrArg (· * _) (map_one (Algebra.ofId ℂ R3))).trans (one_mul _))

private noncomputable def coordMap (r : Fin 3) : XTorus ⟶ P1Scheme :=
  Spec.map (CommRingCat.ofHom (r1ToR3 r).toRingHom) ≫ j1

private lemma coordMap_eq_chart (r : Fin 3) (b : Bool) :
    coordMap r = Spec.map (CommRingCat.ofHom ((r1ToR3 r).comp (polyToR1 b)).toRingHom) ≫ c1 b := by
  rw [coordMap, j1_eq_chart b, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rfl

private lemma coordMap_comp_pP1 (r : Fin 3) : coordMap r ≫ pP1 = pXTorus := by
  rw [coordMap_eq_chart r true, Category.assoc, c1_comp_pP1]
  dsimp [pXTorus, specAlg]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply RingHom.ext
  intro z
  exact AlgHom.commutes ((r1ToR3 r).comp (polyToR1 true)) z

private noncomputable def emb1 : XTorus ⟶ P13 :=
  pullback.lift (coordMap 0)
    (pullback.lift (coordMap 1) (coordMap 2)
      ((coordMap_comp_pP1 1).trans (coordMap_comp_pP1 2).symm))
    (by rw [pP12, pullback.lift_fst_assoc, coordMap_comp_pP1, coordMap_comp_pP1])

private lemma emb1_comp_pP13 : emb1 ≫ pP13 = pXTorus := by
  rw [emb1, pP13, pullback.lift_fst_assoc, coordMap_comp_pP1]

private lemma emb1_eq_chart (s : Fin 3 → Bool) :
    emb1 = Spec.map (CommRingCat.ofHom (monChart s).toRingHom) ≫ c3 s := by
  let ψ12 : P2 →ₐ[ℂ] R3 :=
    MvPolynomial.aeval ![AddMonoidAlgebra.single (stdBasis s 1) 1,
      AddMonoidAlgebra.single (stdBasis s 2) 1]
  have h12 : pullback.lift (coordMap 1) (coordMap 2)
      ((coordMap_comp_pP1 1).trans (coordMap_comp_pP1 2).symm) =
      Spec.map (CommRingCat.ofHom ψ12.toRingHom) ≫ c2 (s 1) (s 2) := by
    refine prodChart_lift pP1 pP1 (c1 (s 1)) (c1_comp_pP1 (s 1)) (c1 (s 2)) (c1_comp_pP1 (s 2))
      polyTensorPolyEquiv ((r1ToR3 1).comp (polyToR1 (s 1))) ((r1ToR3 2).comp (polyToR1 (s 2)))
      _ (coordMap_eq_chart 1 (s 1)) _ (coordMap_eq_chart 2 (s 2)) _ ψ12 ?_ ?_
    · apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.includeLeft_apply,
        polyTensorPolyEquiv_tmul, Polynomial.aeval_X, map_one, mul_one, polyToR1,
        r1ToR3_single, ψ12, MvPolynomial.aeval_X, Matrix.cons_val_zero, stdBasis]
    · apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.includeRight_apply,
        polyTensorPolyEquiv_tmul, Polynomial.aeval_X, map_one, one_mul, polyToR1,
        r1ToR3_single, ψ12, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        stdBasis]
  refine prodChart_lift pP1 pP12 (c1 (s 0)) (c1_comp_pP1 (s 0))
    (c2 (s 1) (s 2)) (c2_comp_pP12 (s 1) (s 2)) (polyTensorMvEquiv 2)
    ((r1ToR3 0).comp (polyToR1 (s 0))) ψ12 _ (coordMap_eq_chart 0 (s 0)) _ h12 _ (monChart s) ?_ ?_
  · apply Polynomial.algHom_ext
    have h0 : (polyTensorMvEquiv 2) (Polynomial.X ⊗ₜ[ℂ] (1 : P2)) = MvPolynomial.X 0 := by
      simp [polyTensorMvEquiv]
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.includeLeft_apply,
      h0, polyToR1, Polynomial.aeval_X, r1ToR3_single, monChart, basisToR3, MvPolynomial.aeval_X,
      stdBasis]
  · apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;>
      simp [monChart, basisToR3, polyTensorMvEquiv, ψ12]

private lemma isOpenImmersion_emb1 : IsOpenImmersion emb1 := by
  let s0 : Fin 3 → Bool := fun _ => true
  rw [emb1_eq_chart s0]
  have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (monChart s0).toRingHom)) :=
    isOpenImmersion_of_away (monChart s0).toRingHom prodX3 (monChart_isLoc s0)
  have _ : IsOpenImmersion (c3 s0) := isOpenImmersion_c3 s0
  infer_instance

private lemma c3_preimage_emb1 (s : Fin 3 → Bool) :
    c3 s ⁻¹' (Set.range ⇑emb1) = {p : Spec (CommRingCat.of P3) | prodX3 ∉ p.asIdeal} := by
  have _ := isOpenImmersion_c3 s
  exact preimage_range_chart (c3 s) (monChart s).toRingHom prodX3 (monChart_isLoc s)
    emb1 (emb1_eq_chart s)

private lemma denseRange_emb1 : DenseRange emb1 := by
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
  intro y
  rw [mem_closure_iff]
  intro U hU hyU
  rcases cover_c3 y with ⟨s, x, rfl⟩
  have _ := isOpenImmersion_c3 s
  let V : Set (Spec (CommRingCat.of P3)) := c3 s ⁻¹' U
  have hVo : IsOpen V := hU.preimage (c3 s).base.hom.continuous
  have hxV : x ∈ V := hyU
  let B : Set (Spec (CommRingCat.of P3)) := {p | prodX3 ∉ p.asIdeal}
  have hBo : IsOpen B := (PrimeSpectrum.basicOpen prodX3).2
  have hBne : B.Nonempty := ⟨⟨0, Ideal.isPrime_bot⟩, by
    change prodX3 ≠ 0
    exact mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))
      (MvPolynomial.X_ne_zero 2)⟩
  have _ : IsIntegral (Spec (CommRingCat.of P3)) :=
    isIntegral_of_isAffine_of_isDomain (Spec (CommRingCat.of P3))
  rcases PreirreducibleSpace.isPreirreducible_univ V B hVo hBo ⟨x, Set.mem_univ x, hxV⟩
    (let ⟨p, hp⟩ := hBne; ⟨p, Set.mem_univ p, hp⟩) with ⟨q, -, hqV, hqB⟩
  have hqB' : q ∈ c3 s ⁻¹' (Set.range ⇑emb1) := by rw [c3_preimage_emb1 s]; exact hqB
  exact ⟨c3 s q, hqV, hqB'⟩

private lemma isNormalScheme_P13 : OMA.S_mo_14751.IsNormalScheme P13 := by
  have _ : IsIntegral XTorus := isNormalScheme_XTorus.1
  have hne : Nonempty P13 := ⟨emb1 (Classical.arbitrary XTorus)⟩
  have hirr : IsIrreducible (Set.univ : Set P13) := by
    rw [← denseRange_emb1.closure_range, ← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ (X := XTorus)).image emb1
      emb1.base.hom.continuous.continuousOn).closure
  have _ : IrreducibleSpace P13 :=
    { isPreirreducible_univ := hirr.isPreirreducible, toNonempty := hne }
  refine isNormalScheme_of_affine_cover P13 fun y => ?_
  rcases cover_c3 y with ⟨s, p, rfl⟩
  exact ⟨P3, inferInstance, inferInstance, inferInstance, c3 s, isOpenImmersion_c3 s, p, rfl⟩

private lemma isCompleteNormal_P13 :
    OMA.S_mo_14751.IsCompleteNormalVarietyOver ℂ P13 pP13 :=
  ⟨isNormalScheme_P13, isProper_pP13⟩

private def twistEquiv : Lat3 ≃+ Lat3 where
  toFun n := ![n 1, -n 0 + n 1 + n 2, n 0]
  invFun m := ![m 2, m 0, m 1 - m 0 + m 2]
  left_inv n := by ext r; fin_cases r <;> (simp; try omega)
  right_inv m := by ext r; fin_cases r <;> (simp; try omega)
  map_add' a b := by ext r; fin_cases r <;> (simp; try omega)

private noncomputable def twistAlg : R3 ≃ₐ[ℂ] R3 :=
  AddMonoidAlgebra.domCongr ℂ ℂ twistEquiv

private noncomputable def tau : XTorus ⟶ XTorus :=
  Spec.map (CommRingCat.ofHom twistAlg.toRingHom)

private noncomputable def tauInv : XTorus ⟶ XTorus :=
  Spec.map (CommRingCat.ofHom twistAlg.symm.toRingHom)

private lemma tau_inv : tau ≫ tauInv = 𝟙 XTorus := by
  dsimp [tau, tauInv]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : twistAlg.toRingHom.comp twistAlg.symm.toRingHom = RingHom.id R3 :=
    RingHom.ext twistAlg.apply_symm_apply
  exact (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h).trans
    (by rw [CommRingCat.ofHom_id, Spec.map_id])

private lemma inv_tau : tauInv ≫ tau = 𝟙 XTorus := by
  dsimp [tau, tauInv]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : twistAlg.symm.toRingHom.comp twistAlg.toRingHom = RingHom.id R3 :=
    RingHom.ext twistAlg.symm_apply_apply
  exact (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h).trans
    (by rw [CommRingCat.ofHom_id, Spec.map_id])

private lemma isIso_tau : IsIso tau := ⟨tauInv, tau_inv, inv_tau⟩

private lemma tau_comp_pX : tau ≫ pXTorus = pXTorus := by
  dsimp [tau, pXTorus, specAlg]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext twistAlg.commutes

private noncomputable def emb2 : XTorus ⟶ P13 := tau ≫ emb1

private lemma emb2_comp_pP13 : emb2 ≫ pP13 = pXTorus := by
  rw [emb2, Category.assoc, emb1_comp_pP13, tau_comp_pX]

private lemma isOpenImmersion_emb2 : IsOpenImmersion emb2 := by
  have _ := isIso_tau
  have _ := isOpenImmersion_emb1
  dsimp [emb2]
  infer_instance

private lemma denseRange_emb2 : DenseRange emb2 := by
  have hrange : (Set.range emb2 : Set P13) = Set.range emb1 := by
    rw [emb2, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    have hsurj : Function.Surjective tau := fun x => ⟨tauInv x, by
      have hx : (tauInv ≫ tau) x = (𝟙 XTorus) x := by rw [inv_tau]
      simpa using hx⟩
    rw [hsurj.range_eq, Set.image_univ]
  rw [denseRange_iff_closure_range, hrange, ← denseRange_iff_closure_range]
  exact denseRange_emb1

end ThreefoldCompletion

section PolesOnFactors

private noncomputable def fElem : R3 :=
  AddMonoidAlgebra.single ![1, 1, 1] (1 : ℂ) +
    AddMonoidAlgebra.single ![-1, -1, -1] (1 : ℂ)

private lemma twistAlg_fElem : twistAlg fElem = fElem := by
  have h1 : twistEquiv ![1, 1, 1] = ![1, 1, 1] := by
    ext r; fin_cases r <;> simp [twistEquiv]
  have h2 : twistEquiv ![-1, -1, -1] = ![-1, -1, -1] := by
    ext r; fin_cases r <;> simp [twistEquiv]
  simp [fElem, twistAlg, h1, h2]

private noncomputable def fGlob : Γ(XTorus, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R3)).inv fElem

private lemma tau_appTop_fGlob : tau.appTop fGlob = fGlob := by
  have happ := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom twistAlg.toRingHom))) fElem
  exact happ.symm.trans (congrArg (Scheme.ΓSpecIso (CommRingCat.of R3)).inv twistAlg_fElem)

private lemma isPrime_span_X (r : Fin 3) : (Ideal.span ({MvPolynomial.X r} : Set P3)).IsPrime := by
  let I : Ideal P3 := Ideal.span ({MvPolynomial.X r} : Set P3)
  let Sub : Type := {i : Fin 3 // i ≠ r}
  let ev : P3 →+* MvPolynomial Sub ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun i : Fin 3 =>
      if h : i = r then 0 else MvPolynomial.X ⟨i, h⟩
  let liftG : MvPolynomial Sub ℂ →+* P3 :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun u : Sub => MvPolynomial.X u.1
  let qmk : P3 →+* P3 ⧸ I := Ideal.Quotient.mk I
  have hmod : qmk.comp (liftG.comp ev) = qmk := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp [ev, liftG]
    · intro i
      simp only [RingHom.coe_comp, Function.comp_apply, ev, MvPolynomial.eval₂Hom_X']
      by_cases hi : i = r
      · subst hi; simp only [↓reduceDIte, map_zero]; symm
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      · simp [liftG, hi]
  have hker : I = RingHom.ker ev := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem]; simp [ev]
    · intro g hg
      have h0 := RingHom.congr_fun hmod g
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.mem_ker.mp hg, map_zero, qmk] at h0
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0.symm
  change I.IsPrime
  rw [hker]
  exact RingHom.ker_isPrime ev

private noncomputable def primeX (r : Fin 3) : Spec (CommRingCat.of P3) :=
  ⟨Ideal.span {MvPolynomial.X r}, isPrime_span_X r⟩

private lemma c3_proj_0 {B : Type} [CommRing B] [Algebra ℂ B]
    (a : Fin 3 → Bool) (ψ : P3 →ₐ[ℂ] B) :
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ c3 a ≫ pullback.fst pP1 pP12 =
      Spec.map (CommRingCat.ofHom
        (ψ.comp (Polynomial.aeval (MvPolynomial.X 0))).toRingHom) ≫ c1 (a 0) := by
  rw [c3, prodChart_fst, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  have h03 : (polyTensorMvEquiv 2) (Polynomial.X ⊗ₜ[ℂ] (1 : P2)) = MvPolynomial.X 0 := by
    change Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) Polynomial.X *
      (MvPolynomial.aeval fun j : Fin 2 => MvPolynomial.X j.succ) 1 = _
    rw [Polynomial.aeval_X, map_one, mul_one]
  have heq : ψ.comp ((polyTensorMvEquiv 2).toAlgHom.comp Algebra.TensorProduct.includeLeft) =
      ψ.comp (Polynomial.aeval (MvPolynomial.X 0)) :=
    Polynomial.algHom_ext (by
      exact (congrArg ψ h03).trans (congrArg ψ (Polynomial.aeval_X (MvPolynomial.X 0)).symm))
  exact congrArg (fun φ : P1R →+* B => Spec.map (CommRingCat.ofHom φ) ≫ c1 (a 0))
    (RingHom.ext fun f => AlgHom.congr_fun heq f)

private lemma c3_proj_1 {B : Type} [CommRing B] [Algebra ℂ B]
    (a : Fin 3 → Bool) (ψ : P3 →ₐ[ℂ] B) :
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ c3 a ≫
      pullback.snd pP1 pP12 ≫ pullback.fst pP1 pP1 =
      Spec.map (CommRingCat.ofHom
        (ψ.comp (Polynomial.aeval (MvPolynomial.X 1))).toRingHom) ≫ c1 (a 1) := by
  have hc : c3 a ≫ pullback.snd pP1 pP12 ≫ pullback.fst pP1 pP1 =
      (c3 a ≫ pullback.snd pP1 pP12) ≫ pullback.fst pP1 pP1 := (Category.assoc _ _ _).symm
  rw [hc, c3, prodChart_snd, Category.assoc, c2, prodChart_fst,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  have h12 : polyTensorPolyEquiv (Polynomial.X ⊗ₜ[ℂ] (1 : P1R)) = MvPolynomial.X 0 := by
    rw [polyTensorPolyEquiv_tmul, Polynomial.aeval_X, map_one, mul_one]
  have h13 : (polyTensorMvEquiv 2) ((1 : P1R) ⊗ₜ[ℂ] (MvPolynomial.X 0 : P2)) =
      MvPolynomial.X 1 := by
    change Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) 1 *
      (MvPolynomial.aeval fun j : Fin 2 => MvPolynomial.X j.succ) (MvPolynomial.X 0) = _
    rw [map_one, one_mul, MvPolynomial.aeval_X]; rfl
  have heq : (ψ.comp ((polyTensorMvEquiv 2).toAlgHom.comp Algebra.TensorProduct.includeRight)).comp
      (polyTensorPolyEquiv.toAlgHom.comp Algebra.TensorProduct.includeLeft) =
      ψ.comp (Polynomial.aeval (MvPolynomial.X 1)) :=
    Polynomial.algHom_ext (by
      exact (congrArg ψ ((congrArg (fun z : P2 => (polyTensorMvEquiv 2) ((1 : P1R) ⊗ₜ[ℂ] z))
        h12).trans h13)).trans (congrArg ψ (Polynomial.aeval_X (MvPolynomial.X 1)).symm))
  exact congrArg (fun φ : P1R →+* B => Spec.map (CommRingCat.ofHom φ) ≫ c1 (a 1))
    (RingHom.ext fun f => AlgHom.congr_fun heq f)

private lemma c3_proj_2 {B : Type} [CommRing B] [Algebra ℂ B]
    (a : Fin 3 → Bool) (ψ : P3 →ₐ[ℂ] B) :
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ c3 a ≫
      pullback.snd pP1 pP12 ≫ pullback.snd pP1 pP1 =
      Spec.map (CommRingCat.ofHom
        (ψ.comp (Polynomial.aeval (MvPolynomial.X 2))).toRingHom) ≫ c1 (a 2) := by
  have hc : c3 a ≫ pullback.snd pP1 pP12 ≫ pullback.snd pP1 pP1 =
      (c3 a ≫ pullback.snd pP1 pP12) ≫ pullback.snd pP1 pP1 := (Category.assoc _ _ _).symm
  rw [hc, c3, prodChart_snd, Category.assoc, c2, prodChart_snd,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  have h12 : polyTensorPolyEquiv ((1 : P1R) ⊗ₜ[ℂ] Polynomial.X) = MvPolynomial.X 1 := by
    rw [polyTensorPolyEquiv_tmul, Polynomial.aeval_X, map_one, one_mul]
  have h23 : (polyTensorMvEquiv 2) ((1 : P1R) ⊗ₜ[ℂ] (MvPolynomial.X 1 : P2)) =
      MvPolynomial.X 2 := by
    change Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) 1 *
      (MvPolynomial.aeval fun j : Fin 2 => MvPolynomial.X j.succ) (MvPolynomial.X 1) = _
    rw [map_one, one_mul, MvPolynomial.aeval_X]; rfl
  have heq : (ψ.comp ((polyTensorMvEquiv 2).toAlgHom.comp Algebra.TensorProduct.includeRight)).comp
      (polyTensorPolyEquiv.toAlgHom.comp Algebra.TensorProduct.includeRight) =
      ψ.comp (Polynomial.aeval (MvPolynomial.X 2)) :=
    Polynomial.algHom_ext (by
      exact (congrArg ψ ((congrArg (fun z : P2 => (polyTensorMvEquiv 2) ((1 : P1R) ⊗ₜ[ℂ] z))
        h12).trans h23)).trans (congrArg ψ (Polynomial.aeval_X (MvPolynomial.X 2)).symm))
  exact congrArg (fun φ : P1R →+* B => Spec.map (CommRingCat.ofHom φ) ≫ c1 (a 2))
    (RingHom.ext fun f => AlgHom.congr_fun heq f)

private lemma bdry_subset_six :
    (Set.range ⇑emb1)ᶜ ⊆
      ⋃ (b : Bool) (r : Fin 3), closure {c3 (fun _ => b) (primeX r)} := by
  intro y hy
  rcases cover_c3 y with ⟨s, p, rfl⟩
  have hnotB : p ∉ {q : Spec (CommRingCat.of P3) | prodX3 ∉ q.asIdeal} := by
    rw [← c3_preimage_emb1 s]; exact hy
  have hmem : prodX3 ∈ p.asIdeal := Classical.not_not.mp hnotB
  have hr : ∃ r : Fin 3, MvPolynomial.X r ∈ p.asIdeal := by
    dsimp [prodX3] at hmem
    rcases p.isPrime.mul_mem_iff_mem_or_mem.mp hmem with h01 | h2
    · rcases p.isPrime.mul_mem_iff_mem_or_mem.mp h01 with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  rcases hr with ⟨r, hxr⟩
  refine Set.mem_iUnion.mpr ⟨s r, Set.mem_iUnion.mpr ⟨r, ?_⟩⟩
  let sb : Fin 3 → Bool := fun _ => s r
  have hclosure_eq : closure {c3 sb (primeX r)} =
      closure (c3 s '' {q : Spec (CommRingCat.of P3) | MvPolynomial.X r ∈ q.asIdeal}) := by
    have hspec_all : ∀ a : Fin 3 → Bool,
        closure (c3 a '' {q : Spec (CommRingCat.of P3) | MvPolynomial.X r ∈ q.asIdeal}) =
          closure {c3 a (primeX r)} := by
      intro a
      apply le_antisymm
      · refine closure_minimal ?_ isClosed_closure
        rintro _ ⟨q, hq, rfl⟩
        have hle : (primeX r).asIdeal ≤ q.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr hq
        exact (((PrimeSpectrum.le_iff_specializes _ _).mp hle).map
          (c3 a).base.hom.continuous).mem_closure
      · exact closure_mono (Set.singleton_subset_iff.mpr
          ⟨primeX r, Ideal.subset_span rfl, rfl⟩)
    rw [← hspec_all sb]
    let Z : Set (Spec (CommRingCat.of P3)) :=
      {q | MvPolynomial.X r ∈ q.asIdeal ∧ ∀ i ≠ r, MvPolynomial.X i ∉ q.asIdeal}
    have hZdense : ∀ a : Fin 3 → Bool,
        closure (c3 a '' Z) =
          closure (c3 a '' {q : Spec (CommRingCat.of P3) | MvPolynomial.X r ∈ q.asIdeal}) := by
      intro a
      apply le_antisymm
      · exact closure_mono (Set.image_mono fun _ h => h.1)
      · rw [hspec_all a]
        refine closure_minimal (Set.singleton_subset_iff.mpr ?_) isClosed_closure
        refine subset_closure ⟨primeX r, ⟨Ideal.subset_span rfl, ?_⟩, rfl⟩
        intro i hir hmemi
        let ev : P3 →+* ℂ :=
          (MvPolynomial.aeval fun j : Fin 3 => if j = r then (0 : ℂ) else 1).toRingHom
        have hle : (primeX r).asIdeal ≤ RingHom.ker ev :=
          (Ideal.span_singleton_le_iff_mem (RingHom.ker ev)).mpr (by simp [ev])
        have h0 : ev (MvPolynomial.X i) = 0 := hle hmemi
        simp [ev, hir] at h0
    rw [← hZdense sb, ← hZdense s]
    have himg : c3 sb '' Z = c3 s '' Z := by
      suffices hsub : ∀ a₁ a₂ : Fin 3 → Bool, a₁ r = a₂ r → c3 a₁ '' Z ⊆ c3 a₂ '' Z from
        Set.Subset.antisymm (hsub sb s rfl) (hsub s sb rfl)
      intro a₁ a₂ har _ ⟨q, ⟨hqr, hqi⟩, hyeq⟩
      subst hyeq
      let j₀ : Fin 3 := if r = 0 then 1 else 0
      let j₁ : Fin 3 := if r = 2 then 1 else 2
      have hprod_ne : MvPolynomial.X j₀ * MvPolynomial.X j₁ ∉ q.asIdeal :=
        fun hm => (q.isPrime.mul_mem_iff_mem_or_mem.mp hm).elim
          (hqi j₀ (by fin_cases r <;> simp [j₀]))
          (hqi j₁ (by fin_cases r <;> simp [j₁]))
      let prodJ : P3 := MvPolynomial.X j₀ * MvPolynomial.X j₁
      let L : Type := Localization.Away prodJ
      have invX : ∀ i : Fin 3, i ≠ r → IsUnit (algebraMap P3 L (MvPolynomial.X i)) := by
        intro i hir
        have hu : IsUnit (algebraMap P3 L prodJ) :=
          IsLocalization.Away.algebraMap_isUnit prodJ
        dsimp [prodJ] at hu
        rw [map_mul] at hu
        have hor : i = j₀ ∨ i = j₁ := by fin_cases r <;> fin_cases i <;> simp [j₀, j₁] at hir ⊢
        rcases hor with rfl | rfl
        · exact isUnit_of_mul_isUnit_left hu
        · exact isUnit_of_mul_isUnit_right hu
      let tr : P3 →ₐ[ℂ] L := MvPolynomial.aeval fun i : Fin 3 =>
        if hi : i = r then algebraMap P3 L (MvPolynomial.X i)
        else if a₁ i = a₂ i then algebraMap P3 L (MvPolynomial.X i)
        else ↑(invX i hi).unit⁻¹
      have hcomm1 : ∀ i : Fin 3,
          Spec.map (CommRingCat.ofHom
            ((IsScalarTower.toAlgHom ℂ P3 L).comp
              (Polynomial.aeval (MvPolynomial.X i))).toRingHom) ≫
            c1 (a₁ i) =
          Spec.map (CommRingCat.ofHom
            (tr.comp (Polynomial.aeval (MvPolynomial.X i))).toRingHom) ≫ c1 (a₂ i) := by
        intro i
        by_cases hi : i = r
        · subst hi; rw [har]
          refine congrArg (fun φ : P1R →ₐ[ℂ] L =>
            Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ c1 (a₂ i)) (Polynomial.algHom_ext ?_)
          simp [tr]
        · by_cases hai : a₁ i = a₂ i
          · rw [hai]
            refine congrArg (fun φ : P1R →ₐ[ℂ] L =>
              Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ c1 (a₂ i)) (Polynomial.algHom_ext ?_)
            simp [tr, hi, hai]
          · let uL : Lˣ := if a₁ i then (invX i hi).unit else (invX i hi).unit⁻¹
            let r1ToL : R1 →ₐ[ℂ] L :=
              AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId ℂ L)
                { toFun := fun k => ((uL ^ (Multiplicative.toAdd k) : Lˣ) : L)
                  map_one' := by change ((uL ^ (0 : ℤ) : Lˣ) : L) = 1; rw [zpow_zero]; rfl
                  map_mul' := fun x y => by
                    change ((uL ^ (Multiplicative.toAdd x + Multiplicative.toAdd y) : Lˣ) : L) = _
                    rw [zpow_add, Units.val_mul] }
                (fun _ _ => Commute.all _ _)
            have hr1L : ∀ k : ℤ, r1ToL (AddMonoidAlgebra.single k 1) = ((uL ^ k : Lˣ) : L) :=
              fun k => (AddMonoidAlgebra.liftNC_single
                (Algebra.ofId ℂ L).toRingHom.toAddMonoidHom _ k 1).trans
                ((congrArg (· * _) (map_one (Algebra.ofId ℂ L))).trans (one_mul _))
            have hL1 : r1ToL.comp (polyToR1 (a₁ i)) =
                (IsScalarTower.toAlgHom ℂ P3 L).comp (Polynomial.aeval (MvPolynomial.X i)) := by
              apply Polynomial.algHom_ext
              simp only [AlgHom.comp_apply, polyToR1, Polynomial.aeval_X, hr1L,
                IsScalarTower.coe_toAlgHom']
              cases ha1 : a₁ i <;> simp [signZ, uL, ha1]
            have hL2 : r1ToL.comp (polyToR1 (a₂ i)) =
                tr.comp (Polynomial.aeval (MvPolynomial.X i)) := by
              apply Polynomial.algHom_ext
              simp only [AlgHom.comp_apply, polyToR1, Polynomial.aeval_X, hr1L]
              cases ha1 : a₁ i <;> cases ha2 : a₂ i
              · exact absurd (ha1.trans ha2.symm) hai
              · simp [signZ, uL, tr, hi, ha1, ha2]
              · simp [signZ, uL, tr, hi, ha1, ha2]
              · exact absurd (ha1.trans ha2.symm) hai
            calc Spec.map (CommRingCat.ofHom _) ≫ c1 (a₁ i)
                = Spec.map (CommRingCat.ofHom r1ToL.toRingHom) ≫
                    (Spec.map (CommRingCat.ofHom (polyToR1 (a₁ i)).toRingHom) ≫ c1 (a₁ i)) := by
                  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← hL1]; rfl
              _ = Spec.map (CommRingCat.ofHom r1ToL.toRingHom) ≫
                    (Spec.map (CommRingCat.ofHom (polyToR1 (a₂ i)).toRingHom) ≫ c1 (a₂ i)) := by
                  rw [← j1_eq_chart (a₁ i), ← j1_eq_chart (a₂ i)]
              _ = _ := by
                  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← hL2]; rfl
      have hcomm3 : Spec.map (CommRingCat.ofHom (algebraMap P3 L)) ≫ c3 a₁ =
          Spec.map (CommRingCat.ofHom tr.toRingHom) ≫ c3 a₂ := by
        let idAlg : P3 →ₐ[ℂ] L := IsScalarTower.toAlgHom ℂ P3 L
        change Spec.map (CommRingCat.ofHom idAlg.toRingHom) ≫ c3 a₁ = _
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, c3_proj_0 a₁ idAlg, c3_proj_0 a₂ tr]
          exact hcomm1 0
        · apply pullback.hom_ext
          · simp only [Category.assoc]
            exact (c3_proj_1 a₁ idAlg).trans ((hcomm1 1).trans (c3_proj_1 a₂ tr).symm)
          · simp only [Category.assoc]
            exact (c3_proj_2 a₁ idAlg).trans ((hcomm1 2).trans (c3_proj_2 a₂ tr).symm)
      have hqL : (q : PrimeSpectrum P3) ∈
          Set.range (PrimeSpectrum.comap (algebraMap P3 L)) := by
        rw [PrimeSpectrum.localization_away_comap_range L prodJ]
        exact hprod_ne
      rcases hqL with ⟨qL, hqL_eq⟩
      have hqL_spec : Spec.map (CommRingCat.ofHom (algebraMap P3 L)) qL = q := hqL_eq
      subst hqL_spec
      let q₂ : Spec (CommRingCat.of P3) := Spec.map (CommRingCat.ofHom tr.toRingHom) qL
      refine ⟨q₂, ⟨?_, ?_⟩, ?_⟩
      · change tr (MvPolynomial.X r) ∈ qL.asIdeal
        have hqr' : algebraMap P3 L (MvPolynomial.X r) ∈ qL.asIdeal := hqr
        simpa [tr] using hqr'
      · intro i hir hmi
        change tr (MvPolynomial.X i) ∈ qL.asIdeal at hmi
        have hu : IsUnit (tr (MvPolynomial.X i)) := by
          by_cases hai : a₁ i = a₂ i
          · simp only [tr, MvPolynomial.aeval_X, dif_neg hir, if_pos hai]
            exact invX i hir
          · simp only [tr, MvPolynomial.aeval_X, dif_neg hir, if_neg hai]
            exact Units.isUnit _
        exact qL.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmi hu)
      · exact (congr_fun (congrArg (fun h => (h.base : _ → _)) hcomm3) qL).symm
    rw [himg]
  rw [hclosure_eq]
  exact subset_closure ⟨p, hxr, rfl⟩

private lemma not_extendsRegularlyAt_primeX (b : Bool) (r : Fin 3) :
    ¬ OMA.S_mo_14751.ExtendsRegularlyAt emb1 fGlob (c3 (fun _ => b) (primeX r)) := by
  let sb : Fin 3 → Bool := fun _ => b
  have _ : IsOpenImmersion (c3 sb) := isOpenImmersion_c3 sb
  rintro ⟨U, hyU, g, hg⟩
  have hpU : primeX r ∈ (c3 sb) ⁻¹ᵁ U := hyU
  let Vopen : TopologicalSpace.Opens (PrimeSpectrum P3) := (c3 sb) ⁻¹ᵁ U
  have hpV : (primeX r : PrimeSpectrum P3) ∈ (Vopen : Set (PrimeSpectrum P3)) := hpU
  have hex_h : ∃ h : P3, (primeX r : PrimeSpectrum P3) ∈ PrimeSpectrum.basicOpen h ∧
      (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum P3)) ⊆ (Vopen : Set (PrimeSpectrum P3)) := by
    rcases PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hpV Vopen.2 with
      ⟨_, ⟨_, ⟨h, rfl⟩, rfl⟩, hph, hhU⟩
    exact ⟨h, hph, hhU⟩
  rcases hex_h with ⟨h, hph, hhU⟩
  have hh_not : h ∉ (primeX r).asIdeal := hph
  let Bh0 : TopologicalSpace.Opens (PrimeSpectrum P3) := PrimeSpectrum.basicOpen h
  let Bh : (Spec (CommRingCat.of P3)).Opens := Bh0
  let gBh : Γ(Spec (CommRingCat.of P3), Bh) :=
    (Spec (CommRingCat.of P3)).presheaf.map (homOfLE (show Bh ≤ (c3 sb) ⁻¹ᵁ U from hhU)).op
      ((c3 sb).app U g)
  let φ : P3 →+* R3 := (monChart sb).toRingHom
  let fSpec : XTorus ⟶ Spec (CommRingCat.of P3) := Spec.map (CommRingCat.ofHom φ)
  have hpull : fSpec.app Bh gBh = XTorus.presheaf.map (homOfLE le_top).op fGlob := by
    have happ := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.Hom.congr_app (emb1_eq_chart sb) U)) g
    have hcomp : (fSpec ≫ c3 sb).app U g = fSpec.app ((c3 sb) ⁻¹ᵁ U) ((c3 sb).app U g) := rfl
    have hnat := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (fSpec.naturality (homOfLE (show Bh ≤ (c3 sb) ⁻¹ᵁ U from hhU)).op)) ((c3 sb).app U g)
    have hres := congrArg (XTorus.presheaf.map
      (homOfLE (show fSpec ⁻¹ᵁ Bh ≤ emb1 ⁻¹ᵁ U from
        fun x hx => by rw [emb1_eq_chart sb]; exact hhU hx)).op) hg
    have hlhs : fSpec.app Bh gBh = XTorus.presheaf.map
        (homOfLE (show fSpec ⁻¹ᵁ Bh ≤ (fSpec ≫ c3 sb) ⁻¹ᵁ U from fun _ hx => hhU hx)).op
        (fSpec.app ((c3 sb) ⁻¹ᵁ U) ((c3 sb).app U g)) := hnat
    have hmid : XTorus.presheaf.map
        (homOfLE (show fSpec ⁻¹ᵁ Bh ≤ emb1 ⁻¹ᵁ U from
          fun x hx => by rw [emb1_eq_chart sb]; exact hhU hx)).op (emb1.app U g) =
        XTorus.presheaf.map
          (homOfLE (show fSpec ⁻¹ᵁ Bh ≤ (fSpec ≫ c3 sb) ⁻¹ᵁ U from fun _ hx => hhU hx)).op
          (fSpec.app ((c3 sb) ⁻¹ᵁ U) ((c3 sb).app U g)) := by
      have happ' : emb1.app U g =
          XTorus.presheaf.map
            (eqToHom (congrArg (· ⁻¹ᵁ U) (emb1_eq_chart sb))).op
            ((fSpec ≫ c3 sb).app U g) := happ
      rw [happ', ← Functor.map_comp_apply, hcomp]; rfl
    exact hlhs.trans (hmid.symm.trans (hres.trans (by rw [← Functor.map_comp_apply]; rfl)))
  let _ : Algebra P3 ((Spec.structureSheaf P3).1.obj (op Bh0)) :=
    StructureSheaf.openAlgebra P3 (op Bh0)
  have _ : IsLocalization.Away h ((Spec.structureSheaf P3).1.obj (op Bh0)) :=
    StructureSheaf.IsLocalization.to_basicOpen P3 h
  let gBh0 : (Spec.structureSheaf P3).1.obj (op Bh0) := gBh
  rcases IsLocalization.Away.surj h gBh0 with ⟨m, a, ham⟩
  have halg_eq : ∀ q : P3,
      fSpec.app Bh (algebraMap P3 ((Spec.structureSheaf P3).1.obj (op Bh0)) q) =
        XTorus.presheaf.map (homOfLE le_top).op
          ((Scheme.ΓSpecIso (CommRingCat.of R3)).inv (φ q)) := by
    intro q
    have hq : (algebraMap P3 ((Spec.structureSheaf P3).1.obj (op Bh0)) q :
        Γ(Spec (CommRingCat.of P3), Bh)) =
        (Spec (CommRingCat.of P3)).presheaf.map (homOfLE (le_top : Bh ≤ ⊤)).op
          ((Scheme.ΓSpecIso (CommRingCat.of P3)).inv q) := rfl
    rw [hq]
    have hnat := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (fSpec.naturality (homOfLE (le_top : Bh ≤ ⊤)).op))
      ((Scheme.ΓSpecIso (CommRingCat.of P3)).inv q)
    refine hnat.trans (congrArg (XTorus.presheaf.map (homOfLE le_top).op) ?_)
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm) q
  have hrelBh : XTorus.presheaf.map (homOfLE (le_top : fSpec ⁻¹ᵁ Bh ≤ ⊤)).op
      ((Scheme.ΓSpecIso (CommRingCat.of R3)).inv (φ (h ^ m) * fElem)) =
      XTorus.presheaf.map (homOfLE (le_top : fSpec ⁻¹ᵁ Bh ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of R3)).inv (φ a)) := by
    have hm1 : fSpec.app Bh (gBh0 * algebraMap P3 ((Spec.structureSheaf P3).1.obj (op Bh0)) h ^ m) =
        fSpec.app Bh gBh *
          fSpec.app Bh (algebraMap P3 ((Spec.structureSheaf P3).1.obj (op Bh0)) (h ^ m)) := by
      rw [← map_pow]; exact map_mul (fSpec.app Bh).hom gBh0 _
    have hm2 : fSpec.app Bh (algebraMap P3 ((Spec.structureSheaf P3).1.obj (op Bh0)) a) =
        fSpec.app Bh gBh *
          fSpec.app Bh (algebraMap P3 ((Spec.structureSheaf P3).1.obj (op Bh0)) (h ^ m)) := by
      rw [← hm1, ham]
    rw [map_mul, map_mul, ← halg_eq (h ^ m), ← halg_eq a, hm2, hpull, mul_comm]; rfl
  have hrelR : φ (prodX3 * a) = φ (h ^ m * (prodX3 ^ 2 + 1)) := by
    have hφf : φ prodX3 * fElem = φ (prodX3 ^ 2 + 1) := by
      have hv : stdBasis sb 0 + stdBasis sb 1 + stdBasis sb 2 =
          ![signZ b, signZ b, signZ b] := by
        ext i; fin_cases i <;> simp [stdBasis, sb]
      change monChart sb prodX3 * fElem = monChart sb (prodX3 ^ 2 + 1)
      rw [map_add, map_pow, sq, map_one, monChart, basisToR3_prodX3, hv, fElem,
        mul_add, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single]
      simp only [mul_one]
      have h1eq : (1 : R3) = AddMonoidAlgebra.single 0 1 := rfl
      cases b
      · rw [add_comm, h1eq]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine congrArg (fun v : Lat3 => AddMonoidAlgebra.single v (1 : ℂ)) ?_
          ext i; fin_cases i <;> simp [signZ]
        · refine congrArg (fun v : Lat3 => AddMonoidAlgebra.single v (1 : ℂ)) ?_
          ext i; fin_cases i <;> simp [signZ]
      · rw [h1eq]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine congrArg (fun v : Lat3 => AddMonoidAlgebra.single v (1 : ℂ)) ?_
          ext i; fin_cases i <;> simp [signZ]
        · refine congrArg (fun v : Lat3 => AddMonoidAlgebra.single v (1 : ℂ)) ?_
          ext i; fin_cases i <;> simp [signZ]
    let BhR0 : TopologicalSpace.Opens (PrimeSpectrum R3) := PrimeSpectrum.basicOpen (φ h)
    let BhR : XTorus.Opens := BhR0
    have hopen : fSpec ⁻¹ᵁ Bh = BhR := by
      ext x; rfl
    let _ : Algebra R3 ((Spec.structureSheaf R3).1.obj (op BhR0)) :=
      StructureSheaf.openAlgebra R3 (op BhR0)
    have _ : IsLocalization.Away (φ h) ((Spec.structureSheaf R3).1.obj (op BhR0)) :=
      StructureSheaf.IsLocalization.to_basicOpen R3 (φ h)
    have hresR : algebraMap R3 ((Spec.structureSheaf R3).1.obj (op BhR0))
        (φ (h ^ m) * fElem - φ a) = 0 := by
      have hsub : XTorus.presheaf.map (homOfLE (le_top : fSpec ⁻¹ᵁ Bh ≤ ⊤)).op
          ((Scheme.ΓSpecIso (CommRingCat.of R3)).inv (φ (h ^ m) * fElem - φ a)) = 0 := by
        rw [map_sub, map_sub, hrelBh, sub_self]
      have hcast := congrArg (XTorus.presheaf.map (eqToHom hopen.symm).op) hsub
      rw [map_zero, ← Functor.map_comp_apply] at hcast
      exact hcast
    let _ : IsDomain R3 := isDomain_R3
    rcases (IsLocalization.map_eq_zero_iff (Submonoid.powers (φ h))
      ((Spec.structureSheaf R3).1.obj (op BhR0)) _).mp hresR with ⟨⟨_, k, rfl⟩, hk⟩
    have hφh_ne : φ h ≠ 0 := by
      intro h0
      have hinj : Function.Injective φ := by
        intro x y hxy
        rcases (@IsLocalization.eq_iff_exists P3 _ (Submonoid.powers prodX3) R3 _
          φ.toAlgebra (monChart_isLoc sb)).mp hxy with ⟨⟨_, n, rfl⟩, hn⟩
        have hpn : prodX3 ^ n ≠ 0 := pow_ne_zero n
          (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))
            (MvPolynomial.X_ne_zero 2))
        exact mul_left_cancel₀ hpn hn
      have : h = 0 := hinj (h0.trans (map_zero φ).symm)
      exact hh_not (this ▸ (primeX r).asIdeal.zero_mem)
    have hdiff : φ (h ^ m) * fElem = φ a :=
      sub_eq_zero.mp (mul_left_cancel₀ (pow_ne_zero k hφh_ne) (by simpa using hk))
    rw [map_mul, map_mul, ← hφf, ← hdiff]
    ring
  have heqP : prodX3 * a = h ^ m * (prodX3 ^ 2 + 1) := by
    rcases (@IsLocalization.eq_iff_exists P3 _ (Submonoid.powers prodX3) R3 _
      φ.toAlgebra (monChart_isLoc sb)).mp hrelR with ⟨⟨_, n, rfl⟩, hn⟩
    have hpn : prodX3 ^ n ≠ 0 := pow_ne_zero n
      (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))
        (MvPolynomial.X_ne_zero 2))
    exact mul_left_cancel₀ hpn hn
  have hmem_rhs : h ^ m * (prodX3 ^ 2 + 1) ∈ (primeX r).asIdeal := by
    rw [← heqP]
    refine Ideal.mul_mem_right a _ ?_
    dsimp [prodX3]
    fin_cases r
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  rcases (primeX r).isPrime.mul_mem_iff_mem_or_mem.mp hmem_rhs with hhm | h1
  · exact hh_not ((primeX r).isPrime.mem_of_pow_mem m hhm)
  · have hpx : prodX3 ∈ (primeX r).asIdeal := by
      dsimp [prodX3]
      fin_cases r
      · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
      · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    have hone : (1 : P3) ∈ (primeX r).asIdeal := by
      have hsq : prodX3 ^ 2 ∈ (primeX r).asIdeal := by rw [sq]; exact Ideal.mul_mem_left _ _ hpx
      simpa using (primeX r).asIdeal.sub_mem h1 hsq
    exact (primeX r).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hone isUnit_one)

private lemma poles_emb1 :
    ∀ D ∈ irreducibleComponents ↥((Set.range emb1 : Set P13)ᶜ),
      OMA.S_mo_14751.HasPoleAlong emb1 fGlob (Subtype.val '' D) := by
  have _ := isOpenImmersion_emb1
  let S : Set P13 := (Set.range emb1 : Set P13)ᶜ
  have hclosed_bdry : IsClosed S := emb1.isOpenEmbedding.isOpen_range.isClosed_compl
  intro D₀ hD₀
  let D : Set P13 := Subtype.val '' D₀
  have hDsub : D ⊆ S := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hDirr : IsIrreducible D := hD₀.1.image Subtype.val continuous_subtype_val.continuousOn
  have hDmax : ∀ E : Set P13, E ⊆ S → IsIrreducible E → D ⊆ E → E ⊆ D := by
    intro E hES hEirr hDE
    have hpre_irr : IsIrreducible ((Subtype.val : S → P13) ⁻¹' E) := by
      rcases hEirr.nonempty with ⟨y, hy⟩
      refine ⟨⟨⟨y, hES hy⟩, hy⟩, ?_⟩
      intro u v hu hv ⟨a, haE, haU⟩ ⟨b, hbE, hbV⟩
      rcases isOpen_induced_iff.mp hu with ⟨U, hUo, rfl⟩
      rcases isOpen_induced_iff.mp hv with ⟨V, hVo, rfl⟩
      rcases hEirr.isPreirreducible U V hUo hVo ⟨a.1, haE, haU⟩ ⟨b.1, hbE, hbV⟩ with
        ⟨w, hwE, hwU, hwV⟩
      exact ⟨⟨w, hES hwE⟩, hwE, ⟨hwU, hwV⟩⟩
    have hD₀le : D₀ ⊆ (Subtype.val : S → P13) ⁻¹' E := fun x hx => hDE ⟨x, hx, rfl⟩
    have hle := hD₀.2 hpre_irr hD₀le
    intro y hyE
    exact ⟨⟨y, hES hyE⟩, hle hyE, rfl⟩
  have hcov : D ⊆ ⋃ p : Bool × Fin 3, closure {c3 (fun _ => p.1) (primeX p.2)} := by
    intro y hy
    rcases Set.mem_iUnion.mp (bdry_subset_six (hDsub hy)) with ⟨b, hb⟩
    rcases Set.mem_iUnion.mp hb with ⟨r, hr⟩
    exact Set.mem_iUnion.mpr ⟨(b, r), hr⟩
  have hsub_one : ∃ p : Bool × Fin 3, D ⊆ closure {c3 (fun _ => p.1) (primeX p.2)} := by
    by_contra hall
    have hopen : ∀ p : Bool × Fin 3,
        (D ∩ (closure {c3 (fun _ => p.1) (primeX p.2)})ᶜ).Nonempty := by
      intro p
      have hnp : ¬ D ⊆ closure {c3 (fun _ => p.1) (primeX p.2)} := fun h => hall ⟨p, h⟩
      rcases Set.not_subset.mp hnp with ⟨y, hyD, hyn⟩
      exact ⟨y, hyD, hyn⟩
    have hinter : (D ∩ ⋂ p : Bool × Fin 3, (closure {c3 (fun _ => p.1) (primeX p.2)})ᶜ).Nonempty := by
      have hfin : ∀ F : Finset (Bool × Fin 3),
          (D ∩ ⋂ p ∈ F, (closure {c3 (fun _ => p.1) (primeX p.2)})ᶜ).Nonempty := by
        intro F
        induction F using Finset.induction_on with
        | empty => simpa using hDirr.nonempty
        | insert a F _ ih =>
          simp only [Finset.set_biInter_insert]
          rcases hDirr.isPreirreducible _ _ isClosed_closure.isOpen_compl
            (isOpen_biInter_finset fun _ _ => isClosed_closure.isOpen_compl)
            (hopen a) ih with ⟨w, hwD, hwa, hwF⟩
          exact ⟨w, hwD, hwa, hwF⟩
      simpa using hfin Finset.univ
    rcases hinter with ⟨y, hyD, hyn⟩
    rcases Set.mem_iUnion.mp (hcov hyD) with ⟨p, hp⟩
    exact Set.mem_iInter.mp hyn p hp
  rcases hsub_one with ⟨⟨b, r⟩, hDle⟩
  have hCb_sub : closure {c3 (fun _ => b) (primeX r)} ⊆ S := by
    refine closure_minimal (Set.singleton_subset_iff.mpr ?_) hclosed_bdry
    intro hmem
    have hB : primeX r ∈ {p : Spec (CommRingCat.of P3) | prodX3 ∉ p.asIdeal} := by
      rw [← c3_preimage_emb1 (fun _ => b)]; exact hmem
    have hpx : prodX3 ∈ (primeX r).asIdeal := by
      dsimp [prodX3]
      fin_cases r
      · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
      · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    exact hB hpx
  have hDeq : D = closure {c3 (fun _ => b) (primeX r)} :=
    Set.Subset.antisymm hDle (hDmax _ hCb_sub isIrreducible_singleton.closure hDle)
  refine ⟨c3 (fun _ => b) (primeX r), ?_, not_extendsRegularlyAt_primeX b r⟩
  change closure {c3 (fun _ => b) (primeX r)} = D
  exact hDeq.symm

private lemma poles_precomp_aut {X Y : Scheme} (τ τ' : X ⟶ X) (hinv : τ' ≫ τ = 𝟙 X)
    (i : X ⟶ Y) (f : Γ(X, ⊤)) (hf : τ.appTop f = f)
    (hpoles : ∀ D ∈ irreducibleComponents ↥((Set.range i : Set Y)ᶜ),
      OMA.S_mo_14751.HasPoleAlong i f (Subtype.val '' D)) :
    ∀ D ∈ irreducibleComponents ↥((Set.range (τ ≫ i) : Set Y)ᶜ),
      OMA.S_mo_14751.HasPoleAlong (τ ≫ i) f (Subtype.val '' D) := by
  have hrange : (Set.range (τ ≫ i) : Set Y) = Set.range i := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    have hsurj : Function.Surjective τ := fun x => ⟨τ' x, by
      have hx : (τ' ≫ τ) x = (𝟙 X) x := by rw [hinv]
      simpa using hx⟩
    rw [hsurj.range_eq, Set.image_univ]
  intro D hD
  let eHomeo : ↥((Set.range (τ ≫ i) : Set Y)ᶜ) ≃ₜ ↥((Set.range i : Set Y)ᶜ) :=
    Homeomorph.setCongr (congrArg Compl.compl hrange)
  have hD1 : eHomeo '' D ∈ irreducibleComponents ↥((Set.range i : Set Y)ᶜ) := by
    rcases hD with ⟨hDirr, hDmax⟩
    refine ⟨hDirr.image eHomeo eHomeo.continuous.continuousOn, fun T hT hDT => ?_⟩
    have hsub : D ⊆ eHomeo.symm '' T := fun x hx =>
      ⟨eHomeo x, hDT ⟨x, hx, rfl⟩, eHomeo.symm_apply_apply x⟩
    have heq : eHomeo.symm '' T ⊆ D :=
      hDmax (hT.image eHomeo.symm eHomeo.symm.continuous.continuousOn) hsub
    intro w hw
    have hm := Set.mem_image_of_mem eHomeo (heq ⟨w, hw, rfl⟩)
    rwa [eHomeo.apply_symm_apply] at hm
  have himg_eq : (Subtype.val '' (eHomeo '' D) : Set Y) = Subtype.val '' D := by
    ext z; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨eHomeo x, ⟨x, hx, rfl⟩, rfl⟩
  rcases hpoles (eHomeo '' D) hD1 with ⟨y, hygen, hnot⟩
  rw [himg_eq] at hygen
  refine ⟨y, hygen, ?_⟩
  rintro ⟨U, hyU, g, hg⟩
  refine hnot ⟨U, hyU, g, ?_⟩
  have hopen_eq : i ⁻¹ᵁ U = τ' ⁻¹ᵁ (τ ⁻¹ᵁ (i ⁻¹ᵁ U)) := by
    ext x
    have hx : (τ' ≫ τ) x = x := by rw [hinv]; rfl
    exact iff_of_eq (congrArg (· ∈ i ⁻¹ᵁ U) hx.symm)
  have h1 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.Hom.congr_app hinv (i ⁻¹ᵁ U))) (i.app U g)
  have h2 : (τ' ≫ τ).app (i ⁻¹ᵁ U) (i.app U g) =
      τ'.app (τ ⁻¹ᵁ (i ⁻¹ᵁ U)) ((τ ≫ i).app U g) := rfl
  rw [h2, hg] at h1
  have hnat := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (τ'.naturality (homOfLE (le_top : τ ⁻¹ᵁ (i ⁻¹ᵁ U) ≤ ⊤)).op)) f
  have htop : τ'.app ⊤ f = f := by
    have ht := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.Hom.congr_app hinv ⊤)) f
    have hl : (τ' ≫ τ).app ⊤ f = τ'.app ⊤ f := by
      change τ'.app ⊤ (τ.appTop f) = _
      rw [hf]
    have hr : ((𝟙 X : X ⟶ X).app ⊤ ≫
        X.presheaf.map (eqToHom (by rfl)).op) f = f := by simp
    exact hl.symm.trans (ht.trans hr)
  have hrhs : τ'.app (τ ⁻¹ᵁ (i ⁻¹ᵁ U))
      (X.presheaf.map (homOfLE (le_top : τ ⁻¹ᵁ (i ⁻¹ᵁ U) ≤ ⊤)).op f) =
      X.presheaf.map (homOfLE le_top).op f :=
    hnat.trans (congrArg (X.presheaf.map (homOfLE le_top).op) htop)
  have h1' : X.presheaf.map
      (homOfLE (le_top : τ' ⁻¹ᵁ (τ ⁻¹ᵁ (i ⁻¹ᵁ U)) ≤ ⊤)).op f =
      ((𝟙 X : X ⟶ X).app (i ⁻¹ᵁ U) ≫
        X.presheaf.map (eqToHom hopen_eq.symm).op) (i.app U g) :=
    hrhs.symm.trans h1
  have hback := congrArg (X.presheaf.map (eqToHom hopen_eq).op) h1'
  have hrhs2 : X.presheaf.map (eqToHom hopen_eq).op
      (((𝟙 X : X ⟶ X).app (i ⁻¹ᵁ U) ≫
        X.presheaf.map (eqToHom hopen_eq.symm).op) (i.app U g)) = i.app U g := by
    change X.presheaf.map (eqToHom hopen_eq).op
      (X.presheaf.map (eqToHom hopen_eq.symm).op (i.app U g)) = _
    exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (X.presheaf.map_comp (eqToHom hopen_eq.symm).op (eqToHom hopen_eq).op))
      (i.app U g)).symm.trans (by
        rw [← op_comp, eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]; rfl)
  have hlhs2 : X.presheaf.map (eqToHom hopen_eq).op
      (X.presheaf.map (homOfLE le_top).op f) =
      X.presheaf.map (homOfLE le_top).op f :=
    (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (X.presheaf.map_comp _ _)) f).symm.trans rfl
  exact hrhs2.symm.trans (hback.symm.trans hlhs2)

private lemma poles_emb2 :
    ∀ D ∈ irreducibleComponents ↥((Set.range emb2 : Set P13)ᶜ),
      OMA.S_mo_14751.HasPoleAlong emb2 fGlob (Subtype.val '' D) :=
  poles_precomp_aut tau tauInv inv_tau emb1 fGlob tau_appTop_fGlob poles_emb1

end PolesOnFactors

section DiagonalClosure

private noncomputable abbrev WScheme : Scheme := pullback pP13 pP13

private noncomputable def diagMap : XTorus ⟶ WScheme :=
  pullback.lift emb1 emb2 (emb1_comp_pP13.trans emb2_comp_pP13.symm)

private lemma quasiCompact_diagMap : QuasiCompact diagMap := by
  have _ : IsProper pP13 := isProper_pP13
  let pW : WScheme ⟶ S0 := pullback.fst pP13 pP13 ≫ pP13
  have _ : IsSeparated pW := by dsimp [pW]; infer_instance
  have _ : QuasiCompact (diagMap ≫ pW) := by
    have hcomp : diagMap ≫ pW = pXTorus := by
      dsimp [diagMap, pW]
      rw [pullback.lift_fst_assoc, emb1_comp_pP13]
    rw [hcomp]
    infer_instance
  exact QuasiCompact.of_comp diagMap pW

private noncomputable def c6 (s₁ s₂ : Fin 3 → Bool) : Spec (CommRingCat.of P6) ⟶ WScheme :=
  prodChart pP13 pP13 (c3 s₁) (c3_comp_pP13 s₁) (c3 s₂) (c3_comp_pP13 s₂) p3TensorP3Equiv

private lemma isOpenImmersion_c6 (s₁ s₂ : Fin 3 → Bool) : IsOpenImmersion (c6 s₁ s₂) := by
  have _ := isOpenImmersion_c3 s₁
  have _ := isOpenImmersion_c3 s₂
  exact isOpenImmersion_prodChart pP13 pP13 (c3 s₁) (c3_comp_pP13 s₁) (c3 s₂) (c3_comp_pP13 s₂)
    p3TensorP3Equiv

private lemma cover_c6 (w : WScheme) : ∃ s₁ s₂ : Fin 3 → Bool, w ∈ Set.range (c6 s₁ s₂) := by
  rcases cover_c3 (pullback.fst pP13 pP13 w) with ⟨s₁, hs₁⟩
  rcases cover_c3 (pullback.snd pP13 pP13 w) with ⟨s₂, hs₂⟩
  have _ := isOpenImmersion_c3 s₁
  have _ := isOpenImmersion_c3 s₂
  exact ⟨s₁, s₂, prodChart_cover pP13 pP13 (c3 s₁) (c3_comp_pP13 s₁) (c3 s₂) (c3_comp_pP13 s₂)
    p3TensorP3Equiv w hs₁ hs₂⟩

private lemma diagMap_eq_c6 (s₁ s₂ : Fin 3 → Bool) :
    diagMap = Spec.map (CommRingCat.ofHom (phi6 s₁ s₂).toRingHom) ≫ c6 s₁ s₂ := by
  have hemb2 : emb2 =
      Spec.map (CommRingCat.ofHom (twistAlg.toAlgHom.comp (monChart s₂)).toRingHom) ≫ c3 s₂ := by
    dsimp [emb2, tau]
    rw [emb1_eq_chart s₂, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    rfl
  refine prodChart_lift pP13 pP13 (c3 s₁) (c3_comp_pP13 s₁) (c3 s₂) (c3_comp_pP13 s₂)
    p3TensorP3Equiv (monChart s₁) (twistAlg.toAlgHom.comp (monChart s₂))
    _ (emb1_eq_chart s₁) _ hemb2 _ (phi6 s₁ s₂) ?_ ?_
  · apply MvPolynomial.algHom_ext
    intro r
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.includeLeft_apply,
      p3TensorP3Equiv_X_left, phi6, monChart, basisToR3, MvPolynomial.aeval_X]
    fin_cases r <;> (congr 1; ext i; fin_cases i <;> simp [chartGen, stdBasis])
  · apply MvPolynomial.algHom_ext
    intro r
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
      p3TensorP3Equiv_X_right, phi6, monChart, basisToR3, MvPolynomial.aeval_X,
      AlgEquiv.toAlgHom_apply, twistAlg, AddMonoidAlgebra.domCongr_single]
    fin_cases r <;> (congr 1; ext i; fin_cases i <;> simp [chartGen, stdBasis, twistEquiv])

private noncomputable def affineU6 (s₁ s₂ : Fin 3 → Bool) : WScheme.affineOpens :=
  let _ := isOpenImmersion_c6 s₁ s₂
  ⟨(c6 s₁ s₂).opensRange, isAffineOpen_opensRange (c6 s₁ s₂)⟩

private noncomputable def sectionEquivP6 (s₁ s₂ : Fin 3 → Bool) :
    Γ(WScheme, (affineU6 s₁ s₂).1) ≃+* P6 := by
  have _ := isOpenImmersion_c6 s₁ s₂
  have hopen : (affineU6 s₁ s₂).1 = (c6 s₁ s₂) ''ᵁ ⊤ := by
    ext y; change y ∈ Set.range (c6 s₁ s₂) ↔ y ∈ (c6 s₁ s₂) '' Set.univ
    rw [Set.image_univ]
  exact (WScheme.presheaf.mapIso (eqToIso hopen).op.symm ≪≫
    (c6 s₁ s₂).appIso ⊤ ≪≫
    Scheme.ΓSpecIso (CommRingCat.of P6)).commRingCatIsoToRingEquiv

private lemma diagMap_app_eq_phi6 (s₁ s₂ : Fin 3 → Bool) (u : Γ(WScheme, (affineU6 s₁ s₂).1)) :
    diagMap.app (affineU6 s₁ s₂).1 u =
      XTorus.presheaf.map (homOfLE le_top).op
        ((Scheme.ΓSpecIso (CommRingCat.of R3)).inv
          (phi6 s₁ s₂ (sectionEquivP6 s₁ s₂ u))) := by
  have _ := isOpenImmersion_c6 s₁ s₂
  let ψ : XTorus ⟶ Spec (CommRingCat.of P6) :=
    Spec.map (CommRingCat.ofHom (phi6 s₁ s₂).toRingHom)
  have hopen : (affineU6 s₁ s₂).1 = (c6 s₁ s₂) ''ᵁ ⊤ := by
    ext y; change y ∈ Set.range (c6 s₁ s₂) ↔ y ∈ (c6 s₁ s₂) '' Set.univ
    rw [Set.image_univ]
  have htop : (c6 s₁ s₂) ⁻¹ᵁ (affineU6 s₁ s₂).1 = ⊤ := by
    ext x; exact ⟨fun _ => trivial, fun _ => ⟨x, rfl⟩⟩
  let uTop : Γ(Spec (CommRingCat.of P6), ⊤) :=
    (Spec (CommRingCat.of P6)).presheaf.map (eqToHom htop.symm).op
      ((c6 s₁ s₂).app (affineU6 s₁ s₂).1 u)
  have hsec : (Scheme.ΓSpecIso (CommRingCat.of P6)).inv (sectionEquivP6 s₁ s₂ u) = uTop := by
    have h1 : (Scheme.ΓSpecIso (CommRingCat.of P6)).inv (sectionEquivP6 s₁ s₂ u) =
        ((c6 s₁ s₂).appIso ⊤).hom (WScheme.presheaf.map (eqToHom hopen.symm).op u) :=
      (Scheme.ΓSpecIso (CommRingCat.of P6)).hom_inv_id_apply _
    rw [h1]
    have h2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      ((c6 s₁ s₂).appIso_hom ⊤)) (WScheme.presheaf.map (eqToHom hopen.symm).op u)
    refine h2.trans ?_
    have hnat := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      ((c6 s₁ s₂).naturality (eqToHom hopen.symm).op)) u
    change (Spec (CommRingCat.of P6)).presheaf.map _
      ((c6 s₁ s₂).app _ (WScheme.presheaf.map (eqToHom hopen.symm).op u)) = uTop
    have hnat' : (c6 s₁ s₂).app ((c6 s₁ s₂) ''ᵁ ⊤)
        (WScheme.presheaf.map (eqToHom hopen.symm).op u) =
        (Spec (CommRingCat.of P6)).presheaf.map
          (eqToHom (congrArg ((c6 s₁ s₂) ⁻¹ᵁ ·) hopen.symm)).op
          ((c6 s₁ s₂).app (affineU6 s₁ s₂).1 u) := hnat
    rw [hnat']
    dsimp [uTop]
    rw [← Functor.map_comp_apply]
    rfl
  have hfac : diagMap = ψ ≫ c6 s₁ s₂ := diagMap_eq_c6 s₁ s₂
  have happ := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.Hom.congr_app hfac (affineU6 s₁ s₂).1)) u
  have hu : (c6 s₁ s₂).app (affineU6 s₁ s₂).1 u =
      (Spec (CommRingCat.of P6)).presheaf.map (eqToHom htop).op uTop := by
    dsimp [uTop]; rw [← Functor.map_comp_apply]; simp
  have hnat := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (ψ.naturality (eqToHom htop).op)) uTop
  have hnat2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (phi6 s₁ s₂).toRingHom)).symm)
    (sectionEquivP6 s₁ s₂ u)
  have hstep1 : (ψ ≫ c6 s₁ s₂).app (affineU6 s₁ s₂).1 u =
      ψ.app ((c6 s₁ s₂) ⁻¹ᵁ (affineU6 s₁ s₂).1) ((c6 s₁ s₂).app (affineU6 s₁ s₂).1 u) := rfl
  have hstep2 : ψ.app ((c6 s₁ s₂) ⁻¹ᵁ (affineU6 s₁ s₂).1)
      ((c6 s₁ s₂).app (affineU6 s₁ s₂).1 u) =
      XTorus.presheaf.map (homOfLE le_top).op (ψ.app ⊤ uTop) := by
    rw [hu]; exact hnat
  have htop2 : ψ.app ⊤ uTop =
      (Scheme.ΓSpecIso (CommRingCat.of R3)).inv (phi6 s₁ s₂ (sectionEquivP6 s₁ s₂ u)) := by
    rw [← hsec]; exact hnat2
  have hcomb : (ψ ≫ c6 s₁ s₂).app (affineU6 s₁ s₂).1 u =
      XTorus.presheaf.map (homOfLE le_top).op
        ((Scheme.ΓSpecIso (CommRingCat.of R3)).inv (phi6 s₁ s₂ (sectionEquivP6 s₁ s₂ u))) :=
    hstep1.trans (hstep2.trans (congrArg _ htop2))
  refine happ.trans ?_
  change XTorus.presheaf.map _ ((ψ ≫ c6 s₁ s₂).app (affineU6 s₁ s₂).1 u) = _
  rw [hcomb, ← Functor.map_comp_apply]
  rfl

private noncomputable def quotChartEquiv (s₁ s₂ : Fin 3 → Bool) :
    (Γ(WScheme, (affineU6 s₁ s₂).1) ⧸ diagMap.ker.ideal (affineU6 s₁ s₂)) ≃+*
      monSubring (chartMonoid s₁ s₂) := by
  have _ : QuasiCompact diagMap := quasiCompact_diagMap
  let f : Γ(WScheme, (affineU6 s₁ s₂).1) →+* R3 :=
    (phi6 s₁ s₂).toRingHom.comp (sectionEquivP6 s₁ s₂).toRingHom
  have hker : diagMap.ker.ideal (affineU6 s₁ s₂) = RingHom.ker f := by
    rw [Scheme.Hom.ker_apply]
    ext u
    simp only [RingHom.mem_ker, diagMap_app_eq_phi6, f, RingHom.coe_comp, Function.comp_apply]
    have htop : diagMap ⁻¹ᵁ (affineU6 s₁ s₂).1 = ⊤ := by
      ext x
      change diagMap x ∈ Set.range (c6 s₁ s₂) ↔ True
      rw [diagMap_eq_c6 s₁ s₂]
      exact ⟨fun _ => trivial, fun _ => ⟨_, rfl⟩⟩
    have hiso : IsIso (XTorus.presheaf.map (homOfLE (le_top : diagMap ⁻¹ᵁ (affineU6 s₁ s₂).1 ≤ ⊤)).op) := by
      rw [show (homOfLE (le_top : diagMap ⁻¹ᵁ (affineU6 s₁ s₂).1 ≤ ⊤)) = eqToHom htop from rfl]
      infer_instance
    constructor
    · intro h0
      have hback := congrArg (XTorus.presheaf.map (eqToHom htop.symm).op) h0
      rw [map_zero, ← Functor.map_comp_apply] at hback
      have h1 : (Scheme.ΓSpecIso (CommRingCat.of R3)).inv
          (phi6 s₁ s₂ (sectionEquivP6 s₁ s₂ u)) = 0 := by simpa using hback
      have h2 := congrArg (Scheme.ΓSpecIso (CommRingCat.of R3)).hom h1
      simpa using h2
    · intro h0
      have h0' : phi6 s₁ s₂ (sectionEquivP6 s₁ s₂ u) = 0 := h0
      rw [h0', map_zero, map_zero]
  have hrange : f.range = monSubring (chartMonoid s₁ s₂) := by
    rw [← range_phi6 s₁ s₂]
    ext r
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨sectionEquivP6 s₁ s₂ u, rfl⟩
    · rintro ⟨q, rfl⟩; exact ⟨(sectionEquivP6 s₁ s₂).symm q, by simp [f]⟩
  exact (Ideal.quotEquivOfEq hker).trans
    ((RingHom.quotientKerEquivRange f).trans (RingEquiv.subringCongr hrange))

private lemma isNormalScheme_Xbar : OMA.S_mo_14751.IsNormalScheme diagMap.image := by
  have _ : QuasiCompact diagMap := quasiCompact_diagMap
  let _ : IsDomain R3 := isDomain_R3
  have _ : IsIntegral XTorus := isNormalScheme_XTorus.1
  have hne : Nonempty diagMap.image := ⟨diagMap.toImage (Classical.arbitrary XTorus)⟩
  have hdense : DenseRange diagMap.toImage :=
    (inferInstance : IsDominant diagMap.toImage).denseRange
  have hirr : IsIrreducible (Set.univ : Set diagMap.image) := by
    rw [← hdense.closure_range, ← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ (X := XTorus)).image diagMap.toImage
      diagMap.toImage.base.hom.continuous.continuousOn).closure
  have _ : IrreducibleSpace diagMap.image :=
    { isPreirreducible_univ := hirr.isPreirreducible, toNonempty := hne }
  refine isNormalScheme_of_affine_cover diagMap.image fun y => ?_
  rcases cover_c6 (diagMap.imageι y) with ⟨s₁, s₂, hmem⟩
  let U := affineU6 s₁ s₂
  have _ : IsOpenImmersion (diagMap.ker.subschemeCover.f U) :=
    diagMap.ker.subschemeCover.map_prop U
  have hy : y ∈ (diagMap.ker.subschemeCover.f U).opensRange := by
    rw [Scheme.IdealSheafData.opensRange_subschemeCover_map]
    exact hmem
  rcases hy with ⟨p, rfl⟩
  let e := quotChartEquiv s₁ s₂
  have _ : IsDomain (monSubring (chartMonoid s₁ s₂)) := inferInstance
  have _ : IsIntegrallyClosed (monSubring (chartMonoid s₁ s₂)) :=
    isIntegrallyClosed_monSubring (chartMonoid s₁ s₂) (chartMonoid_has_facets s₁ s₂)
  have hdomQ : IsDomain (Γ(WScheme, U.1) ⧸ diagMap.ker.ideal U) :=
    e.toMulEquiv.isDomain (monSubring (chartMonoid s₁ s₂))
  have hicQ : IsIntegrallyClosed (Γ(WScheme, U.1) ⧸ diagMap.ker.ideal U) :=
    isIntegrallyClosed_of_ringEquiv e.symm
  exact ⟨Γ(WScheme, U.1) ⧸ diagMap.ker.ideal U, inferInstance, hdomQ, hicQ,
    diagMap.ker.subschemeCover.f U, diagMap.ker.subschemeCover.map_prop U, p, rfl⟩

end DiagonalClosure

section WitnessBoundaryNoPole

private def s1Wit : Fin 3 → Bool := ![false, true, false]
private def s2Wit : Fin 3 → Bool := ![false, true, true]

private def witBasis : Fin 3 → Lat3
  | 0 => ![-1, 0, 0]
  | 1 => ![1, 1, 0]
  | 2 => ![0, 0, -1]

private noncomputable def abcToR : P3 →ₐ[ℂ] R3 := basisToR3 witBasis

private def witDual (m : Lat3) : Lat3 := ![m 1 - m 0, m 1, -m 2]

private lemma abcToR_isLoc :
    @IsLocalization.Away P3 _ prodX3 R3 _ abcToR.toRingHom.toAlgebra := by
  refine basisToR3_isLoc witBasis witDual ?_ ?_ ?_ ?_
  · intro a b; ext r; fin_cases r <;> (simp [witDual]; try omega)
  · intro r; fin_cases r <;> simp [witBasis, witDual]
  · intro d r; fin_cases r <;> (simp [witDual, linComb3, witBasis]; try omega)
  · intro m; ext r; fin_cases r <;> simp [witDual, witBasis]

private lemma abcToR_injective : Function.Injective abcToR :=
  basisToR3_injective witBasis witDual fun d r => by
    fin_cases r <;> (simp [witDual, linComb3, witBasis]; try omega)

private lemma range_abcToR_eq_wit :
    abcToR.toRingHom.range = monSubring (chartMonoid s1Wit s2Wit) := by
  rw [← range_phi6 s1Wit s2Wit]
  let g6 : Fin 6 → P3
    | 0 => MvPolynomial.X 0
    | 1 => MvPolynomial.X 0 * MvPolynomial.X 1
    | 2 => MvPolynomial.X 2
    | 3 => MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
    | 4 => MvPolynomial.X 1
    | 5 => MvPolynomial.X 0 * MvPolynomial.X 1
  let g3 : Fin 3 → P6
    | 0 => MvPolynomial.X 0
    | 1 => MvPolynomial.X 4
    | 2 => MvPolynomial.X 2
  let p6ToP3 : P6 →ₐ[ℂ] P3 := MvPolynomial.aeval g6
  let p3ToP6 : P3 →ₐ[ℂ] P6 := MvPolynomial.aeval g3
  have h1 : abcToR.comp p6ToP3 = phi6 s1Wit s2Wit := by
    apply MvPolynomial.algHom_ext
    intro i
    have hX : ∀ r : Fin 3, abcToR (MvPolynomial.X r) =
        AddMonoidAlgebra.single (witBasis r) 1 := fun r => MvPolynomial.aeval_X _ r
    have hP : phi6 s1Wit s2Wit (MvPolynomial.X i) =
        AddMonoidAlgebra.single (chartGen s1Wit s2Wit i) 1 := MvPolynomial.aeval_X _ i
    rw [AlgHom.comp_apply, show p6ToP3 (MvPolynomial.X i) = g6 i from MvPolynomial.aeval_X _ i, hP]
    fin_cases i <;> (
      dsimp [g6]
      simp only [map_mul, hX, AddMonoidAlgebra.single_mul_single, mul_one]
      refine congrArg (fun v : Lat3 => AddMonoidAlgebra.single v (1 : ℂ)) ?_
      ext r; fin_cases r <;> simp [witBasis, chartGen, s1Wit, s2Wit, signZ])
  have h2 : (phi6 s1Wit s2Wit).comp p3ToP6 = abcToR := by
    apply MvPolynomial.algHom_ext
    intro r
    have hX : abcToR (MvPolynomial.X r) =
        AddMonoidAlgebra.single (witBasis r) 1 := MvPolynomial.aeval_X _ r
    have hP : ∀ i : Fin 6, phi6 s1Wit s2Wit (MvPolynomial.X i) =
        AddMonoidAlgebra.single (chartGen s1Wit s2Wit i) 1 := fun i => MvPolynomial.aeval_X _ i
    rw [AlgHom.comp_apply, show p3ToP6 (MvPolynomial.X r) = g3 r from MvPolynomial.aeval_X _ r, hX]
    fin_cases r <;> (
      dsimp [g3]; rw [hP]
      refine congrArg (fun v : Lat3 => AddMonoidAlgebra.single v (1 : ℂ)) ?_
      ext i; fin_cases i <;> simp [witBasis, chartGen, s1Wit, s2Wit, signZ])
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨p3ToP6 q, AlgHom.congr_fun h2 q⟩
  · rintro ⟨q, rfl⟩
    exact ⟨p6ToP3 q, AlgHom.congr_fun h1 q⟩

private noncomputable def p3EquivWitQuot :
    P3 ≃+* (Γ(WScheme, (affineU6 s1Wit s2Wit).1) ⧸
      diagMap.ker.ideal (affineU6 s1Wit s2Wit)) :=
  ((RingEquiv.ofBijective abcToR.toRingHom.rangeRestrict
    ⟨fun _ _ h => abcToR_injective (congrArg Subtype.val h),
      abcToR.toRingHom.rangeRestrict_surjective⟩).trans
    (RingEquiv.subringCongr range_abcToR_eq_wit)).trans
    (quotChartEquiv s1Wit s2Wit).symm

private noncomputable def psi : Spec (CommRingCat.of P3) ⟶ diagMap.image :=
  Spec.map (CommRingCat.ofHom p3EquivWitQuot.symm.toRingHom) ≫
    diagMap.ker.subschemeCover.f (affineU6 s1Wit s2Wit)

private lemma isOpenImmersion_psi : IsOpenImmersion psi := by
  have _ : IsIso (Spec.map (CommRingCat.ofHom p3EquivWitQuot.symm.toRingHom)) :=
    specMap_isIso p3EquivWitQuot.symm
  exact MorphismProperty.comp_mem @IsOpenImmersion
    (Spec.map (CommRingCat.ofHom p3EquivWitQuot.symm.toRingHom))
    (diagMap.ker.subschemeCover.f (affineU6 s1Wit s2Wit))
    inferInstance
    (diagMap.ker.subschemeCover.map_prop (affineU6 s1Wit s2Wit))

private lemma toImage_eq_psi :
    diagMap.toImage = Spec.map (CommRingCat.ofHom abcToR.toRingHom) ≫ psi := by
  have _ : QuasiCompact diagMap := quasiCompact_diagMap
  have _ : IsOpenImmersion psi := isOpenImmersion_psi
  let U := affineU6 s1Wit s2Wit
  let V : diagMap.image.Opens := diagMap.imageι ⁻¹ᵁ U.1
  have hpsi_range : psi.opensRange = V := by
    have hsurj : Function.Surjective
        (Spec.map (CommRingCat.ofHom p3EquivWitQuot.symm.toRingHom)) := fun y =>
      ⟨Spec.map (CommRingCat.ofHom p3EquivWitQuot.toRingHom) y, by
        have hy : (Spec.map (CommRingCat.ofHom p3EquivWitQuot.toRingHom) ≫
            Spec.map (CommRingCat.ofHom p3EquivWitQuot.symm.toRingHom)) y = y := by
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
          have hr : p3EquivWitQuot.toRingHom.comp p3EquivWitQuot.symm.toRingHom = RingHom.id _ :=
            RingHom.ext p3EquivWitQuot.apply_symm_apply
          rw [hr, CommRingCat.ofHom_id, Spec.map_id]; rfl
        exact hy⟩
    have _ : IsOpenImmersion (diagMap.ker.subschemeCover.f U) :=
      diagMap.ker.subschemeCover.map_prop U
    have hcomp : psi.opensRange = (diagMap.ker.subschemeCover.f U).opensRange := by
      ext z; constructor
      · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨y, rfl⟩; rcases hsurj y with ⟨x, rfl⟩; exact ⟨x, rfl⟩
    exact hcomp.trans (Scheme.IdealSheafData.opensRange_subschemeCover_map diagMap.ker U)
  have hrange_sub : Set.range diagMap.toImage ⊆ (psi.opensRange : Set diagMap.image) := by
    rw [hpsi_range]
    rintro _ ⟨x, rfl⟩
    change (diagMap.toImage ≫ diagMap.imageι) x ∈ Set.range (c6 s1Wit s2Wit)
    rw [Scheme.Hom.toImage_imageι, diagMap_eq_c6 s1Wit s2Wit]
    exact ⟨_, rfl⟩
  let g : XTorus ⟶ Spec (CommRingCat.of P3) :=
    IsOpenImmersion.lift psi diagMap.toImage hrange_sub
  have hg_fac : g ≫ psi = diagMap.toImage :=
    IsOpenImmersion.lift_fac psi diagMap.toImage hrange_sub
  suffices hg : g = Spec.map (CommRingCat.ofHom abcToR.toRingHom) by rw [← hg, hg_fac]
  have hspec_eq : ∀ (h₁ h₂ : XTorus ⟶ Spec (CommRingCat.of P3)),
      ((Scheme.ΓSpecIso (CommRingCat.of P3)).inv ≫ h₁.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of R3)).hom) =
      ((Scheme.ΓSpecIso (CommRingCat.of P3)).inv ≫ h₂.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of R3)).hom) →
      h₁ = h₂ := by
    intro h₁ h₂ heq
    have happ : h₁.appTop = h₂.appTop := by
      simpa using (Iso.cancel_iso_inv_left (Scheme.ΓSpecIso (CommRingCat.of P3)) _ _).mp
        ((Iso.cancel_iso_hom_right _ _ (Scheme.ΓSpecIso (CommRingCat.of R3))).mp heq)
    obtain ⟨φ₁, rfl⟩ := Spec.map_surjective h₁
    obtain ⟨φ₂, rfl⟩ := Spec.map_surjective h₂
    congr 1
    have hn1 := Scheme.ΓSpecIso_inv_naturality φ₁
    have hn2 := Scheme.ΓSpecIso_inv_naturality φ₂
    have : φ₁ ≫ (Scheme.ΓSpecIso (CommRingCat.of R3)).inv =
        φ₂ ≫ (Scheme.ΓSpecIso (CommRingCat.of R3)).inv := by
      rw [hn1, hn2, happ]
    exact (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of R3)).inv).mp this
  refine hspec_eq g _ ?_
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro q
  change (Scheme.ΓSpecIso (CommRingCat.of R3)).hom
    (g.appTop ((Scheme.ΓSpecIso (CommRingCat.of P3)).inv q)) =
    (Scheme.ΓSpecIso (CommRingCat.of R3)).hom
      ((Spec.map (CommRingCat.ofHom abcToR.toRingHom)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of P3)).inv q))
  have hrhs : (Scheme.ΓSpecIso (CommRingCat.of R3)).hom
      ((Spec.map (CommRingCat.ofHom abcToR.toRingHom)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of P3)).inv q)) = abcToR q := by
    have hn := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom abcToR.toRingHom)).symm) q
    change (Scheme.ΓSpecIso (CommRingCat.of R3)).hom _ = _
    exact (congrArg (Scheme.ΓSpecIso (CommRingCat.of R3)).hom.hom hn).trans
      ((Scheme.ΓSpecIso (CommRingCat.of R3)).inv_hom_id_apply _)
  rw [hrhs]
  let Q : Type := Γ(WScheme, U.1) ⧸ diagMap.ker.ideal U
  let qQ : Q := p3EquivWitQuot q
  let v : Γ(diagMap.image, V) := (diagMap.ker.subschemeObjIso U).inv qQ
  have htopV : (⊤ : (Spec (CommRingCat.of P3)).Opens) = psi ⁻¹ᵁ V := by
    ext x
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    change psi x ∈ (V : Set _)
    rw [← hpsi_range]
    exact ⟨x, rfl⟩
  have hpsi_v : (Scheme.ΓSpecIso (CommRingCat.of P3)).hom
      ((Spec (CommRingCat.of P3)).presheaf.map (eqToHom htopV).op (psi.app V v)) = q := by
    let fU : Spec (CommRingCat.of Q) ⟶ diagMap.image := diagMap.ker.subschemeCover.f U
    let eIso : Spec (CommRingCat.of P3) ⟶ Spec (CommRingCat.of Q) :=
      Spec.map (CommRingCat.ofHom p3EquivWitQuot.symm.toRingHom)
    have _ : IsOpenImmersion fU := diagMap.ker.subschemeCover.map_prop U
    have hrange_fU : fU ''ᵁ ⊤ = V := by
      have h1 : fU.opensRange = V :=
        Scheme.IdealSheafData.opensRange_subschemeCover_map diagMap.ker U
      ext z; constructor
      · rintro ⟨x, -, rfl⟩; change fU x ∈ (V : Set _); rw [← h1]; exact ⟨x, rfl⟩
      · intro hz; rw [← h1] at hz; rcases hz with ⟨x, rfl⟩; exact ⟨x, trivial, rfl⟩
    have htopF : (⊤ : (Spec (CommRingCat.of Q)).Opens) = fU ⁻¹ᵁ V := by
      rw [← hrange_fU, fU.preimage_image_eq ⊤]
    let s0 : Γ(Spec (CommRingCat.of Q), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of Q)).inv qQ
    let w0 : Γ(diagMap.image, fU ''ᵁ ⊤) := (fU.appIso ⊤).inv s0
    have hv_eq : v = diagMap.image.presheaf.map (eqToHom hrange_fU.symm).op w0 := rfl
    have hfU : (Spec (CommRingCat.of Q)).presheaf.map (eqToHom htopF).op (fU.app V v) = s0 := by
      rw [hv_eq]
      have hn1 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (fU.naturality (eqToHom hrange_fU.symm).op)) w0
      have hn1' : fU.app V (diagMap.image.presheaf.map (eqToHom hrange_fU.symm).op w0) =
          (Spec (CommRingCat.of Q)).presheaf.map
            (eqToHom (congrArg (fU ⁻¹ᵁ ·) hrange_fU.symm)).op (fU.app (fU ''ᵁ ⊤) w0) := hn1
      rw [hn1']
      have hmc := (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        ((Spec (CommRingCat.of Q)).presheaf.map_comp
          (eqToHom (congrArg (fU ⁻¹ᵁ ·) hrange_fU.symm)).op
          (eqToHom htopF).op)) (fU.app (fU ''ᵁ ⊤) w0)).symm
      refine hmc.trans ?_
      have happ_iso := RingHom.congr_fun (congrArg CommRingCat.Hom.hom (fU.appIso_hom ⊤)) w0
      exact happ_iso.symm.trans ((fU.appIso ⊤).inv_hom_id_apply s0)
    have hfU_res : fU.app V v =
        (Spec (CommRingCat.of Q)).presheaf.map (eqToHom htopF.symm).op s0 := by
      rw [← hfU]
      have hmc0 := (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        ((Spec (CommRingCat.of Q)).presheaf.map_comp
          (eqToHom htopF).op (eqToHom htopF.symm).op)) (fU.app V v)).symm
      have hid0 : (eqToHom htopF).op ≫ (eqToHom htopF.symm).op = 𝟙 _ := by
        rw [← op_comp, eqToHom_trans, eqToHom_refl, op_id]
      rw [hid0, CategoryTheory.Functor.map_id] at hmc0
      exact hmc0
    have hpsi_app : psi.app V v = eIso.app (fU ⁻¹ᵁ V) (fU.app V v) := rfl
    rw [hpsi_app, hfU_res]
    have hnat := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (eIso.naturality (eqToHom htopF.symm).op)) s0
    have hnat' : eIso.app (fU ⁻¹ᵁ V)
        ((Spec (CommRingCat.of Q)).presheaf.map (eqToHom htopF.symm).op s0) =
        (Spec (CommRingCat.of P3)).presheaf.map
          (eqToHom (congrArg (eIso ⁻¹ᵁ ·) htopF.symm)).op (eIso.appTop s0) := hnat.symm
    rw [hnat']
    have hmc2 : (Spec (CommRingCat.of P3)).presheaf.map (eqToHom htopV).op
        ((Spec (CommRingCat.of P3)).presheaf.map
          (eqToHom (congrArg (eIso ⁻¹ᵁ ·) htopF.symm)).op (eIso.appTop s0)) =
        eIso.appTop s0 := by
      have htopV' : (⊤ : (Spec (CommRingCat.of P3)).Opens) = eIso ⁻¹ᵁ (fU ⁻¹ᵁ V) := htopV
      have hsub_eq : eIso ⁻¹ᵁ (fU ⁻¹ᵁ V) = ⊤ := congrArg (eIso ⁻¹ᵁ ·) htopF.symm
      have hmc0 := (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        ((Spec (CommRingCat.of P3)).presheaf.map_comp
          (eqToHom hsub_eq).op (eqToHom htopV').op))
        (eIso.appTop s0)).symm
      have hid0 : (eqToHom hsub_eq).op ≫ (eqToHom htopV').op = 𝟙 _ := by
        rw [← op_comp, eqToHom_trans, eqToHom_refl, op_id]
      rw [hid0, CategoryTheory.Functor.map_id] at hmc0
      exact hmc0
    rw [hmc2]
    have hnat2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom p3EquivWitQuot.symm.toRingHom)).symm) qQ
    exact (congrArg (Scheme.ΓSpecIso (CommRingCat.of P3)).hom.hom hnat2).trans
      (((Scheme.ΓSpecIso (CommRingCat.of P3)).inv_hom_id_apply _).trans
        (p3EquivWitQuot.symm_apply_apply q))
  have hq_inv : (Scheme.ΓSpecIso (CommRingCat.of P3)).inv q =
      (Spec (CommRingCat.of P3)).presheaf.map (eqToHom htopV).op (psi.app V v) :=
    (congrArg (Scheme.ΓSpecIso (CommRingCat.of P3)).inv.hom hpsi_v.symm).trans
      ((Scheme.ΓSpecIso (CommRingCat.of P3)).hom_inv_id_apply _)
  rw [hq_inv]
  have hgnat := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (g.naturality (eqToHom htopV).op)) (psi.app V v)
  have hgnat' : g.appTop
      ((Spec (CommRingCat.of P3)).presheaf.map (eqToHom htopV).op (psi.app V v)) =
      XTorus.presheaf.map (eqToHom (congrArg (g ⁻¹ᵁ ·) htopV)).op
        (g.app (psi ⁻¹ᵁ V) (psi.app V v)) := hgnat
  rw [hgnat']
  have hgcomp := RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.Hom.congr_app hg_fac V)) v
  have hopen_gp : g ⁻¹ᵁ (psi ⁻¹ᵁ V) = diagMap.toImage ⁻¹ᵁ V := congrArg (· ⁻¹ᵁ V) hg_fac
  have hgv : g.app (psi ⁻¹ᵁ V) (psi.app V v) =
      XTorus.presheaf.map (eqToHom hopen_gp).op (diagMap.toImage.app V v) := hgcomp
  rw [hgv, ← Functor.map_comp_apply]
  rcases Ideal.Quotient.mk_surjective qQ with ⟨u, hu⟩
  have htoImg : diagMap.toImage.app V v = diagMap.app U.1 u := by
    have h1 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom (diagMap.toImage_app U)) v
    refine h1.trans ?_
    change (Ideal.Quotient.lift (diagMap.ker.ideal U) (diagMap.app U.1).hom
      (fun a ha => by rwa [Scheme.Hom.ker_apply, RingHom.mem_ker] at ha))
      ((diagMap.ker.subschemeObjIso U).hom ((diagMap.ker.subschemeObjIso U).inv qQ)) = _
    rw [(diagMap.ker.subschemeObjIso U).inv_hom_id_apply, ← hu, Ideal.Quotient.lift_mk]
  rw [htoImg]
  have hres_diag : XTorus.presheaf.map
      ((eqToHom hopen_gp).op ≫ (eqToHom (congrArg (g ⁻¹ᵁ ·) htopV)).op) (diagMap.app U.1 u) =
      (Scheme.ΓSpecIso (CommRingCat.of R3)).inv
        (phi6 s1Wit s2Wit (sectionEquivP6 s1Wit s2Wit u)) := by
    have hdu : diagMap.app U.1 u =
        XTorus.presheaf.map (homOfLE (le_top : diagMap.toImage ⁻¹ᵁ V ≤ ⊤)).op
          ((Scheme.ΓSpecIso (CommRingCat.of R3)).inv
            (phi6 s1Wit s2Wit (sectionEquivP6 s1Wit s2Wit u))) :=
      diagMap_app_eq_phi6 s1Wit s2Wit u
    rw [hdu, ← Functor.map_comp_apply]
    have hid_top : (homOfLE (le_top : diagMap.toImage ⁻¹ᵁ V ≤ ⊤)).op ≫
        ((eqToHom hopen_gp).op ≫ (eqToHom (congrArg (g ⁻¹ᵁ ·) htopV)).op) =
        (eqToHom (rfl : (⊤ : XTorus.Opens) = g ⁻¹ᵁ ⊤)).op :=
      Subsingleton.elim _ _
    rw [hid_top]; rfl
  rw [hres_diag, (Scheme.ΓSpecIso (CommRingCat.of R3)).inv_hom_id_apply]
  have hquot : (quotChartEquiv s1Wit s2Wit qQ : R3) = abcToR q := by
    have h1 : quotChartEquiv s1Wit s2Wit qQ =
        (RingEquiv.subringCongr range_abcToR_eq_wit)
          ((RingEquiv.ofBijective abcToR.rangeRestrict
            ⟨fun x y hxy => abcToR_injective (congrArg Subtype.val hxy),
             fun y => by rcases y.2 with ⟨x, hx⟩; exact ⟨x, Subtype.ext hx⟩⟩) q) :=
      (quotChartEquiv s1Wit s2Wit).apply_symm_apply _
    rw [h1]; rfl
  rw [← hquot, ← hu]
  rfl

private lemma psi_preimage_toImage :
    psi ⁻¹' (Set.range ⇑diagMap.toImage) =
      {p : Spec (CommRingCat.of P3) | prodX3 ∉ p.asIdeal} := by
  have _ := isOpenImmersion_psi
  exact preimage_range_chart psi abcToR.toRingHom prodX3 abcToR_isLoc
    diagMap.toImage toImage_eq_psi

private noncomputable def etaWit : diagMap.image := psi (primeX 0)

private noncomputable def DWit : Set diagMap.image := closure {etaWit}

private noncomputable def DWitSub :
    Set ↥((Set.range diagMap.toImage : Set diagMap.image)ᶜ) :=
  (Subtype.val : ↥((Set.range diagMap.toImage : Set diagMap.image)ᶜ) → diagMap.image) ⁻¹' DWit

private lemma DWit_subset_compl :
    DWit ⊆ (Set.range diagMap.toImage : Set diagMap.image)ᶜ := by
  have _ : IsOpenImmersion psi := isOpenImmersion_psi
  have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom abcToR.toRingHom)) :=
    isOpenImmersion_of_away abcToR.toRingHom prodX3 abcToR_isLoc
  have _ : IsOpenImmersion diagMap.toImage := by rw [toImage_eq_psi]; infer_instance
  refine closure_minimal (Set.singleton_subset_iff.mpr ?_)
    diagMap.toImage.isOpenEmbedding.isOpen_range.isClosed_compl
  intro hmem
  have hB : primeX 0 ∈ {p : Spec (CommRingCat.of P3) | prodX3 ∉ p.asIdeal} := by
    rw [← psi_preimage_toImage]; exact hmem
  exact hB (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))

private lemma image_DWitSub : Subtype.val '' DWitSub = DWit := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hy; exact ⟨⟨y, DWit_subset_compl hy⟩, hy, rfl⟩

private lemma DWitSub_mem_irreducibleComponents :
    DWitSub ∈ irreducibleComponents ↥((Set.range diagMap.toImage : Set diagMap.image)ᶜ) := by
  have _ : IsOpenImmersion psi := isOpenImmersion_psi
  have hsub := DWit_subset_compl
  have hetaS : etaWit ∈ (Set.range diagMap.toImage : Set diagMap.image)ᶜ :=
    hsub (subset_closure rfl)
  have hDirr : IsIrreducible DWitSub := by
    have hcl : DWitSub = closure ({⟨etaWit, hetaS⟩} :
        Set ↥((Set.range diagMap.toImage : Set diagMap.image)ᶜ)) := by
      rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.image_singleton]
      rfl
    rw [hcl]
    exact isIrreducible_singleton.closure
  refine ⟨hDirr, ?_⟩
  intro E₀ hE₀irr hDE₀
  let E : Set diagMap.image := Subtype.val '' E₀
  have hEsub : E ⊆ (Set.range diagMap.toImage : Set diagMap.image)ᶜ := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  have hEirr : IsIrreducible E := hE₀irr.image Subtype.val continuous_subtype_val.continuousOn
  have hDE : DWit ⊆ E := by
    rw [← image_DWitSub]; exact Set.image_mono hDE₀
  suffices hED : E ⊆ DWit from fun x hx => hED ⟨x, hx, rfl⟩
  have hEsub_union : E ⊆ DWit ∪ (closure {psi (primeX 1)} ∪
      (closure {psi (primeX 2)} ∪ (Set.range ⇑psi)ᶜ)) := by
    intro y hyE
    by_cases hyP : y ∈ Set.range ⇑psi
    · rcases hyP with ⟨q, rfl⟩
      have hnotB : q ∉ {p : Spec (CommRingCat.of P3) | prodX3 ∉ p.asIdeal} := by
        rw [← psi_preimage_toImage]; exact hEsub hyE
      have hmem : prodX3 ∈ q.asIdeal := Classical.not_not.mp hnotB
      have hsp : ∀ r : Fin 3, MvPolynomial.X r ∈ q.asIdeal →
          psi q ∈ closure {psi (primeX r)} := fun r hxr =>
        (((PrimeSpectrum.le_iff_specializes _ _).mp
          ((Ideal.span_singleton_le_iff_mem q.asIdeal).mpr hxr)).map
          psi.base.hom.continuous).mem_closure
      dsimp [prodX3] at hmem
      rcases q.isPrime.mul_mem_iff_mem_or_mem.mp hmem with h01 | h2
      · rcases q.isPrime.mul_mem_iff_mem_or_mem.mp h01 with h0 | h1
        · exact Or.inl (hsp 0 h0)
        · exact Or.inr (Or.inl (hsp 1 h1))
      · exact Or.inr (Or.inr (Or.inl (hsp 2 h2)))
    · exact Or.inr (Or.inr (Or.inr hyP))
  let Frest : Set diagMap.image :=
    closure {psi (primeX 1)} ∪ (closure {psi (primeX 2)} ∪ (Set.range ⇑psi)ᶜ)
  have hFcl : IsClosed Frest :=
    isClosed_closure.union (isClosed_closure.union psi.isOpenEmbedding.isOpen_range.isClosed_compl)
  by_contra hnotSub
  rcases Set.not_subset.mp hnotSub with ⟨z, hzE, hznD⟩
  have heta : etaWit ∈ E := hDE (subset_closure rfl)
  have heta_notF : etaWit ∈ Frestᶜ := by
    have hnotP : ∀ r : Fin 3, r ≠ 0 → etaWit ∉ closure {psi (primeX r)} := by
      intro r hr hmem
      have hsp : Specializes (psi (primeX r)) (psi (primeX 0)) :=
        specializes_iff_mem_closure.mpr hmem
      have hspP : Specializes (primeX r) (primeX 0) :=
        psi.isOpenEmbedding.isInducing.specializes_iff.mp hsp
      have hle : (primeX r).asIdeal ≤ (primeX 0).asIdeal :=
        (PrimeSpectrum.le_iff_specializes _ _).mpr hspP
      have hxr : MvPolynomial.X r ∈ (primeX 0).asIdeal := hle (Ideal.subset_span rfl)
      let ev : P3 →+* ℂ :=
        (MvPolynomial.aeval fun j : Fin 3 => if j = 0 then (0 : ℂ) else 1).toRingHom
      have hle0 : (primeX 0).asIdeal ≤ RingHom.ker ev :=
        (Ideal.span_singleton_le_iff_mem (RingHom.ker ev)).mpr (by simp [ev])
      have h0 : ev (MvPolynomial.X r) = 0 := hle0 hxr
      simp [ev, hr] at h0
    rintro (h1 | h2 | h3)
    · exact hnotP 1 (by simp) h1
    · exact hnotP 2 (by simp) h2
    · exact h3 ⟨primeX 0, rfl⟩
  rcases hEirr.isPreirreducible DWitᶜ Frestᶜ isClosed_closure.isOpen_compl hFcl.isOpen_compl
    ⟨z, hzE, hznD⟩ ⟨etaWit, heta, heta_notF⟩ with ⟨w, hwE, hwnD, hwnF⟩
  exact (hEsub_union hwE).elim hwnD hwnF

private lemma extendsRegularlyAt_etaWit :
    OMA.S_mo_14751.ExtendsRegularlyAt diagMap.toImage fGlob etaWit := by
  have _ : IsOpenImmersion psi := isOpenImmersion_psi
  let bc : P3 := MvPolynomial.X 1 * MvPolynomial.X 2
  let num : P3 := MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2
  let Bbc0 : TopologicalSpace.Opens (PrimeSpectrum P3) := PrimeSpectrum.basicOpen bc
  let Bbc : (Spec (CommRingCat.of P3)).Opens := Bbc0
  have hpB : primeX 0 ∈ Bbc := by
    change bc ∉ (primeX 0).asIdeal
    intro hmem
    let ev : P3 →+* ℂ :=
      (MvPolynomial.aeval fun j : Fin 3 => if j = 0 then (0 : ℂ) else 1).toRingHom
    have hle : (primeX 0).asIdeal ≤ RingHom.ker ev :=
      (Ideal.span_singleton_le_iff_mem (RingHom.ker ev)).mpr (by simp [ev])
    have h0 : ev bc = 0 := hle hmem
    simp [ev, bc] at h0
  let U : diagMap.image.Opens := psi ''ᵁ Bbc
  refine ⟨U, ⟨primeX 0, hpB, rfl⟩, ?_⟩
  let _ : Algebra P3 ((Spec.structureSheaf P3).1.obj (op Bbc0)) :=
    StructureSheaf.openAlgebra P3 (op Bbc0)
  have _ : IsLocalization.Away bc ((Spec.structureSheaf P3).1.obj (op Bbc0)) :=
    StructureSheaf.IsLocalization.to_basicOpen P3 bc
  let bcPow : Submonoid.powers bc := ⟨bc, 1, pow_one bc⟩
  let gBbc0 : (Spec.structureSheaf P3).1.obj (op Bbc0) :=
    IsLocalization.mk' ((Spec.structureSheaf P3).1.obj (op Bbc0)) num bcPow
  let gBbc : Γ(Spec (CommRingCat.of P3), Bbc) := gBbc0
  let gU : Γ(diagMap.image, U) := (psi.appIso Bbc).inv gBbc
  refine ⟨gU, ?_⟩
  have hpre : psi ⁻¹ᵁ U = Bbc := by
    ext q
    constructor
    · rintro ⟨q', hq', heq⟩; exact psi.isOpenEmbedding.injective heq ▸ hq'
    · intro hq; exact ⟨q, hq, rfl⟩
  have hpsi_gU : psi.app U gU =
      (Spec (CommRingCat.of P3)).presheaf.map (eqToHom hpre).op gBbc := by
    have hhom := RingHom.congr_fun (congrArg CommRingCat.Hom.hom (psi.appIso_hom Bbc)) gU
    have hlhs : (psi.appIso Bbc).hom gU = gBbc := (psi.appIso Bbc).inv_hom_id_apply gBbc
    rw [hlhs] at hhom
    have happ2 := congrArg ((Spec (CommRingCat.of P3)).presheaf.map (eqToHom hpre).op) hhom
    have hrhs2 : (Spec (CommRingCat.of P3)).presheaf.map (eqToHom hpre).op
        ((psi.app U ≫ (Spec (CommRingCat.of P3)).presheaf.map (eqToHom hpre.symm).op) gU) =
        psi.app U gU := by
      change (Spec (CommRingCat.of P3)).presheaf.map (eqToHom hpre).op
        ((Spec (CommRingCat.of P3)).presheaf.map (eqToHom hpre.symm).op (psi.app U gU)) = _
      rw [← Functor.map_comp_apply]; simp
    exact (happ2.trans hrhs2).symm
  let fSpec : XTorus ⟶ Spec (CommRingCat.of P3) := Spec.map (CommRingCat.ofHom abcToR.toRingHom)
  have happ := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.Hom.congr_app toImage_eq_psi U)) gU
  have hstep1 : (fSpec ≫ psi).app U gU = fSpec.app (psi ⁻¹ᵁ U) (psi.app U gU) := rfl
  have hnat := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (fSpec.naturality (eqToHom hpre).op)) gBbc
  have hstep2 : fSpec.app (psi ⁻¹ᵁ U) (psi.app U gU) =
      XTorus.presheaf.map (eqToHom (by rw [hpre])).op (fSpec.app Bbc gBbc) := by
    rw [hpsi_gU]; exact hnat
  suffices hB : fSpec.app Bbc gBbc =
      XTorus.presheaf.map (homOfLE (le_top : fSpec ⁻¹ᵁ Bbc ≤ ⊤)).op fGlob by
    have hcomb : (fSpec ≫ psi).app U gU =
        XTorus.presheaf.map
          (eqToHom (show (fSpec ≫ psi) ⁻¹ᵁ U = fSpec ⁻¹ᵁ Bbc from congrArg (fSpec ⁻¹ᵁ ·) hpre)).op
          (XTorus.presheaf.map (homOfLE (le_top : fSpec ⁻¹ᵁ Bbc ≤ ⊤)).op fGlob) :=
      hstep1.trans (hstep2.trans (congrArg _ hB))
    refine happ.trans ?_
    change XTorus.presheaf.map _ ((fSpec ≫ psi).app U gU) = _
    rw [hcomb, ← Functor.map_comp_apply, ← Functor.map_comp_apply]; rfl
  have halg : ∀ q : P3,
      fSpec.app Bbc (algebraMap P3 ((Spec.structureSheaf P3).1.obj (op Bbc0)) q) =
        XTorus.presheaf.map (homOfLE le_top).op
          ((Scheme.ΓSpecIso (CommRingCat.of R3)).inv (abcToR q)) := by
    intro q
    have hq_res : (algebraMap P3 ((Spec.structureSheaf P3).1.obj (op Bbc0)) q :
        Γ(Spec (CommRingCat.of P3), Bbc)) =
        (Spec (CommRingCat.of P3)).presheaf.map (homOfLE (le_top : Bbc ≤ ⊤)).op
          ((Scheme.ΓSpecIso (CommRingCat.of P3)).inv q) := rfl
    rw [hq_res]
    have hn := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (fSpec.naturality (homOfLE (le_top : Bbc ≤ ⊤)).op))
      ((Scheme.ΓSpecIso (CommRingCat.of P3)).inv q)
    refine hn.trans (congrArg (XTorus.presheaf.map (homOfLE le_top).op) ?_)
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom abcToR.toRingHom)).symm) q
  have hbc_unit : IsUnit (abcToR bc) := by
    have hbc : abcToR bc = AddMonoidAlgebra.single ![1, 1, -1] 1 := by
      simp only [bc, map_mul, abcToR, basisToR3, MvPolynomial.aeval_X,
        AddMonoidAlgebra.single_mul_single, mul_one]
      refine congrArg (fun v : Lat3 => AddMonoidAlgebra.single v (1 : ℂ)) ?_
      ext r; fin_cases r <;> simp [witBasis]
    rw [hbc]
    exact (eUnit3 ![1, 1, -1]).isUnit
  have hunit_sec : IsUnit (fSpec.app Bbc
      (algebraMap P3 ((Spec.structureSheaf P3).1.obj (op Bbc0)) bc)) := by
    rw [halg bc]
    exact (hbc_unit.map (Scheme.ΓSpecIso (CommRingCat.of R3)).inv.hom).map
      (XTorus.presheaf.map (homOfLE le_top).op).hom
  apply hunit_sec.mul_right_cancel
  have hmul_mk : gBbc0 * algebraMap P3 ((Spec.structureSheaf P3).1.obj (op Bbc0)) bc =
      algebraMap P3 ((Spec.structureSheaf P3).1.obj (op Bbc0)) num :=
    (mul_comm _ _).trans
      (IsLocalization.mk'_spec' ((Spec.structureSheaf P3).1.obj (op Bbc0)) num bcPow)
  have hmap_m : fSpec.app Bbc gBbc *
      fSpec.app Bbc (algebraMap P3 ((Spec.structureSheaf P3).1.obj (op Bbc0)) bc) =
      fSpec.app Bbc (algebraMap P3 ((Spec.structureSheaf P3).1.obj (op Bbc0)) num) := by
    rw [← hmul_mk]
    exact (map_mul (fSpec.app Bbc).hom gBbc0 _).symm
  rw [hmap_m, halg num, halg bc, fGlob, ← map_mul, ← map_mul]
  congr 2
  have hident : abcToR bc * fElem = abcToR num := by
    simp only [bc, num, fElem, sq, map_add, map_mul, abcToR, basisToR3, MvPolynomial.aeval_X,
      mul_add, AddMonoidAlgebra.single_mul_single, mul_one]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine congrArg (fun v : Lat3 => AddMonoidAlgebra.single v (1 : ℂ)) ?_
      ext r; fin_cases r <;> simp [witBasis]
    · refine congrArg (fun v : Lat3 => AddMonoidAlgebra.single v (1 : ℂ)) ?_
      ext r; fin_cases r <;> simp [witBasis]
  rw [mul_comm]
  exact hident.symm

private lemma not_hasPoleAlong_DWit :
    ¬ OMA.S_mo_14751.HasPoleAlong diagMap.toImage fGlob DWit := by
  rintro ⟨y, hygen, hnot⟩
  have hyeq : y = etaWit :=
    hygen.eq (isGenericPoint_closure (x := etaWit))
  subst hyeq
  exact hnot extendsRegularlyAt_etaWit

end WitnessBoundaryNoPole

end MO14751Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_14751.main) := by
  intro hmain
  have hpole : OMA.S_mo_14751.HasPoleAlong MO14751Proof.diagMap.toImage MO14751Proof.fGlob
      (Subtype.val '' MO14751Proof.DWitSub) :=
    hmain ℂ 3
      MO14751Proof.XTorus MO14751Proof.P13 MO14751Proof.P13
      MO14751Proof.pXTorus MO14751Proof.pP13 MO14751Proof.pP13
      MO14751Proof.emb1 MO14751Proof.emb2 MO14751Proof.fGlob
      MO14751Proof.isNormalVarietyOver_XTorus
      inferInstance
      MO14751Proof.krullDim_XTorus
      MO14751Proof.isCompleteNormal_P13
      MO14751Proof.isCompleteNormal_P13
      MO14751Proof.emb1_comp_pP13
      MO14751Proof.emb2_comp_pP13
      MO14751Proof.isOpenImmersion_emb1
      MO14751Proof.denseRange_emb1
      MO14751Proof.isOpenImmersion_emb2
      MO14751Proof.denseRange_emb2
      MO14751Proof.poles_emb1
      MO14751Proof.poles_emb2
      MO14751Proof.isNormalScheme_Xbar
      MO14751Proof.DWitSub
      MO14751Proof.DWitSub_mem_irreducibleComponents
  rw [MO14751Proof.image_DWitSub] at hpole
  exact MO14751Proof.not_hasPoleAlong_DWit hpole
