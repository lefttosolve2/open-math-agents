import OMAStatements.S_mo_379036
import Mathlib

/-!
# Counterexample to lifting sections of smooth morphisms over Henselian local rings (MO 379036)

Following Piotr Achinger's counterexample on MathOverflow 379036: for any Henselian local domain
`(A, 𝔪_A)` with a nonzero non-unit `t ∈ 𝔪_A` (instantiated with `A = ℤ_[2]` and `t = 2`), take
`R = A[X]` and `S = Localization.Away (t * X - 1)`. Because `t ∈ 𝔪_A`, `t * X - 1` reduces to `-1`
modulo `𝔪_A R`, so the quotient map `R → R / 𝔪_A R` lifts to a section `S → R / 𝔪_A R`. However,
`S → R` has no section over `R`, because `t * X - 1` is not a unit in `A[X]`.
-/

noncomputable section

private def linPoly {A : Type*} [CommRing A] (t : A) : Polynomial A :=
  Polynomial.C t * Polynomial.X - 1

private lemma pow_ne_zero_of_ne_zero {A : Type*} [CommRing A] [IsDomain A]
    {t : A} (ht0 : t ≠ 0) (m : ℕ) : t ^ m ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    exact mul_ne_zero ih ht0

private lemma not_isUnit_linPoly {A : Type*} [CommRing A] [IsDomain A]
    {t : A} (ht0 : t ≠ 0) : ¬ IsUnit (linPoly t) := by
  intro hu
  obtain ⟨Q, hQ⟩ := isUnit_iff_exists_inv.mp hu
  have hQ' : Polynomial.C t * (Polynomial.X * Q) - Q = 1 := by
    dsimp [linPoly] at hQ
    rw [← hQ, sub_mul, one_mul, mul_assoc]
  have hcoeff : ∀ n : ℕ, Q.coeff n = -(t ^ n) := by
    intro n
    induction n with
    | zero =>
      have h0 := congrArg (fun p : Polynomial A => p.coeff 0) hQ'
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
        mul_zero, zero_sub, Polynomial.coeff_one_zero] at h0
      rw [pow_zero, ← h0, neg_neg]
    | succ n ih =>
      have hn := congrArg (fun p : Polynomial A => p.coeff (n + 1)) hQ'
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
        Polynomial.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hn
      have hstep : Q.coeff (n + 1) = t * Q.coeff n := (sub_eq_zero.mp hn).symm
      rw [hstep, ih, mul_neg, ← pow_succ']
  have hzero : Q.coeff (Q.natDegree + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
  have heq : -(t ^ (Q.natDegree + 1)) = 0 :=
    (hcoeff (Q.natDegree + 1)).symm.trans hzero
  exact pow_ne_zero_of_ne_zero ht0 (Q.natDegree + 1) (neg_eq_zero.mp heq)

private lemma ringHom_lift_neg_one {R S P : Type} [CommRing R] [CommRing S] [CommRing P]
    [Algebra R S] (f : R) [IsLocalization.Away f S] (q : R →+* P) (hq : q f = -1) :
    ∃ s : S →+* P, s.comp (algebraMap R S) = q := by
  have hu : IsUnit (q f) := by
    rw [hq]
    exact (isUnit_one (M := P)).neg
  refine ⟨IsLocalization.Away.lift f hu, ?_⟩
  ext r
  rw [RingHom.comp_apply]
  exact IsLocalization.Away.lift_eq f hu r

private lemma exists_special_section_of_mem (A : Type) [CommRing A]
    (t : A) (I : Ideal (Polynomial A)) (hCt : Polynomial.C t ∈ I) :
    ∃ s : Localization.Away (linPoly t) →+* Polynomial A ⧸ I,
      s.comp (algebraMap (Polynomial A) (Localization.Away (linPoly t))) = Ideal.Quotient.mk I := by
  have hqt : Ideal.Quotient.mk I (Polynomial.C t) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hCt
  have hqf : Ideal.Quotient.mk I (linPoly t) = -1 := by
    dsimp only [linPoly]
    rw [map_sub, map_mul, map_one, hqt, zero_mul, zero_sub]
  exact ringHom_lift_neg_one (linPoly t) (Ideal.Quotient.mk I) hqf

private lemma disproof_of_henselian_domain (A : Type) [CommRing A] [IsDomain A]
    (hHensel : HenselianLocalRing A) (t : A) (ht0 : t ≠ 0) (ht_nu : ¬ IsUnit t)
    (hmain : type_of% @OMA.S_mo_379036.main) : False := by
  have hFT : Algebra.FiniteType A (Localization.Away (linPoly t)) :=
    Algebra.FiniteType.trans (R := A) (S := Polynomial A)
      (A := Localization.Away (linPoly t)) inferInstance inferInstance
  have htm : t ∈ IsLocalRing.maximalIdeal A :=
    (IsLocalRing.mem_maximalIdeal t).mpr ht_nu
  have hCt : Polynomial.C t ∈ (IsLocalRing.maximalIdeal A).map (algebraMap A (Polynomial A)) := by
    change algebraMap A (Polynomial A) t ∈ _
    exact Ideal.mem_map_of_mem _ htm
  have hspec := exists_special_section_of_mem A t
    ((IsLocalRing.maximalIdeal A).map (algebraMap A (Polynomial A))) hCt
  obtain ⟨g, hg⟩ := @hmain A (Polynomial A) (Localization.Away (linPoly t))
    _ hHensel _ _ _ _ _ _ inferInstance hFT inferInstance hspec
  have hfunit_S : IsUnit (algebraMap (Polynomial A) (Localization.Away (linPoly t)) (linPoly t)) :=
    IsLocalization.Away.algebraMap_isUnit (linPoly t)
  have hfunit_R : IsUnit (linPoly t) := by
    have hgu := hfunit_S.map g
    rwa [← RingHom.comp_apply, hg, RingHom.id_apply] at hgu
  exact not_isUnit_linPoly ht0 hfunit_R

private lemma padicInt_henselian : HenselianLocalRing ℤ_[2] :=
  ⟨fun p hp a₀ ha₀ hderiv =>
    (IsAdicComplete.henselianRing ℤ_[2] (IsLocalRing.maximalIdeal ℤ_[2])).is_henselian
      p hp a₀ ha₀ (hderiv.map _)⟩

private lemma two_not_unit_padicInt : ¬ IsUnit (2 : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  have hnp : ‖((2 : ℕ) : ℤ_[2])‖ = ((2 : ℕ) : ℝ)⁻¹ := PadicInt.norm_p (p := 2)
  norm_cast at hnp
  rw [hnp]
  norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379036.main) := fun hmain =>
  disproof_of_henselian_domain ℤ_[2] padicInt_henselian 2 two_ne_zero two_not_unit_padicInt hmain

end
