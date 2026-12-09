import OMAStatements.S_mo_251365

namespace OMA.P_mo_251365

open OMA.S_mo_251365 Polynomial MvPolynomial

/-- Counterexample polynomial `F₀ = t³ X₀⁴ + X₁⁴ - (t + 1)³ X₂⁴ ∈ ℤ[t][X₀, X₁, X₂]`. -/
noncomputable def F0 : MvPolynomial (Fin 3) (Polynomial ℤ) :=
  MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 0 ^ 4 +
  MvPolynomial.X 1 ^ 4 -
  MvPolynomial.C ((Polynomial.X + 1) ^ 3) * MvPolynomial.X 2 ^ 4

private lemma isHomogeneous_C_mul_X_pow (c : Polynomial ℤ) (i : Fin 3) :
    (MvPolynomial.C c * MvPolynomial.X i ^ 4 :
      MvPolynomial (Fin 3) (Polynomial ℤ)).IsHomogeneous 4 := by
  have hC : (MvPolynomial.C c : MvPolynomial (Fin 3) (Polynomial ℤ)).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin 3) c
  have hX : (MvPolynomial.X i ^ 4 : MvPolynomial (Fin 3) (Polynomial ℤ)).IsHomogeneous 4 := by
    have h1 := (MvPolynomial.isHomogeneous_X (Polynomial ℤ) i).pow 4
    simpa only [mul_one] using h1
  have hm := hC.mul hX
  simpa only [zero_add] using hm

private lemma F0_isHomogeneous : F0.IsHomogeneous 4 := by
  unfold F0
  have h0 := isHomogeneous_C_mul_X_pow (Polynomial.X ^ 3) 0
  have h1 : (MvPolynomial.X (1 : Fin 3) ^ 4 :
      MvPolynomial (Fin 3) (Polynomial ℤ)).IsHomogeneous 4 := by
    have h := (MvPolynomial.isHomogeneous_X (Polynomial ℤ) (1 : Fin 3)).pow 4
    simpa only [mul_one] using h
  have h2 := isHomogeneous_C_mul_X_pow ((Polynomial.X + 1) ^ 3) 2
  exact (h0.add h1).sub h2

private lemma coeffMap_X (K : Type*) [Field K] :
    coeffMap K Polynomial.X = RatFunc.X := by
  change algebraMap (Polynomial K) (RatFunc K)
    (Polynomial.map (Int.castRingHom K) Polynomial.X) = RatFunc.X
  rw [Polynomial.map_X, RatFunc.algebraMap_X]

private lemma coeffMap_X_add_one (K : Type*) [Field K] :
    coeffMap K (Polynomial.X + 1) = RatFunc.X + 1 := by
  rw [map_add, map_one, coeffMap_X]

private lemma ratFunc_X_ne_zero (K : Type*) [Field K] : (RatFunc.X : RatFunc K) ≠ 0 := by
  have hinj := IsFractionRing.injective (Polynomial K) (RatFunc K)
  intro h
  have h0 : algebraMap (Polynomial K) (RatFunc K) Polynomial.X =
      algebraMap (Polynomial K) (RatFunc K) 0 := by
    rw [RatFunc.algebraMap_X, map_zero]
    exact h
  exact Polynomial.X_ne_zero (hinj h0)

private lemma ratFunc_X_add_one_ne_zero (K : Type*) [Field K] :
    (RatFunc.X + 1 : RatFunc K) ≠ 0 := by
  have hinj := IsFractionRing.injective (Polynomial K) (RatFunc K)
  intro h
  have h0 : algebraMap (Polynomial K) (RatFunc K) (Polynomial.X + 1) =
      algebraMap (Polynomial K) (RatFunc K) 0 := by
    rw [map_add, RatFunc.algebraMap_X, map_one, map_zero]
    exact h
  have hp : (Polynomial.X + 1 : Polynomial K) = 0 := hinj h0
  have hev := congrArg (Polynomial.eval 0) hp
  simp at hev

private lemma polyOverRatFunc_F0 (K : Type*) [Field K] :
    polyOverRatFunc K F0 =
      MvPolynomial.C ((RatFunc.X : RatFunc K) ^ 3) * MvPolynomial.X 0 ^ 4 +
      MvPolynomial.X 1 ^ 4 -
      MvPolynomial.C (((RatFunc.X : RatFunc K) + 1) ^ 3) * MvPolynomial.X 2 ^ 4 := by
  simp [polyOverRatFunc, F0, coeffMap_X]

private noncomputable def tGeom (K : Type*) [Field K] : AlgebraicClosure (RatFunc K) :=
  algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)) RatFunc.X

private lemma tGeom_ne_zero (K : Type*) [Field K] : tGeom K ≠ 0 := by
  unfold tGeom
  rw [ne_eq, map_eq_zero]
  exact ratFunc_X_ne_zero K

private lemma tGeom_add_one_ne_zero (K : Type*) [Field K] : tGeom K + 1 ≠ 0 := by
  unfold tGeom
  rw [← map_one (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K))), ← map_add, ne_eq,
    map_eq_zero]
  exact ratFunc_X_add_one_ne_zero K

private lemma polyOverGeom_F0 (K : Type*) [Field K] :
    polyOverGeom K F0 =
      MvPolynomial.C (tGeom K ^ 3) * MvPolynomial.X 0 ^ 4 +
      MvPolynomial.X 1 ^ 4 -
      MvPolynomial.C ((tGeom K + 1) ^ 3) * MvPolynomial.X 2 ^ 4 := by
  simp [polyOverGeom, polyOverRatFunc_F0, tGeom]

private lemma two_ne_zero_geom (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    (2 : AlgebraicClosure (RatFunc K)) ≠ 0 := by
  intro h
  have h1 : (2 : RatFunc K) = 0 := by
    apply (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K))).injective
    rw [map_ofNat, map_zero]
    exact h
  have h2p : (2 : Polynomial K) = 0 := by
    apply IsFractionRing.injective (Polynomial K) (RatFunc K)
    rw [map_ofNat, map_zero]
    exact h1
  have h3 : (2 : K) = 0 := by
    have := congrArg (Polynomial.eval 0) h2p
    simpa using this
  exact h2 h3

private lemma four_ne_zero_of_two {L : Type*} [Field L] (h2 : (2 : L) ≠ 0) : (4 : L) ≠ 0 := by
  have h4 : (4 : L) = 2 * 2 := by norm_num
  rw [h4]
  exact mul_ne_zero h2 h2

private lemma isSmooth_F0 (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    IsSmoothProjHypersurface K F0 := by
  intro x _ hFx j hxj
  have h4 : (4 : AlgebraicClosure (RatFunc K)) ≠ 0 := four_ne_zero_of_two (two_ne_zero_geom K h2)
  have ht : tGeom K ≠ 0 := tGeom_ne_zero K
  have ht1 : tGeom K + 1 ≠ 0 := tGeom_add_one_ne_zero K
  have hF : tGeom K ^ 3 * x 0 ^ 4 + x 1 ^ 4 - (tGeom K + 1) ^ 3 * x 2 ^ 4 = 0 := by
    simpa [polyOverGeom_F0] using hFx
  have hd0 : MvPolynomial.eval x (MvPolynomial.pderiv 0 (polyOverGeom K F0)) =
      4 * tGeom K ^ 3 * x 0 ^ 3 := by
    rw [polyOverGeom_F0]
    simp [MvPolynomial.pderiv_X]
    ring
  have hd1 : MvPolynomial.eval x (MvPolynomial.pderiv 1 (polyOverGeom K F0)) =
      4 * x 1 ^ 3 := by
    rw [polyOverGeom_F0]
    simp [MvPolynomial.pderiv_X]
  have hd2 : MvPolynomial.eval x (MvPolynomial.pderiv 2 (polyOverGeom K F0)) =
      -(4 * (tGeom K + 1) ^ 3 * x 2 ^ 3) := by
    rw [polyOverGeom_F0]
    simp [MvPolynomial.pderiv_X]
    ring
  fin_cases j
  · by_cases hx1 : x 1 ≠ 0
    · exact ⟨1, by decide, by rw [hd1]; exact mul_ne_zero h4 (pow_ne_zero 3 hx1)⟩
    · push Not at hx1
      have hx2 : x 2 ≠ 0 := by
        intro h0
        rw [hx1, h0] at hF
        simp at hF
        rcases hF with h | h
        · exact ht h
        · exact hxj h
      refine ⟨2, by decide, ?_⟩
      rw [hd2, neg_ne_zero]
      exact mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 3 ht1)) (pow_ne_zero 3 hx2)
  · by_cases hx0 : x 0 ≠ 0
    · refine ⟨0, by decide, ?_⟩
      rw [hd0]
      exact mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 3 ht)) (pow_ne_zero 3 hx0)
    · push Not at hx0
      have hx2 : x 2 ≠ 0 := by
        intro h0
        rw [hx0, h0] at hF
        simp at hF
        exact hxj hF
      refine ⟨2, by decide, ?_⟩
      rw [hd2, neg_ne_zero]
      exact mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 3 ht1)) (pow_ne_zero 3 hx2)
  · by_cases hx0 : x 0 ≠ 0
    · refine ⟨0, by decide, ?_⟩
      rw [hd0]
      exact mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 3 ht)) (pow_ne_zero 3 hx0)
    · push Not at hx0
      have hx1 : x 1 ≠ 0 := by
        intro h0
        rw [hx0, h0] at hF
        simp at hF
        rcases hF with h | h
        · exact ht1 h
        · exact hxj h
      exact ⟨1, by decide, by rw [hd1]; exact mul_ne_zero h4 (pow_ne_zero 3 hx1)⟩

private lemma prime_X_sub_C {S : Type*} [CommRing S] [IsDomain S] (s : S) :
    Prime (Polynomial.X - Polynomial.C s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun p : Polynomial S => p.coeff 1) h
    simp at this
  · intro hu
    have hdeg : (Polynomial.X - Polynomial.C s : Polynomial S).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hu
    simp at hdeg
  · intro a b hab
    rw [Polynomial.dvd_iff_isRoot] at hab
    rw [Polynomial.dvd_iff_isRoot, Polynomial.dvd_iff_isRoot]
    simpa [Polynomial.IsRoot, Polynomial.eval_mul] using hab

private lemma irreducible_of_mulEquiv {R S : Type*} [Monoid R] [Monoid S]
    (e : R ≃* S) {x : R} (h : Irreducible (e x)) : Irreducible x := by
  refine ⟨fun hu => h.not_isUnit (hu.map e), fun a b hab => ?_⟩
  rcases h.isUnit_or_isUnit (by rw [hab, map_mul]) with ha | hb
  · left
    simpa using ha.map e.symm
  · right
    simpa using hb.map e.symm

private lemma irreducible_diag4 {L : Type*} [Field L] [IsAlgClosed L]
    (h2 : (2 : L) ≠ 0) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    Irreducible (MvPolynomial.C a * MvPolynomial.X (0 : Fin 3) ^ 4 +
      MvPolynomial.X 1 ^ 4 - MvPolynomial.C b * MvPolynomial.X 2 ^ 4) := by
  have h4 : (4 : L) ≠ 0 := four_ne_zero_of_two h2
  obtain ⟨α, hα⟩ : ∃ α : L, α ^ 4 = b := by
    have hdeg : (Polynomial.X ^ 4 - Polynomial.C b : Polynomial L).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 4)]
      decide
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
    exact ⟨r, sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hr)⟩
  have hα0 : α ≠ 0 := by
    intro h0; rw [h0] at hα; simp at hα; exact hb hα.symm
  let e2 : MvPolynomial (Fin 3) L ≃+* Polynomial (MvPolynomial (Fin 2) L) :=
    (MvPolynomial.finSuccEquiv L 2).toRingEquiv
  let e1 : MvPolynomial (Fin 2) L ≃+* Polynomial (MvPolynomial (Fin 1) L) :=
    (MvPolynomial.finSuccEquiv L 1).toRingEquiv
  let E : MvPolynomial (Fin 3) L ≃+* Polynomial (Polynomial (MvPolynomial (Fin 1) L)) :=
    e2.trans (Polynomial.mapEquiv e1)
  apply irreducible_of_mulEquiv E.toMulEquiv
  let S := MvPolynomial (Fin 1) L
  let cR : Polynomial S :=
    Polynomial.C (MvPolynomial.C a⁻¹) *
      (Polynomial.X ^ 4 - Polynomial.C (MvPolynomial.C b * MvPolynomial.X 0 ^ 4))
  let g : Polynomial (Polynomial S) := Polynomial.X ^ 4 + Polynomial.C cR
  have hE : E (MvPolynomial.C a * MvPolynomial.X (0 : Fin 3) ^ 4 +
      MvPolynomial.X 1 ^ 4 - MvPolynomial.C b * MvPolynomial.X 2 ^ 4) =
      Polynomial.C (Polynomial.C (MvPolynomial.C a)) * g := by
    have hX0 : E (MvPolynomial.X (0 : Fin 3)) = Polynomial.X := by
      simp [E, e2, e1, MvPolynomial.finSuccEquiv_X_zero]
    have hX1 : E (MvPolynomial.X (1 : Fin 3)) = Polynomial.C Polynomial.X := by
      change Polynomial.map e1.toRingHom
          ((MvPolynomial.finSuccEquiv L 2) (MvPolynomial.X (Fin.succ 0))) =
        Polynomial.C Polynomial.X
      rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
      congr 1
      exact MvPolynomial.finSuccEquiv_X_zero
    have hX2 : E (MvPolynomial.X (2 : Fin 3)) =
        Polynomial.C (Polynomial.C (MvPolynomial.X 0)) := by
      change Polynomial.map e1.toRingHom
          ((MvPolynomial.finSuccEquiv L 2) (MvPolynomial.X (Fin.succ (Fin.succ 0)))) =
        Polynomial.C (Polynomial.C (MvPolynomial.X 0))
      rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
      congr 1
      exact MvPolynomial.finSuccEquiv_X_succ
    have hC : ∀ r : L,
        E (MvPolynomial.C r) = Polynomial.C (Polynomial.C (MvPolynomial.C r)) := by
      intro r
      have hC2 : (MvPolynomial.finSuccEquiv L 2) (MvPolynomial.C r) =
          Polynomial.C (MvPolynomial.C r) := by
        rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
        rfl
      have hC1 : (MvPolynomial.finSuccEquiv L 1) (MvPolynomial.C r) =
          Polynomial.C (MvPolynomial.C r) := by
        rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
        rfl
      change Polynomial.map e1.toRingHom ((MvPolynomial.finSuccEquiv L 2) (MvPolynomial.C r)) = _
      rw [hC2, Polynomial.map_C]
      exact congrArg Polynomial.C hC1
    rw [map_sub, map_add, map_mul, map_mul, map_pow, map_pow, map_pow, hX0, hX1, hX2, hC, hC]
    simp only [g, cR, mul_add, ← mul_assoc, ← Polynomial.C_mul, ← MvPolynomial.C_mul,
      mul_inv_cancel₀ ha, map_one, one_mul, map_sub, map_pow, map_mul]
    ring
  change Irreducible (E _)
  rw [hE]
  have hu : IsUnit (Polynomial.C (Polynomial.C (MvPolynomial.C a)) :
      Polynomial (Polynomial S)) :=
    (IsUnit.mk0 a ha).map (Polynomial.C.comp (Polynomial.C.comp MvPolynomial.C))
  have hg_irr : Irreducible g := by
    let s : S := MvPolynomial.C α * MvPolynomial.X 0
    let π : Polynomial S := Polynomial.X - Polynomial.C s
    let P : Ideal (Polynomial S) := Ideal.span {π}
    have hπ_prime : Prime π := prime_X_sub_C s
    have hP_prime : P.IsPrime := (Ideal.span_singleton_prime hπ_prime.ne_zero).mpr hπ_prime
    have hcR_mem : cR ∈ P := by
      rw [Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
      simp only [cR, s, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, mul_pow, ← map_pow, hα, sub_self, mul_zero]
    have hcR_not_mem_sq : cR ∉ P ^ 2 := by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      rintro ⟨q, hq⟩
      have hd := congrArg Polynomial.derivative hq
      have hroot : Polynomial.eval s (Polynomial.derivative cR) = 0 := by
        rw [hd]
        simp only [π, sq, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, mul_zero,
          add_zero]
      have hderiv : Polynomial.derivative cR =
          Polynomial.C (MvPolynomial.C a⁻¹) * (4 * Polynomial.X ^ 3) := by
        simp only [cR, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          map_sub, Polynomial.derivative_X_pow, Nat.cast_ofNat, sub_zero, map_ofNat]
      rw [hderiv] at hroot
      have hcoeff : MvPolynomial.coeff (Finsupp.single (0 : Fin 1) 3)
          (Polynomial.eval s (Polynomial.C (MvPolynomial.C a⁻¹) * (4 * Polynomial.X ^ 3))) = 0 := by
        rw [hroot, MvPolynomial.coeff_zero]
      have hval : Polynomial.eval s (Polynomial.C (MvPolynomial.C a⁻¹) * (4 * Polynomial.X ^ 3)) =
          MvPolynomial.C (a⁻¹ * (4 * α ^ 3)) * MvPolynomial.X 0 ^ 3 := by
        simp only [s, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat,
          Polynomial.eval_pow, Polynomial.eval_X, mul_pow, map_mul, map_ofNat, map_pow]
        ring
      rw [hval] at hcoeff
      have hX3 : (MvPolynomial.X (0 : Fin 1) ^ 3 : S) =
          MvPolynomial.monomial (Finsupp.single 0 3) 1 :=
        MvPolynomial.X_pow_eq_monomial
      rw [hX3, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hcoeff
      simp only [ite_true] at hcoeff
      exact mul_ne_zero (inv_ne_zero ha) (mul_ne_zero h4 (pow_ne_zero 3 hα0)) hcoeff
    have hg_monic : g.Monic := by
      unfold g
      exact (Polynomial.monic_X_pow 4).add_of_left
        (lt_of_le_of_lt Polynomial.degree_C_le (by simp))
    have hg_deg : g.natDegree = 4 := by
      unfold g
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · simp
    have hEis : g.IsEisensteinAt P := by
      refine Polynomial.IsEisensteinAt.mk ?_ ?_ ?_
      · rw [hg_monic.leadingCoeff]
        exact hP_prime.one_notMem
      · intro k hk
        rw [hg_deg] at hk
        have hcoeff : g.coeff k = if k = 0 then cR else 0 := by
          unfold g
          rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
          have hk4 : k ≠ 4 := Nat.ne_of_lt hk
          simp [hk4]
        rw [hcoeff]
        split_ifs
        · exact hcR_mem
        · exact P.zero_mem
      · have h0 : g.coeff 0 = cR := by
          simp [g]
        rw [h0]
        exact hcR_not_mem_sq
    exact hEis.irreducible hP_prime hg_monic.isPrimitive (by rw [hg_deg]; norm_num)
  obtain ⟨u, hu'⟩ := hu
  rw [← hu']
  refine ⟨fun h => hg_irr.not_isUnit (isUnit_of_mul_isUnit_right h), fun x y hxy => ?_⟩
  have hgxy : g = (↑u⁻¹ * x) * y := by
    rw [mul_assoc, ← hxy, ← mul_assoc, Units.inv_mul, one_mul]
  rcases hg_irr.isUnit_or_isUnit hgxy with hx | hy
  · left
    have hux : IsUnit (↑u * (↑u⁻¹ * x)) := u.isUnit.mul hx
    simpa [← mul_assoc] using hux
  · exact Or.inr hy

private lemma isGeomIrreducible_F0 (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    IsGeomIrreducible K F0 := by
  unfold IsGeomIrreducible
  rw [polyOverGeom_F0]
  exact irreducible_diag4 (two_ne_zero_geom K h2)
    (pow_ne_zero 3 (tGeom_ne_zero K))
    (pow_ne_zero 3 (tGeom_add_one_ne_zero K))

private lemma prime_X_add_one {K : Type*} [Field K] :
    Prime (Polynomial.X + 1 : Polynomial K) := by
  have h : (Polynomial.X + 1 : Polynomial K) = Polynomial.X - Polynomial.C (-1 : K) := by
    simp
  rw [h]
  exact prime_X_sub_C (-1 : K)

private lemma not_dvd_X_X_add_one {K : Type*} [Field K] :
    ¬ (Polynomial.X : Polynomial K) ∣ (Polynomial.X + 1) := by
  intro h
  have h0 : Polynomial.eval 0 (Polynomial.X + 1 : Polynomial K) = 0 := by
    have h1 : (Polynomial.X - Polynomial.C (0 : K)) ∣ (Polynomial.X + 1) := by
      simpa only [map_zero, sub_zero] using h
    exact Polynomial.dvd_iff_isRoot.mp h1
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, zero_add] at h0
  exact one_ne_zero h0

private lemma not_dvd_X_add_one_X {K : Type*} [Field K] :
    ¬ (Polynomial.X + 1 : Polynomial K) ∣ Polynomial.X := by
  intro h
  have h1 : (Polynomial.X - Polynomial.C (-1 : K)) ∣ Polynomial.X := by
    simpa only [map_neg, map_one, sub_neg_eq_add] using h
  have h0 : Polynomial.eval (-1 : K) (Polynomial.X : Polynomial K) = 0 :=
    Polynomial.dvd_iff_isRoot.mp h1
  simp only [Polynomial.eval_X] at h0
  exact neg_ne_zero.mpr one_ne_zero h0

private lemma isUnit_of_mul_one {R : Type*} [CommRing R] {a b : R} (h : a * b = 1) :
    IsUnit a :=
  ⟨⟨a, b, h, by rw [mul_comm]; exact h⟩, rfl⟩

private lemma emultiplicity_prime_self {K : Type*} [Field K] {π : Polynomial K}
    (hπ : Prime π) : emultiplicity π π = (1 : ℕ) := by
  rw [emultiplicity_eq_coe]
  refine ⟨by simp, ?_⟩
  rintro ⟨r, hr⟩
  have h1 : π * r = 1 := mul_left_cancel₀ hπ.ne_zero (by
    calc π * (π * r) = π ^ (1 + 1) * r := by ring
      _ = π := hr.symm
      _ = π * 1 := (mul_one π).symm)
  exact hπ.not_isUnit (isUnit_of_mul_one h1)

private lemma no_pow4_eq_mul_cube {K : Type*} [Field K] {π u v : Polynomial K}
    (hπ : Prime π) (hu : u ≠ 0) (hv : v ≠ 0) (heq : u ^ 4 = π ^ 3 * v ^ 4) : False := by
  have : DecidableEq K := Classical.decEq K
  have hfin_u : FiniteMultiplicity π u := FiniteMultiplicity.of_prime_left hπ hu
  have hfin_v : FiniteMultiplicity π v := FiniteMultiplicity.of_prime_left hπ hv
  have hm := congrArg (emultiplicity π) heq
  rw [emultiplicity_pow hπ, emultiplicity_mul hπ, emultiplicity_pow hπ,
    emultiplicity_pow hπ, emultiplicity_prime_self hπ,
    hfin_u.emultiplicity_eq_multiplicity, hfin_v.emultiplicity_eq_multiplicity] at hm
  norm_cast at hm
  omega

private lemma no_pow4_eq_neg_mul_cube {K : Type*} [Field K] {π u v : Polynomial K}
    (hπ : Prime π) (hu : u ≠ 0) (hv : v ≠ 0) (heq : π ^ 3 * u ^ 4 = -(v ^ 4)) : False := by
  have : DecidableEq K := Classical.decEq K
  have hfin_u : FiniteMultiplicity π u := FiniteMultiplicity.of_prime_left hπ hu
  have hfin_v : FiniteMultiplicity π v := FiniteMultiplicity.of_prime_left hπ hv
  have hm := congrArg (emultiplicity π) heq
  rw [emultiplicity_mul hπ, emultiplicity_pow hπ, emultiplicity_pow hπ,
    emultiplicity_prime_self hπ, emultiplicity_neg, emultiplicity_pow hπ,
    hfin_u.emultiplicity_eq_multiplicity, hfin_v.emultiplicity_eq_multiplicity] at hm
  norm_cast at hm
  omega

private lemma no_cube_mul_pow4_eq_cube_mul_pow4 {K : Type*} [Field K]
    {π ρ u v : Polynomial K} (hπ : Prime π) (hndvd : ¬ π ∣ ρ)
    (hu : u ≠ 0) (hv : v ≠ 0) (heq : π ^ 3 * u ^ 4 = ρ ^ 3 * v ^ 4) : False := by
  have : DecidableEq K := Classical.decEq K
  have hfin_u : FiniteMultiplicity π u := FiniteMultiplicity.of_prime_left hπ hu
  have hfin_v : FiniteMultiplicity π v := FiniteMultiplicity.of_prime_left hπ hv
  have hρ0 : emultiplicity π ρ = 0 := emultiplicity_eq_zero.mpr hndvd
  have hm := congrArg (emultiplicity π) heq
  rw [emultiplicity_mul hπ, emultiplicity_mul hπ, emultiplicity_pow hπ, emultiplicity_pow hπ,
    emultiplicity_pow hπ, emultiplicity_pow hπ, emultiplicity_prime_self hπ, hρ0,
    hfin_u.emultiplicity_eq_multiplicity, hfin_v.emultiplicity_eq_multiplicity] at hm
  simp only [mul_zero, zero_add] at hm
  norm_cast at hm
  omega

private lemma no_poly_sol_charZero (K : Type*) [Field K] [CharZero K]
    (p0 p1 p2 : Polynomial K) (hne : p0 ≠ 0 ∨ p1 ≠ 0 ∨ p2 ≠ 0)
    (heq : Polynomial.X ^ 3 * p0 ^ 4 + p1 ^ 4 - (Polynomial.X + 1) ^ 3 * p2 ^ 4 = 0) :
    False := by
  classical
  let g := EuclideanDomain.gcd p0 (EuclideanDomain.gcd p1 p2)
  have hg_ne : g ≠ 0 := by
    intro hg0
    have h0 : p0 = 0 := (EuclideanDomain.gcd_eq_zero_iff.mp hg0).1
    have h12 : EuclideanDomain.gcd p1 p2 = 0 := (EuclideanDomain.gcd_eq_zero_iff.mp hg0).2
    have h1 : p1 = 0 := (EuclideanDomain.gcd_eq_zero_iff.mp h12).1
    have h2 : p2 = 0 := (EuclideanDomain.gcd_eq_zero_iff.mp h12).2
    rcases hne with h | h | h <;> exact h (by assumption)
  have hd0 : g ∣ p0 := EuclideanDomain.gcd_dvd_left _ _
  have hd1 : g ∣ p1 :=
    dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)
  have hd2 : g ∣ p2 :=
    dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _)
  obtain ⟨u0, hu0⟩ := hd0
  obtain ⟨u1, hu1⟩ := hd1
  obtain ⟨u2, hu2⟩ := hd2
  have hg_cop : ∀ q : Polynomial K, q ∣ u0 → q ∣ u1 → q ∣ u2 → IsUnit q := by
    intro q hq0 hq1 hq2
    have hqg0 : g * q ∣ p0 := by rw [hu0]; exact mul_dvd_mul_left g hq0
    have hqg1 : g * q ∣ p1 := by rw [hu1]; exact mul_dvd_mul_left g hq1
    have hqg2 : g * q ∣ p2 := by rw [hu2]; exact mul_dvd_mul_left g hq2
    have hqg : g * q ∣ g := EuclideanDomain.dvd_gcd hqg0 (EuclideanDomain.dvd_gcd hqg1 hqg2)
    obtain ⟨r, hr⟩ := hqg
    have hqr : q * r = 1 := mul_left_cancel₀ hg_ne (by simpa [mul_assoc] using hr.symm)
    exact isUnit_of_mul_one hqr
  have hune : u0 ≠ 0 ∨ u1 ≠ 0 ∨ u2 ≠ 0 := by
    rcases hne with h | h | h
    · left; intro hu; exact h (by simp [hu0, hu])
    · right; left; intro hu; exact h (by simp [hu1, hu])
    · right; right; intro hu; exact h (by simp [hu2, hu])
  have hueq : Polynomial.X ^ 3 * u0 ^ 4 + u1 ^ 4 - (Polynomial.X + 1) ^ 3 * u2 ^ 4 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hg_ne)
    rw [mul_zero]
    have hfact :
        g ^ 4 * (Polynomial.X ^ 3 * u0 ^ 4 + u1 ^ 4 - (Polynomial.X + 1) ^ 3 * u2 ^ 4) =
        Polynomial.X ^ 3 * (g * u0) ^ 4 + (g * u1) ^ 4 - (Polynomial.X + 1) ^ 3 * (g * u2) ^ 4 := by
      ring
    rw [hfact, ← hu0, ← hu1, ← hu2, heq]
  have hu0_ne : u0 ≠ 0 := by
    intro h0
    rw [h0] at hueq
    simp only [zero_pow (by norm_num : 4 ≠ 0), mul_zero, zero_add, sub_eq_zero] at hueq
    have hu2_ne : u2 ≠ 0 := by
      intro h2
      rw [h2] at hueq
      simp only [zero_pow (by norm_num : 4 ≠ 0), mul_zero] at hueq
      have h1 : u1 = 0 := eq_zero_of_pow_eq_zero hueq
      rcases hune with h | h | h <;> exact h (by assumption)
    have hu1_ne : u1 ≠ 0 := by
      intro h1
      rw [h1] at hueq
      simp only [zero_pow (by norm_num : 4 ≠ 0)] at hueq
      exact mul_ne_zero (pow_ne_zero 3 prime_X_add_one.ne_zero)
        (pow_ne_zero 4 hu2_ne) hueq.symm
    exact no_pow4_eq_mul_cube prime_X_add_one hu1_ne hu2_ne hueq
  have hu2_ne : u2 ≠ 0 := by
    intro h2
    rw [h2] at hueq
    simp only [zero_pow (by norm_num : 4 ≠ 0), mul_zero, sub_zero] at hueq
    have hu1_ne : u1 ≠ 0 := by
      intro h1
      rw [h1] at hueq
      simp only [zero_pow (by norm_num : 4 ≠ 0), add_zero] at hueq
      exact mul_ne_zero (pow_ne_zero 3 Polynomial.X_ne_zero) (pow_ne_zero 4 hu0_ne) hueq
    exact no_pow4_eq_neg_mul_cube Polynomial.prime_X hu0_ne hu1_ne
      (eq_neg_of_add_eq_zero_left hueq)
  have hu1_ne : u1 ≠ 0 := by
    intro h1
    rw [h1] at hueq
    simp only [zero_pow (by norm_num : 4 ≠ 0), add_zero, sub_eq_zero] at hueq
    exact no_cube_mul_pow4_eq_cube_mul_pow4 Polynomial.prime_X not_dvd_X_X_add_one
      hu0_ne hu2_ne hueq
  set A : Polynomial K := Polynomial.X ^ 3 * u0 ^ 4
  set B : Polynomial K := u1 ^ 4
  set C : Polynomial K := -((Polynomial.X + 1) ^ 3 * u2 ^ 4)
  have hA_ne : A ≠ 0 := mul_ne_zero (pow_ne_zero 3 Polynomial.X_ne_zero) (pow_ne_zero 4 hu0_ne)
  have hB_ne : B ≠ 0 := pow_ne_zero 4 hu1_ne
  have hC_ne : C ≠ 0 := neg_ne_zero.mpr
    (mul_ne_zero (pow_ne_zero 3 prime_X_add_one.ne_zero) (pow_ne_zero 4 hu2_ne))
  have hsum : A + B + C = 0 := by
    simpa [A, B, C, sub_eq_add_neg] using hueq
  have hX_not_u1 : ¬ (Polynomial.X : Polynomial K) ∣ u1 := by
    intro hXu1
    have hXC : Polynomial.X ∣ C := by
      have hAB : Polynomial.X ∣ A + B :=
        dvd_add (dvd_mul_of_dvd_left (dvd_pow_self _ (by norm_num)) _)
          (dvd_trans hXu1 (dvd_pow_self _ (by norm_num)))
      have hCeq : C = -(A + B) := eq_neg_of_add_eq_zero_right hsum
      rw [hCeq]
      exact hAB.neg_right
    have hXu2 : Polynomial.X ∣ u2 := by
      have h1 : Polynomial.X ∣ (Polynomial.X + 1) ^ 3 * u2 ^ 4 := by
        simpa [C] using hXC.neg_right
      rcases Polynomial.prime_X.dvd_or_dvd h1 with h | h
      · exact absurd (Polynomial.prime_X.dvd_of_dvd_pow h) not_dvd_X_X_add_one
      · exact Polynomial.prime_X.dvd_of_dvd_pow h
    have hX4A : Polynomial.X ^ 4 ∣ A := by
      have hX4B : Polynomial.X ^ 4 ∣ B := pow_dvd_pow_of_dvd hXu1 4
      have hX4C : Polynomial.X ^ 4 ∣ C := by
        simpa [C] using (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hXu2 4) _).neg_right
      have hAeq : A = -(B + C) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← add_assoc]; exact hsum
      rw [hAeq]
      exact (dvd_add hX4B hX4C).neg_right
    have hXu0 : Polynomial.X ∣ u0 := by
      obtain ⟨r, hr⟩ := hX4A
      have hX3 : (Polynomial.X ^ 3 : Polynomial K) ≠ 0 := pow_ne_zero 3 Polynomial.X_ne_zero
      have h1 : u0 ^ 4 = Polynomial.X * r := by
        apply mul_left_cancel₀ hX3
        have : Polynomial.X ^ 3 * (Polynomial.X * r) = Polynomial.X ^ 4 * r := by ring
        rw [this, ← hr]
      exact Polynomial.prime_X.dvd_of_dvd_pow ⟨r, h1⟩
    exact Polynomial.prime_X.not_isUnit (hg_cop _ hXu0 hXu1 hXu2)
  have hX1_not_u1 : ¬ (Polynomial.X + 1 : Polynomial K) ∣ u1 := by
    intro hX1u1
    have hX1A : Polynomial.X + 1 ∣ A := by
      have hBC : Polynomial.X + 1 ∣ B + C :=
        dvd_add (dvd_trans hX1u1 (dvd_pow_self _ (by norm_num)))
          ((dvd_mul_of_dvd_left (dvd_pow_self _ (by norm_num)) _).neg_right)
      have hAeq : A = -(B + C) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← add_assoc]; exact hsum
      rw [hAeq]
      exact hBC.neg_right
    have hX1u0 : Polynomial.X + 1 ∣ u0 := by
      rcases prime_X_add_one.dvd_or_dvd hX1A with h | h
      · exact absurd (prime_X_add_one.dvd_of_dvd_pow h) not_dvd_X_add_one_X
      · exact prime_X_add_one.dvd_of_dvd_pow h
    have hX14C : (Polynomial.X + 1) ^ 4 ∣ C := by
      have hX14A : (Polynomial.X + 1) ^ 4 ∣ A :=
        dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hX1u0 4) _
      have hX14B : (Polynomial.X + 1) ^ 4 ∣ B := pow_dvd_pow_of_dvd hX1u1 4
      have hCeq : C = -(A + B) := eq_neg_of_add_eq_zero_right hsum
      rw [hCeq]
      exact (dvd_add hX14A hX14B).neg_right
    have hX1u2 : Polynomial.X + 1 ∣ u2 := by
      have h1 : (Polynomial.X + 1) ^ 4 ∣ (Polynomial.X + 1) ^ 3 * u2 ^ 4 := by
        simpa [C] using hX14C.neg_right
      obtain ⟨r, hr⟩ := h1
      have h3 : ((Polynomial.X + 1) ^ 3 : Polynomial K) ≠ 0 :=
        pow_ne_zero 3 prime_X_add_one.ne_zero
      have h2 : u2 ^ 4 = (Polynomial.X + 1) * r := by
        apply mul_left_cancel₀ h3
        have : (Polynomial.X + 1) ^ 3 * ((Polynomial.X + 1) * r) =
            (Polynomial.X + 1) ^ 4 * r := by ring
        rw [this, ← hr]
      exact prime_X_add_one.dvd_of_dvd_pow ⟨r, h2⟩
    exact prime_X_add_one.not_isUnit (hg_cop _ hX1u0 hX1u1 hX1u2)
  have hAB_cop : IsCoprime A B := by
    refine EuclideanDomain.isCoprime_of_dvd (fun ⟨hA, _⟩ => hA_ne hA) ?_
    intro z hz_nonunit hz_ne hzA hzB
    obtain ⟨q, hq_irr, hqz⟩ := WfDvdMonoid.exists_irreducible_factor hz_nonunit hz_ne
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hqA : q ∣ A := dvd_trans hqz hzA
    have hqB : q ∣ B := dvd_trans hqz hzB
    have hqu1 : q ∣ u1 := hq_prime.dvd_of_dvd_pow hqB
    have hq_not_X : ¬ q ∣ Polynomial.X := by
      intro hqX
      have hXq : Polynomial.X ∣ q :=
        (hq_prime.associated_of_dvd Polynomial.prime_X hqX).dvd'
      exact hX_not_u1 (dvd_trans hXq hqu1)
    have hqu0 : q ∣ u0 := by
      rcases hq_prime.dvd_or_dvd hqA with h | h
      · exact absurd (hq_prime.dvd_of_dvd_pow h) hq_not_X
      · exact hq_prime.dvd_of_dvd_pow h
    have hqC : q ∣ C := by
      have hCeq : C = -(A + B) := eq_neg_of_add_eq_zero_right hsum
      rw [hCeq]
      exact (dvd_add hqA hqB).neg_right
    have hq_not_X1 : ¬ q ∣ Polynomial.X + 1 := by
      intro hqX1
      have hX1q : Polynomial.X + 1 ∣ q :=
        (hq_prime.associated_of_dvd prime_X_add_one hqX1).dvd'
      exact hX1_not_u1 (dvd_trans hX1q hqu1)
    have hqu2 : q ∣ u2 := by
      have h1 : q ∣ (Polynomial.X + 1) ^ 3 * u2 ^ 4 := by
        simpa [C] using hqC.neg_right
      rcases hq_prime.dvd_or_dvd h1 with h | h
      · exact absurd (hq_prime.dvd_of_dvd_pow h) hq_not_X1
      · exact hq_prime.dvd_of_dvd_pow h
    exact hq_prime.not_isUnit (hg_cop q hqu0 hqu1 hqu2)
  have habc := Polynomial.abc hA_ne hB_ne hC_ne hAB_cop hsum
  have hdegA : A.natDegree = 3 + 4 * u0.natDegree := by
    simp [A, Polynomial.natDegree_mul, Polynomial.X_ne_zero, hu0_ne, Polynomial.natDegree_pow]
  have hdegB : B.natDegree = 4 * u1.natDegree := by
    simp [B, Polynomial.natDegree_pow]
  have hdegC : C.natDegree = 3 + 4 * u2.natDegree := by
    have hX1d : (Polynomial.X + 1 : Polynomial K).natDegree = 1 :=
      Polynomial.natDegree_X_add_C 1
    simp [C, Polynomial.natDegree_neg, Polynomial.natDegree_mul, prime_X_add_one.ne_zero,
      hu2_ne, Polynomial.natDegree_pow, hX1d]
  have hderivA_ne : Polynomial.derivative A ≠ 0 := by
    intro h0
    have hdeg0 : A.natDegree = 0 := Polynomial.derivative_eq_zero.mp h0
    omega
  rcases habc with ⟨h1, h2, h3⟩ | ⟨hdA, _, _⟩
  · have hprod_eq : A * B * C =
        -(((Polynomial.X : Polynomial K) ^ 3 * (Polynomial.X + 1) ^ 3) *
          (u0 ^ 4 * u1 ^ 4 * u2 ^ 4)) := by
      simp [A, B, C]; ring
    have hrad_dvd : UniqueFactorizationMonoid.radical (A * B * C) ∣
        Polynomial.X * (Polynomial.X + 1) * u0 * u1 * u2 := by
      rw [hprod_eq, UniqueFactorizationDomain.radical_neg]
      have h1d := UniqueFactorizationMonoid.radical_mul_dvd
        (a := (Polynomial.X : Polynomial K) ^ 3 * (Polynomial.X + 1) ^ 3)
        (b := u0 ^ 4 * u1 ^ 4 * u2 ^ 4)
      have h2d := UniqueFactorizationMonoid.radical_mul_dvd
        (a := (Polynomial.X : Polynomial K) ^ 3) (b := (Polynomial.X + 1) ^ 3)
      have h3d := UniqueFactorizationMonoid.radical_mul_dvd
        (a := u0 ^ 4 * u1 ^ 4) (b := u2 ^ 4)
      have h4d := UniqueFactorizationMonoid.radical_mul_dvd
        (a := u0 ^ 4) (b := u1 ^ 4)
      have hstep : UniqueFactorizationMonoid.radical
          (((Polynomial.X : Polynomial K) ^ 3 * (Polynomial.X + 1) ^ 3) *
            (u0 ^ 4 * u1 ^ 4 * u2 ^ 4)) ∣
          UniqueFactorizationMonoid.radical (Polynomial.X ^ 3) *
          UniqueFactorizationMonoid.radical ((Polynomial.X + 1) ^ 3) *
          UniqueFactorizationMonoid.radical (u0 ^ 4) *
          UniqueFactorizationMonoid.radical (u1 ^ 4) *
          UniqueFactorizationMonoid.radical (u2 ^ 4) := by
        calc _ ∣ _ := h1d
          _ ∣ (UniqueFactorizationMonoid.radical (Polynomial.X ^ 3) *
                UniqueFactorizationMonoid.radical ((Polynomial.X + 1) ^ 3)) *
              ((UniqueFactorizationMonoid.radical (u0 ^ 4) *
                UniqueFactorizationMonoid.radical (u1 ^ 4)) *
                UniqueFactorizationMonoid.radical (u2 ^ 4)) :=
            mul_dvd_mul h2d (dvd_trans h3d (mul_dvd_mul_right h4d _))
          _ = _ := by ring
      refine dvd_trans hstep ?_
      have hd_pow : ∀ (f : Polynomial K) (m : ℕ),
          UniqueFactorizationMonoid.radical (f ^ m) ∣ f := fun _ _ =>
        dvd_trans UniqueFactorizationMonoid.radical_pow_dvd
          UniqueFactorizationMonoid.radical_dvd_self
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
        (hd_pow _ _) (hd_pow _ _)) (hd_pow _ _)) (hd_pow _ _)) (hd_pow _ _)
    have htarget_ne :
        (Polynomial.X * (Polynomial.X + 1) * u0 * u1 * u2 : Polynomial K) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero Polynomial.X_ne_zero prime_X_add_one.ne_zero) hu0_ne) hu1_ne) hu2_ne
    have hrad_le : (UniqueFactorizationMonoid.radical (A * B * C)).natDegree ≤
        2 + u0.natDegree + u1.natDegree + u2.natDegree := by
      have hle := Polynomial.natDegree_le_of_dvd hrad_dvd htarget_ne
      have hdeg_t : (Polynomial.X * (Polynomial.X + 1) * u0 * u1 * u2 : Polynomial K).natDegree =
          2 + u0.natDegree + u1.natDegree + u2.natDegree := by
        have hX1d : (Polynomial.X + 1 : Polynomial K).natDegree = 1 :=
          Polynomial.natDegree_X_add_C 1
        simp [Polynomial.natDegree_mul, Polynomial.X_ne_zero, prime_X_add_one.ne_zero,
          hu0_ne, hu1_ne, hu2_ne, hX1d]
      omega
    omega
  · exact hderivA_ne hdA

private lemma algebraMap_ratFunc_ne_zero {K : Type*} [Field K] {p : Polynomial K} (hp : p ≠ 0) :
    algebraMap (Polynomial K) (RatFunc K) p ≠ 0 := by
  intro h
  exact hp (IsFractionRing.injective (Polynomial K) (RatFunc K) (by rw [h, map_zero]))

private lemma not_hasProjPoint_Qbar : ¬ HasProjPoint (AlgebraicClosure ℚ) F0 := by
  rintro ⟨x, ⟨i0, hi0⟩, hx⟩
  set d0 : Polynomial (AlgebraicClosure ℚ) := RatFunc.denom (x 0)
  set d1 : Polynomial (AlgebraicClosure ℚ) := RatFunc.denom (x 1)
  set d2 : Polynomial (AlgebraicClosure ℚ) := RatFunc.denom (x 2)
  have hd0 : d0 ≠ 0 := RatFunc.denom_ne_zero (x 0)
  have hd1 : d1 ≠ 0 := RatFunc.denom_ne_zero (x 1)
  have hd2 : d2 ≠ 0 := RatFunc.denom_ne_zero (x 2)
  set D : Polynomial (AlgebraicClosure ℚ) := d0 * d1 * d2
  set p0 : Polynomial (AlgebraicClosure ℚ) := RatFunc.num (x 0) * d1 * d2
  set p1 : Polynomial (AlgebraicClosure ℚ) := RatFunc.num (x 1) * d0 * d2
  set p2 : Polynomial (AlgebraicClosure ℚ) := RatFunc.num (x 2) * d0 * d1
  have hD_ne : algebraMap (Polynomial (AlgebraicClosure ℚ))
      (RatFunc (AlgebraicClosure ℚ)) D ≠ 0 :=
    algebraMap_ratFunc_ne_zero (mul_ne_zero (mul_ne_zero hd0 hd1) hd2)
  have hp0 : algebraMap (Polynomial (AlgebraicClosure ℚ)) (RatFunc (AlgebraicClosure ℚ)) p0 =
      algebraMap (Polynomial (AlgebraicClosure ℚ)) (RatFunc (AlgebraicClosure ℚ)) D * x 0 := by
    have hd0' : algebraMap (Polynomial (AlgebraicClosure ℚ))
        (RatFunc (AlgebraicClosure ℚ)) (x 0).denom ≠ 0 := algebraMap_ratFunc_ne_zero hd0
    rw [← RatFunc.num_div_denom (x 0)]
    simp only [p0, D, d0, map_mul]
    rw [mul_div_assoc', eq_div_iff hd0']
    ring
  have hp1 : algebraMap (Polynomial (AlgebraicClosure ℚ)) (RatFunc (AlgebraicClosure ℚ)) p1 =
      algebraMap (Polynomial (AlgebraicClosure ℚ)) (RatFunc (AlgebraicClosure ℚ)) D * x 1 := by
    have hd1' : algebraMap (Polynomial (AlgebraicClosure ℚ))
        (RatFunc (AlgebraicClosure ℚ)) (x 1).denom ≠ 0 := algebraMap_ratFunc_ne_zero hd1
    rw [← RatFunc.num_div_denom (x 1)]
    simp only [p1, D, d1, map_mul]
    rw [mul_div_assoc', eq_div_iff hd1']
    ring
  have hp2 : algebraMap (Polynomial (AlgebraicClosure ℚ)) (RatFunc (AlgebraicClosure ℚ)) p2 =
      algebraMap (Polynomial (AlgebraicClosure ℚ)) (RatFunc (AlgebraicClosure ℚ)) D * x 2 := by
    have hd2' : algebraMap (Polynomial (AlgebraicClosure ℚ))
        (RatFunc (AlgebraicClosure ℚ)) (x 2).denom ≠ 0 := algebraMap_ratFunc_ne_zero hd2
    rw [← RatFunc.num_div_denom (x 2)]
    simp only [p2, D, d2, map_mul]
    rw [mul_div_assoc', eq_div_iff hd2']
    ring
  have hne : p0 ≠ 0 ∨ p1 ≠ 0 ∨ p2 ≠ 0 := by
    fin_cases i0
    · left; intro h0
      have := hp0; rw [h0, map_zero] at this
      exact mul_ne_zero hD_ne hi0 this.symm
    · right; left; intro h1
      have := hp1; rw [h1, map_zero] at this
      exact mul_ne_zero hD_ne hi0 this.symm
    · right; right; intro h2
      have := hp2; rw [h2, map_zero] at this
      exact mul_ne_zero hD_ne hi0 this.symm
  have hFx : (RatFunc.X : RatFunc (AlgebraicClosure ℚ)) ^ 3 * x 0 ^ 4 + x 1 ^ 4 -
      ((RatFunc.X : RatFunc (AlgebraicClosure ℚ)) + 1) ^ 3 * x 2 ^ 4 = 0 := by
    simpa [polyOverRatFunc_F0] using hx
  have heq : Polynomial.X ^ 3 * p0 ^ 4 + p1 ^ 4 - (Polynomial.X + 1) ^ 3 * p2 ^ 4 = 0 := by
    apply IsFractionRing.injective (Polynomial (AlgebraicClosure ℚ)) (RatFunc (AlgebraicClosure ℚ))
    rw [map_zero, map_sub, map_add, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, map_pow,
      map_add, map_one, hp0, hp1, hp2, RatFunc.algebraMap_X]
    calc RatFunc.X ^ 3 * (algebraMap _ _ D * x 0) ^ 4 +
          (algebraMap _ _ D * x 1) ^ 4 -
          (RatFunc.X + 1) ^ 3 * (algebraMap _ _ D * x 2) ^ 4
        = (algebraMap _ _ D) ^ 4 *
          (RatFunc.X ^ 3 * x 0 ^ 4 + x 1 ^ 4 - (RatFunc.X + 1) ^ 3 * x 2 ^ 4) := by ring
      _ = 0 := by rw [hFx, mul_zero]
  exact no_poly_sol_charZero (AlgebraicClosure ℚ) p0 p1 p2 hne heq

private lemma hasProjPoint_mod_p (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    HasProjPoint (AlgebraicClosure (ZMod p)) F0 := by
  let K := AlgebraicClosure (ZMod p)
  let k : ℕ := p / 4
  have hpk : 4 * k + 3 = p := by omega
  let x : Fin 3 → RatFunc K := ![RatFunc.X ^ k, 1, (RatFunc.X + 1) ^ k]
  refine ⟨x, ⟨1, by simp [x]⟩, ?_⟩
  rw [polyOverRatFunc_F0]
  simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, x,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, one_pow]
  have h1 : (RatFunc.X : RatFunc K) ^ 3 * (RatFunc.X ^ k) ^ 4 = RatFunc.X ^ p := by
    rw [← pow_mul, ← pow_add, mul_comm k 4, add_comm 3 (4 * k), hpk]
  have h2 : ((RatFunc.X : RatFunc K) + 1) ^ 3 * ((RatFunc.X + 1) ^ k) ^ 4 =
      (RatFunc.X + 1) ^ p := by
    rw [← pow_mul, ← pow_add, mul_comm k 4, add_comm 3 (4 * k), hpk]
  rw [h1, h2]
  have hcharK : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hcharPoly : CharP (Polynomial K) p :=
    charP_of_injective_algebraMap (Polynomial.C_injective) p
  have hcharRF : CharP (RatFunc K) p :=
    charP_of_injective_algebraMap (IsFractionRing.injective (Polynomial K) (RatFunc K)) p
  rw [add_pow_char, one_pow, sub_self]

private lemma exists_prime_mod4_eq3 (N : ℕ) : ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ p % 4 = 3 := by
  let m : ℕ := max N 3
  let M : ℕ := 4 * m.factorial - 1
  have hmf : 1 ≤ m.factorial := Nat.factorial_pos m
  have hM3 : M % 4 = 3 := by
    have h4 : 4 * m.factorial = M + 1 := by omega
    omega
  have hM_ne0 : M ≠ 0 := by omega
  have hex : ∃ p ∈ M.primeFactorsList, p % 4 = 3 := by
    by_contra hall
    push Not at hall
    have hprod : M.primeFactorsList.prod % 4 = 1 := by
      have hlist : ∀ l : List ℕ, (∀ q ∈ l, q % 4 = 1) → l.prod % 4 = 1 := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a t ih =>
          intro h
          rw [List.prod_cons, Nat.mul_mod, h a (by simp), ih (fun q hq => h q (by simp [hq]))]
      apply hlist
      intro q hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hq
      have hqdvd : q ∣ M := Nat.dvd_of_mem_primeFactorsList hq
      have hqne2 : q ≠ 2 := by
        intro h2
        rw [h2] at hqdvd
        omega
      have hqodd : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left hqne2
      have hqne3 := hall q hq
      omega
    rw [Nat.prod_primeFactorsList hM_ne0] at hprod
    omega
  obtain ⟨p, hp_mem, hp3⟩ := hex
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem
  have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactorsList hp_mem
  have hpm : m < p := by
    by_contra hle
    push Not at hle
    have hpfac : p ∣ m.factorial := Nat.dvd_factorial hp.pos hle
    have hp4 : p ∣ 4 * m.factorial := dvd_mul_of_dvd_right hpfac 4
    have hp1 : p ∣ 1 := by
      have hsub : 4 * m.factorial - M = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hp4 hpdvd
    exact hp.not_dvd_one hp1
  exact ⟨p, hp, le_trans (le_max_left N 3) (le_of_lt hpm), hp3⟩

private lemma two_ne_zero_zmod_alg (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    (2 : AlgebraicClosure (ZMod p)) ≠ 0 := by
  intro h
  have h2z : (2 : ZMod p) = 0 := by
    apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
    rw [map_ofNat, map_zero]
    exact h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_251365.main) := by
  intro hmain
  have hiff := hmain 2 4 (by norm_num) (by norm_num) F0 F0_isHomogeneous
    (isSmooth_F0 (AlgebraicClosure ℚ) (by norm_num))
    (isGeomIrreducible_F0 (AlgebraicClosure ℚ) (by norm_num))
    ⟨3, fun p _ hp3 =>
      ⟨isSmooth_F0 (AlgebraicClosure (ZMod p)) (two_ne_zero_zmod_alg p hp3),
       isGeomIrreducible_F0 (AlgebraicClosure (ZMod p)) (two_ne_zero_zmod_alg p hp3)⟩⟩
  obtain ⟨N, hN⟩ := hiff.mp not_hasProjPoint_Qbar
  obtain ⟨p, hp, hpN, hp3⟩ := exists_prime_mod4_eq3 N
  have : Fact p.Prime := ⟨hp⟩
  exact hN p hpN (hasProjPoint_mod_p p hp3)

end OMA.P_mo_251365

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251365.main) :=
  OMA.P_mo_251365.disproof_aux
