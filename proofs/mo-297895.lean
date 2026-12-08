import OMAStatements.S_mo_297895

-- Crux: For every universe u, every finite field K : Type u of characteristic 2,
-- and every natural number r > 0, let L = FiniteExtension K 2 and let f be
-- Spec L ⟶ Spec K induced by algebraMap K L. Then
-- pointCount f r = if 2 ∣ r then 2 else 0.

open AlgebraicGeometry CategoryTheory OMA.S_mo_297895
open scoped Polynomial

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

universe u

section Geometry

variable (K : Type u) [Field K] [Finite K]

private abbrev L := FiniteExtension K 2

private noncomputable def f : Spec (CommRingCat.of (L K)) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (L K)))

private noncomputable def pointsEquiv (r : ℕ) :
    { x : Spec (CommRingCat.of (FiniteExtension K r)) ⟶ Spec (CommRingCat.of (L K)) //
        x ≫ f K = Spec.map (CommRingCat.ofHom (algebraMap K (FiniteExtension K r))) } ≃
      (L K →ₐ[K] FiniteExtension K r) where
  toFun x :=
    { toRingHom := (Spec.preimage x.1).hom
      commutes' := fun a => by
        have h := Spec.map_injective (by
          rw [Spec.map_comp, Spec.map_preimage]
          exact x.2 : Spec.map (CommRingCat.ofHom (algebraMap K (L K)) ≫ Spec.preimage x.1) =
            Spec.map (CommRingCat.ofHom (algebraMap K (FiniteExtension K r))))
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a }
  invFun g := ⟨Spec.map (CommRingCat.ofHom g.toRingHom), by
    change Spec.map (CommRingCat.ofHom g.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (L K))) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    ext a
    exact g.commutes a⟩
  left_inv x := by
    apply Subtype.ext
    exact Spec.map_preimage x.1
  right_inv g := by
    apply AlgHom.coe_ringHom_injective
    exact congrArg CommRingCat.Hom.hom (Spec.preimage_map (CommRingCat.ofHom g.toRingHom))

private theorem extension_finrank [CharP K 2] (r : ℕ) (hr : 0 < r) :
    Module.finrank K (FiniteExtension K r) = r := by
  letI : NeZero r := ⟨hr.ne'⟩
  let e := Polynomial.IsSplittingField.algEquiv (FiniteField.Extension K 2 r)
    (Polynomial.X ^ (Nat.card K ^ r) - Polynomial.X : K[X])
  exact e.toLinearEquiv.finrank_eq.symm.trans (FiniteField.finrank_extension K 2 r)

private theorem point_count [CharP K 2] (r : ℕ) (hr : 0 < r) :
    pointCount (f K) r = if 2 ∣ r then 2 else 0 := by
  classical
  rw [pointCount, Nat.card_congr (pointsEquiv K r)]
  have h₁ : Module.finrank K (L K) = 2 := extension_finrank K 2 (by decide)
  have h₂ : Module.finrank K (FiniteExtension K r) = r := extension_finrank K r hr
  split_ifs with hd
  · rw [FiniteField.natCard_algHom_of_finrank_dvd, h₁]
    rwa [h₁, h₂]
  · refine Nat.card_eq_zero.mpr (Or.inl ⟨fun g => hd ?_⟩)
    have hh := FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨g⟩
    rwa [h₁, h₂] at hh

private theorem fSmooth : Smooth (f K) := by
  rw [f, HasRingHomProperty.Spec_iff (P := @Smooth)]
  change RingHom.Smooth (algebraMap K (L K))
  letI := Algebra.FormallyEtale.of_isSeparable K (L K)
  exact RingHom.smooth_algebraMap.mpr
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

private theorem fDimension :
    topologicalKrullDim (↑(Spec (CommRingCat.of (L K))) : Type u) =
      (((0 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  change topologicalKrullDim (PrimeSpectrum (L K)) = 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]

private theorem fFinite : IsFinite (f K) := by
  rw [f, IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

private theorem fProjective : IsProjectiveOver (f K) := by
  classical
  obtain ⟨a, ha⟩ := Field.exists_primitive_element_of_finite_top K (L K)
  have hs : Function.Surjective (Polynomial.aeval (R := K) a) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval]
    exact (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic (fun x _ =>
      Algebra.IsAlgebraic.isAlgebraic x)).mp ha
  -- Use the affine chart where the first homogeneous coordinate is nonzero.
  let G := MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) K
  let x : MvPolynomial (Fin (1 + 1)) K := MvPolynomial.X 0
  let y : MvPolynomial (Fin (1 + 1)) K := MvPolynomial.X 1
  have hx : x ∈ G 1 := by
    change x.IsHomogeneous 1
    exact MvPolynomial.isHomogeneous_X K 0
  have hy : y ∈ G (1 • (1 : ℕ)) := by
    change y.IsHomogeneous 1
    exact MvPolynomial.isHomogeneous_X K 1
  let A := HomogeneousLocalization.Away G x
  let ev : MvPolynomial (Fin (1 + 1)) K →+* L K :=
    MvPolynomial.eval₂Hom (algebraMap K (L K)) (fun i => if i = 0 then 1 else a)
  have hex : ev x = 1 := by simp [ev, x]
  have hey : ev y = a := by simp [ev, y]
  have hu : IsUnit (ev x) := hex.symm ▸ isUnit_one
  let evLoc : Localization.Away x →+* L K := IsLocalization.Away.lift x hu
  let rho : A →+* L K := evLoc.comp (algebraMap A (Localization.Away x))
  let c : K →+* ↥(G 0) := MvPolynomial.C.codRestrict (SetLike.GradeZero.subring G)
    (MvPolynomial.isHomogeneous_C (Fin (1 + 1)))
  let cA : K →+* A := (HomogeneousLocalization.fromZeroRingHom G (Submonoid.powers x)).comp c
  have hconst : rho.comp cA = algebraMap K (L K) := by
    apply RingHom.ext
    intro t
    change evLoc (algebraMap A (Localization.Away x)
      (HomogeneousLocalization.fromZeroRingHom G (Submonoid.powers x) (c t))) = _
    rw [← HomogeneousLocalization.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    change evLoc (algebraMap (MvPolynomial (Fin (1 + 1)) K) (Localization.Away x)
      (MvPolynomial.C t)) = _
    dsimp only [evLoc]
    rw [IsLocalization.Away.lift_eq]
    exact MvPolynomial.eval₂Hom_C _ _ _
  let z : A := HomogeneousLocalization.Away.mk G hx 1 y hy
  have hz : rho z = a := by
    change evLoc z.val = a
    rw [show z.val = Localization.mk y (⟨x ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers x) from rfl,
      Localization.mk_eq_mk']
    change IsLocalization.lift _ (IsLocalization.mk' (Localization.Away x) y _) = a
    rw [IsLocalization.lift_mk'_spec]
    simpa [hex] using hey
  let phi : K[X] →+* A := Polynomial.eval₂RingHom cA z
  have hphi : rho.comp phi = (Polynomial.aeval a).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro t
      simpa [phi] using DFunLike.congr_fun hconst t
    · simpa [phi] using hz
  have hsurj : Function.Surjective rho := by
    intro t
    obtain ⟨p, hp⟩ := hs t
    exact ⟨phi p, (DFunLike.congr_fun hphi p).trans hp⟩
  let j := Spec.map (CommRingCat.ofHom rho)
  let w := Proj.awayι G x hx (by decide)
  let i := j ≫ w
  have hcomp : i ≫ projectiveSpaceMap K 1 = f K := by
    change (j ≫ w) ≫ (Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom c)) = _
    rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun g : K →+* L K => Spec.map (CommRingCat.ofHom g)) hconst
  letI : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ hsurj
  letI : IsOpenImmersion w := inferInstanceAs (IsOpenImmersion (Proj.awayι G x hx _))
  letI : IsPreimmersion i := inferInstanceAs (IsPreimmersion (j ≫ w))
  -- The preimmersion has closed image because the structure map is finite.
  letI : IsFinite (i ≫ projectiveSpaceMap K 1) := by rw [hcomp]; exact fFinite K
  letI : IsSeparated (projectiveSpaceMap K 1) := by
    unfold projectiveSpaceMap
    infer_instance
  letI : UniversallyClosed i := UniversallyClosed.of_comp_of_isSeparated i (projectiveSpaceMap K 1)
  exact ⟨1, i, IsClosedImmersion.of_isPreimmersion i i.isClosedMap.isClosed_range, hcomp⟩

end Geometry

-- Use the monic denominator T² - 1 and the numerator -1.
private noncomputable def D : ℝ[X] := Polynomial.X ^ 2 - 1

private noncomputable def Z : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ) (-1) / algebraMap ℝ[X] (RatFunc ℝ) D

private theorem monic_D : D.Monic :=
  Polynomial.monic_X_pow_sub_C 1 (by decide : (2 : ℕ) ≠ 0)

private theorem degree_D : D.natDegree = 2 :=
  Polynomial.natDegree_X_pow_sub_C

private theorem denom_Z : Z.denom = D := by
  have h := (RatFunc.num_mul_eq_mul_denom_iff monic_D.ne_zero).mpr (rfl : Z = _)
  have hm : Z.denom = (-Z.num) * D := by linear_combination h
  apply Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff
  · exact RatFunc.denom_div_dvd _ _
  · exact Polynomial.natDegree_le_of_dvd ⟨-Z.num, by simpa [mul_comm] using hm⟩ Z.denom_ne_zero
  · rw [Z.monic_denom, monic_D]

private theorem num_Z : Z.num = -1 := by
  have h := (RatFunc.num_mul_eq_mul_denom_iff monic_D.ne_zero).mpr (rfl : Z = _)
  rw [denom_Z] at h
  exact mul_right_cancel₀ monic_D.ne_zero h

private theorem euler_Z : eulerCharacteristic Z = 2 := by
  simp [eulerCharacteristic, num_Z, denom_Z, degree_D]

private theorem count_series :
    let S : PowerSeries ℝ := PowerSeries.mk fun m => if 2 ∣ m + 1 then 2 else 0
    S * (PowerSeries.X ^ 2 - 1) = -(PowerSeries.C 2 * PowerSeries.X) := by
  dsimp only
  rw [mul_sub, mul_one]
  ext i
  simp only [map_sub, map_neg, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  obtain _ | _ | i := i
  · norm_num
  · norm_num
  · have hd : (2 ∣ i + 1) ↔ 2 ∣ (i + 1 + 1) + 1 := by omega
    have he : i + 1 + 1 ≠ 1 := by omega
    have hi : 2 ≤ i + 1 + 1 := by omega
    have hsub : i + 1 + 1 - 2 = i := by omega
    simp only [hi, if_true, hsub, PowerSeries.coeff_mk, he, if_false,
      mul_zero, neg_zero, ← hd, sub_self]

private theorem zeta_of_count (K : Type u) [Field K] [Finite K]
    (hc : ∀ r : ℕ, 0 < r → pointCount (f K) r = if 2 ∣ r then 2 else 0) :
    IsZetaFunction (f K) Z := by
  unfold IsZetaFunction
  dsimp only
  rw [num_Z, denom_Z]
  have hcounts : (PowerSeries.mk fun m => (pointCount (f K) (m + 1) : ℝ)) =
      PowerSeries.mk (fun m => if 2 ∣ m + 1 then (2 : ℝ) else 0) := by
    congr 1
    funext m
    rw [hc _ (Nat.succ_pos _)]
    split <;> norm_num
  rw [hcounts]
  simp only [D, Polynomial.coe_neg, Polynomial.coe_one, Polynomial.coe_sub,
    Polynomial.coe_pow, Polynomial.coe_X, map_sub, map_pow, map_one, map_neg,
    PowerSeries.constantCoeff_X, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_sub,
    neg_ne_zero, one_ne_zero, true_and, PowerSeries.derivative_one,
    PowerSeries.derivative_pow, PowerSeries.derivative_X, neg_zero, zero_mul,
    pow_one, mul_one, sub_zero]
  have hs := count_series
  dsimp only at hs
  rw [show (PowerSeries.C (2 : ℝ)) = 2 from map_ofNat _ _] at hs
  norm_num at hs ⊢
  linear_combination hs

private theorem sign_counterexample :
    RatFunc.eval (RatFunc.C (K := ℝ)) (RatFunc.X : RatFunc ℝ)⁻¹ Z ≠
      (-RatFunc.X) ^ (2 : ℤ) * Z := by
  have hT : (RatFunc.X : RatFunc ℝ) ≠ 0 := RatFunc.X_ne_zero
  have hD : (RatFunc.X : RatFunc ℝ) ^ 2 - 1 ≠ 0 := by
    simpa [D] using (RatFunc.algebraMap_ne_zero (K := ℝ) monic_D.ne_zero)
  have hZ : Z = (-1) / ((RatFunc.X : RatFunc ℝ) ^ 2 - 1) := by
    simp [Z, D]
  have hswap : RatFunc.eval (RatFunc.C (K := ℝ)) (RatFunc.X : RatFunc ℝ)⁻¹ Z =
      -((-RatFunc.X) ^ (2 : ℤ) * Z) := by
    rw [RatFunc.eval, num_Z, denom_Z, hZ]
    simp only [D, Polynomial.eval₂_neg, Polynomial.eval₂_one, Polynomial.eval₂_sub,
      Polynomial.eval₂_X_pow, zpow_natCast, even_two.neg_pow]
    have hi : (RatFunc.X : RatFunc ℝ)⁻¹ ^ 2 - 1 ≠ 0 := by
      intro h
      apply hD
      field_simp at h
      linear_combination -h
    have hd' : (1 : RatFunc ℝ) - RatFunc.X ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hD))
    field_simp [hT, hD, hi, hd'] <;> ring
  rw [hswap]
  intro h
  have hZne : Z ≠ 0 := by
    rw [hZ]
    exact div_ne_zero (by norm_num) hD
  have hh : (-RatFunc.X) ^ (2 : ℤ) * Z ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr hT)) hZne
  apply hh
  linear_combination -h / 2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297895.main) := by
  intro h
  let K := ULift (ZMod 2)
  have hh := @h K inferInstance inferInstance (Spec (CommRingCat.of (L K))) (f K) 0
    inferInstance (fSmooth K) (fProjective K) (fDimension K) Z
    (zeta_of_count K (point_count K))
  apply sign_counterexample
  simpa only [pow_zero, Real.sqrt_one, map_one, one_mul, neg_mul, euler_Z] using hh
