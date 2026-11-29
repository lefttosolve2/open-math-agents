import FormalConjectures.Millennium.BSD
import Mathlib

/-! Number-field weak BSD from cofinal comparisons of two consecutive L-values and descent quotients. Proves invariance of every local Euler factor and the full L-function along arbitrary number-field isomorphisms, hence all universe levels follow from countable models. The finite-generation rank-growth proof is due to @carterleffen, merged rational reduction R1. -/


/- Transport of the local Euler polynomial under changes of Weierstrass
model and equivalences of discretely valued fields. Board note 487074 by
@paulogeyer identifies the slope substitution for the split-node test and
Silverman, The Arithmetic of Elliptic Curves, VII.1.3(b), for the integrality
of minimal-model changes. The proof below obtains the latter from a monic
quartic for r and two monic quadratics for s and t. -/

namespace BSDLocalModelTransport

open WeierstrassCurve Polynomial

section Points
variable {F : Type*} [Field F]

private lemma origin_iff (W : WeierstrassCurve F) (C : VariableChange F) :
    ((VariableChange.mk C.u 0 C.s 0) • W).toAffine.Nonsingular 0 0 ↔ W.toAffine.Nonsingular 0 0 := by
  rw [Affine.nonsingular_zero, Affine.nonsingular_zero]
  by_cases h : W.a₃ = 0 <;>
    simp [variableChange_a₆, variableChange_a₄, variableChange_a₃, h]

/-- This change preserves nonsingularity even on a singular special fiber. -/
theorem nonsingular_coord (W : WeierstrassCurve F) (C : VariableChange F) (p : F × F) :
    (C • W).toAffine.Nonsingular p.1 p.2 ↔
      W.toAffine.Nonsingular (C.u ^ 2 * p.1 + C.r) (C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t) := by
  have h : VariableChange.mk 1 p.1 0 p.2 * C =
      VariableChange.mk C.u 0 C.s 0 *
        VariableChange.mk 1 (C.u ^ 2 * p.1 + C.r) 0 (C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t) := by
    ext <;> simp [VariableChange.mul_def] <;> ring
  rw [Affine.nonsingular_iff_variableChange, ← mul_smul, h, mul_smul, origin_iff,
    ← Affine.nonsingular_iff_variableChange]

theorem point_card_change (W : WeierstrassCurve F) (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let coord (p : F × F) : F × F :=
    (C.u ^ 2 * p.1 + C.r, C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t)
  let e : (F × F) ≃ (F × F) := {
    toFun := coord
    invFun p := ((p.1 - C.r) / C.u ^ 2, (p.2 - C.s * (p.1 - C.r) - C.t) / C.u ^ 3)
    left_inv p := by ext <;> (simp [coord] <;> field_simp <;> ring)
    right_inv p := by ext <;> simp [coord] <;> field_simp <;> ring }
  apply Nat.card_congr
  exact (C • W).toAffine.nonsingularPointEquiv.trans <|
    (e.subtypeEquiv (nonsingular_coord W C)).optionCongr.trans W.toAffine.nonsingularPointEquiv.symm

end Points

section Polynomial

variable {R : Type*} [CommRing R]

/-- The polynomial appearing in the registered split multiplicative test. -/
theorem node_formula (A : Type*) [CommRing A] :
    ∃ Q : WeierstrassCurve A → A[X], ∀ W, Q W =
      C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
        C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄) :=
  ⟨_, fun _ ↦ rfl⟩

theorem nodePolynomial_map {S : Type*} [CommRing S] (φ : R →+* S) (W : WeierstrassCurve R) :
    ((node_formula _).choose W).map φ = (node_formula _).choose (W.map φ) := by
  simp [(node_formula _).choose_spec, map_ofNat]

private lemma quad_comp (a b c u s v : R) :
    C v * (C a * X ^ 2 + C b * X - C c).comp (C u * X + C s) =
    C (v * a * u ^ 2) * X ^ 2 + C (v * (2 * a * u * s + b * u)) * X -
      C (v * (c - a * s ^ 2 - b * s)) := by
  simp only [sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp, map_mul, map_add,
    map_sub, map_pow, map_ofNat]
  ring

variable {F : Type*} [Field F]

/-- Integral polynomial identity for the split-node test, with no inverses of
2, 3, or the discriminant. The only denominator is a power of the unit scale. -/
-- uses note #487074
theorem nodePolynomial_change (W : WeierstrassCurve F) (V : VariableChange F) :
    (node_formula _).choose (V • W) =
      C ((V.u⁻¹ : Fˣ) : F) ^ 6 * ((node_formula _).choose W).comp (C (V.u : F) * X + C V.s) := by
  rw [← map_pow, (node_formula _).choose_spec, (node_formula _).choose_spec, quad_comp]
  simp only [variableChange_c₄, variableChange_a₁, variableChange_a₂, variableChange_b₂,
    variableChange_b₄, variableChange_b₆, Units.val_inv_eq_inv_val]
  congr 3
  all_goals congr 1
  all_goals field_simp <;> unfold WeierstrassCurve.c₄ <;> ring

theorem nodePolynomial_splits_iff (W : WeierstrassCurve F) (V : VariableChange F) :
    ((node_formula _).choose (V • W)).Splits ↔ ((node_formula _).choose W).Splits := by
  have fw (U : WeierstrassCurve F) (C' : VariableChange F) (h : ((node_formula _).choose U).Splits) :
      ((node_formula _).choose (C' • U)).Splits := by
    rw [nodePolynomial_change]
    refine ((Splits.C _).pow _).mul (h.comp_of_natDegree_le_one ?_)
    compute_degree
  exact ⟨fun h ↦ by simpa using fw (V • W) V⁻¹ h, fw W V⟩

end Polynomial

section Fiber
variable {F : Type*} [Field F]

open scoped Classical in
/-- The Euler polynomial read directly from a special fiber. -/
theorem fiber_formula (A : Type*) [Field A] :
    ∃ P : WeierstrassCurve A → ℤ[X], ∀ W, P W =
      let q : ℤ := Nat.card A
      let a : ℤ := q + 1 - Nat.card W.toAffine.Point
      if W.Δ ≠ 0 then 1 - C a * X + C q * X ^ 2
      else if W.c₄ ≠ 0 ∧ ((node_formula A).choose W).Splits then 1 - X
      else if W.c₄ ≠ 0 then 1 + X else 1 :=
  ⟨_, fun _ ↦ rfl⟩

theorem fiberPolynomial_change (W : WeierstrassCurve F) (V : VariableChange F) :
    (fiber_formula _).choose (V • W) = (fiber_formula _).choose W := by
  classical
  simp [(fiber_formula _).choose_spec, variableChange_Δ, variableChange_c₄, nodePolynomial_splits_iff,
    point_card_change W V]

variable {F' : Type*} [Field F']

theorem fiberPolynomial_map (W : WeierstrassCurve F) (e : F ≃+* F') :
    (fiber_formula _).choose (W.map e.toRingHom) = (fiber_formula _).choose W := by
  classical
  have hp : W.toAffine.Point ≃ (W.map e.toRingHom).toAffine.Point :=
    W.toAffine.nonsingularPointEquiv.trans <|
      ((e.toEquiv.prodCongr e.toEquiv).subtypeEquiv (fun p ↦
        (W.toAffine.map_nonsingular e.injective p.1 p.2).symm)).optionCongr.trans
          (W.map e.toRingHom).toAffine.nonsingularPointEquiv.symm
  have hsplit : ((node_formula _).choose (W.map e.toRingHom)).Splits ↔ ((node_formula _).choose W).Splits := by
    rw [← nodePolynomial_map]
    refine ⟨fun h ↦ ?_, fun h ↦ h.map _⟩
    simpa [Polynomial.map_map] using h.map e.symm.toRingHom
  rw [(fiber_formula _).choose_spec, (fiber_formula _).choose_spec]
  rw [hsplit, ← Nat.card_congr hp, ← Nat.card_congr e.toEquiv]
  simp

end Fiber

section IntegralChange

variable {F : Type*} [Field F]

/-- Subtracting the b₈ transformation from r times the b₆ transformation
gives a monic quartic for r in every characteristic. -/
theorem r_quartic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.r ^ 4 = W.b₄ * V.r ^ 2 + (2 * W.b₆ + (V.u : F) ^ 6 * (V • W).b₆) * V.r +
      (W.b₈ - (V.u : F) ^ 8 * (V • W).b₈) := by
  rw [variableChange_b₆, variableChange_b₈, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma s_quadratic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.s ^ 2 = -W.a₁ * V.s + (W.a₂ + 3 * V.r - (V.u : F) ^ 2 * (V • W).a₂) := by
  rw [variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma t_quadratic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.t ^ 2 = (-W.a₃ - V.r * W.a₁) * V.t +
      (W.a₆ + V.r * W.a₄ + V.r ^ 2 * W.a₂ + V.r ^ 3 - (V.u : F) ^ 6 * (V • W).a₆) := by
  rw [variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

variable {R : Type*} [CommRing R] [IsIntegrallyClosed R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma lift_quartic (x : K) (a b c : R) (h : x ^ 4 = algebraMap R K a * x ^ 2 +
    algebraMap R K b * x + algebraMap R K c) : ∃ y : R, algebraMap R K y = x := by
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 4 - (C a * X ^ 2 + C b * X + C c),
    monic_X_pow_sub (by compute_degree; decide), ?_⟩
  simpa using sub_eq_zero.mpr h

private lemma lift_quadratic (x : K) (a b : R) (h : x ^ 2 = algebraMap R K a * x +
    algebraMap R K b) : ∃ y : R, algebraMap R K y = x := by
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 2 - (C a * X + C b),
    monic_X_pow_sub (by compute_degree; decide), ?_⟩
  simpa using sub_eq_zero.mpr h

/-- Silverman VII.1.3(b) follows over any integrally closed domain: a change
between integral models whose scale lifts to a unit is itself integral. -/
theorem change_lifts (U W : WeierstrassCurve R) (V : VariableChange K) (u : Rˣ)
    (hu : algebraMap R K (u : R) = (V.u : K)) (hw : V • U⁄K = W⁄K) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = V := by
  obtain ⟨r, hr⟩ := lift_quartic V.r U.b₄ (2 * U.b₆ + (u : R) ^ 6 * W.b₆)
    (U.b₈ - (u : R) ^ 8 * W.b₈) (by
      have h := r_quartic (U⁄K) V
      rw [hw] at h
      simpa [baseChange, hu, map_ofNat] using h)
  obtain ⟨s, hs⟩ := lift_quadratic V.s (-U.a₁) (U.a₂ + 3 * r - (u : R) ^ 2 * W.a₂) (by
    have h := s_quadratic (U⁄K) V
    rw [hw] at h
    simpa [baseChange, hu, hr, map_ofNat] using h)
  obtain ⟨t, ht⟩ := lift_quadratic V.t (-U.a₃ - r * U.a₁)
    (U.a₆ + r * U.a₄ + r ^ 2 * U.a₂ + r ^ 3 - (u : R) ^ 6 * W.a₆) (by
      have h := t_quadratic (U⁄K) V
      rw [hw] at h
      simpa [baseChange, hu, hr] using h)
  exact ⟨⟨u, r, s, t⟩, VariableChange.ext (Units.ext hu) hr hs ht⟩

end IntegralChange

section Local

open IsLocalRing IsDedekindDomain.HeightOneSpectrum
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma val_lt_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) < 1 ↔ residue R a = 0 :=
  (valuation_lt_one_iff_mem _ _).trans (residue_eq_zero_iff a).symm

private lemma val_one_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) = 1 ↔ residue R a ≠ 0 :=
  (valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) a).ge_iff_eq.symm.trans <|
    not_lt.symm.trans (not_congr (val_lt_iff R a))

/-- This formula unfolds the registered local polynomial on its actual chosen
minimal model, including the split/nonsplit and additive branches. -/
theorem localPolynomial_eq_fiber (W : WeierstrassCurve K) :
    W.localPolynomial R = (fiber_formula _).choose ((W.minimal R).reduction R) := by
  classical
  let U := W.minimal R
  let D := U.reduction R
  have good : U.HasGoodReduction R ↔ D.Δ ≠ 0 := by
    rw [hasGoodReduction_iff, and_iff_right (inferInstance : IsMinimal R U),
      ← integralModel_Δ_eq R U, val_one_iff]
    simp [D, reduction]
  have mult : U.HasMultiplicativeReduction R ↔ D.Δ = 0 ∧ D.c₄ ≠ 0 := by
    rw [hasMultiplicativeReduction_iff, and_iff_right (inferInstance : IsMinimal R U), ← integralModel_Δ_eq R U,
      ← integralModel_c₄_eq R U, val_lt_iff, val_one_iff]
    simp [D, reduction]
  have split : U.HasSplitMultiplicativeReduction R ↔
      (D.Δ = 0 ∧ D.c₄ ≠ 0) ∧ ((node_formula _).choose D).Splits := by
    rw [hasSplitMultiplicativeReduction_iff]
    constructor
    · rintro ⟨hm, hs⟩
      refine ⟨mult.mp hm, ?_⟩
      rw [show D = (U.integralModel R).map (residue R) by rfl, ← nodePolynomial_map, (node_formula _).choose_spec]
      exact hs
    · rintro ⟨hm, hs⟩
      refine ⟨mult.mpr hm, ?_⟩
      rw [show D = (U.integralModel R).map (residue R) by rfl, ← nodePolynomial_map, (node_formula _).choose_spec] at hs
      exact hs
  rw [(fiber_formula _).choose_spec]
  unfold localPolynomial
  change (if U.HasGoodReduction R then _ else if U.HasSplitMultiplicativeReduction R then _
    else if U.HasMultiplicativeReduction R then _ else _) = _
  rw [good, split, mult]
  by_cases h : D.Δ = 0 <;> simp [h, D, U] at *

/-- An integral variable change descends to the special fibers of minimal models. -/
theorem reduction_change {U V : WeierstrassCurve K} [IsMinimal R U] [IsMinimal R V]
    (C' : VariableChange R) (h : C'.map (algebraMap R K) • U = V) :
    V.reduction R = C'.map (residue R) • U.reduction R := by
  have hi : C' • U.integralModel R = V.integralModel R := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    change (C' • U.integralModel R).map (algebraMap R K) = (V.integralModel R).map (algebraMap R K)
    rw [← map_variableChange]
    change C'.map (algebraMap R K) • ((U.integralModel R)⁄K) = (V.integralModel R)⁄K
    rwa [baseChange_integralModel_eq, baseChange_integralModel_eq]
  rw [reduction, reduction, map_variableChange, hi]

/-- Equality of the registered local polynomials when an integral unit-scale
change joins their chosen minimal representatives. -/
theorem localPolynomial_eq_of_integral_change (W V : WeierstrassCurve K)
    (C' : VariableChange R) (h : C'.map (algebraMap R K) • W.minimal R = V.minimal R) :
    W.localPolynomial R = V.localPolynomial R := by
  rw [localPolynomial_eq_fiber, localPolynomial_eq_fiber, reduction_change R C' h,
    fiberPolynomial_change]

private lemma val_le_minimal (U : WeierstrassCurve K) [IsMinimal R U]
    (J : VariableChange K) [IsIntegral R (J • U)] :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (J • U).Δ ≤
      valuation K (IsDiscreteValuationRing.maximalIdeal R) U.Δ := by
  have hm := IsMinimal.val_Δ_maximal (R := R) (W := U)
  have hle : valuation_Δ_aux R (J • U) ≤ valuation_Δ_aux R ((1 : VariableChange K) • U) :=
    le_of_not_gt (fun h ↦ (maximalFor_iff_forall_gt.mp hm).2 h inferInstance)
  rw [one_smul] at hle
  change (valuation_Δ_aux R (J • U)).val ≤ (valuation_Δ_aux R U).val at hle
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using hle

private lemma unit_lifts (u : Kˣ)
    (h : valuation K (IsDiscreteValuationRing.maximalIdeal R) (u : K) = 1) :
    ∃ w : Rˣ, Units.map (algebraMap R K).toMonoidHom w = u := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have lift (x : Kˣ) (hv : v (x : K) = 1) (hint : IsLocalization.IsInteger R (x : K)) :
      ∃ w : Rˣ, Units.map (algebraMap R K).toMonoidHom w = x := by
    obtain ⟨a, ha⟩ := hint
    rw [← ha] at hv
    have hau : IsUnit a := notMem_maximalIdeal.mp
      ((valuation_eq_one_iff_notMem (IsDiscreteValuationRing.maximalIdeal R)).mp hv)
    exact ⟨hau.unit, Units.ext (by simpa using ha)⟩
  rcases ValuationRing.isInteger_or_isInteger R (u : K) with hu | hu
  · exact lift u h hu
  · have hinv : v ((u⁻¹ : Kˣ) : K) = 1 := by simpa [v, Units.val_inv_eq_inv_val] using h
    obtain ⟨w, hw⟩ := lift u⁻¹ hinv (by simpa [Units.val_inv_eq_inv_val] using hu)
    exact ⟨w⁻¹, by rw [map_inv, hw, inv_inv]⟩

/-- A change between two minimal models of an elliptic curve is integral,
including when the residue characteristic is two or three. -/
theorem minimal_change_lifts {U W : WeierstrassCurve K} [U.IsElliptic] [IsMinimal R U]
    [IsMinimal R W] (J : VariableChange K) (hJ : J • U = W) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = J := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hJi : J⁻¹ • W = U := by rw [← hJ, inv_smul_smul]
  let : IsIntegral R (J • U) := hJ ▸ inferInstance
  let : IsIntegral R (J⁻¹ • W) := hJi ▸ inferInstance
  have hD : v (J • U).Δ = v U.Δ := le_antisymm (val_le_minimal R U J)
    (by simpa only [hJi, hJ] using val_le_minimal R W J⁻¹)
  rw [variableChange_Δ, map_mul, map_pow] at hD
  have hne : v U.Δ ≠ 0 := (map_ne_zero v).mpr U.isUnit_Δ.ne_zero
  have hp : v ((J.u⁻¹ : Kˣ) : K) ^ 12 = 1 := mul_right_cancel₀ hne (by simpa using hD)
  have hu := (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
  obtain ⟨u, hu'⟩ := unit_lifts R J.u (by simpa [Units.val_inv_eq_inv_val] using hu)
  apply change_lifts (U.integralModel R) (W.integralModel R) J u (congrArg Units.val hu')
  simpa only [baseChange_integralModel_eq] using hJ

/-- The registered local polynomial at a DVR is invariant under arbitrary
changes of variables over its fraction field. -/
theorem localPolynomial_change (W : WeierstrassCurve K) [W.IsElliptic] (J : VariableChange K) :
    (J • W).localPolynomial R = W.localPolynomial R := by
  let D := ((J • W).exists_isMinimal R).choose * J * (W.exists_isMinimal R).choose⁻¹
  have hD : D • W.minimal R = (J • W).minimal R := by simp [D, minimal, mul_smul]
  let : (W.minimal R).IsElliptic := by unfold minimal; infer_instance
  obtain ⟨C', hC'⟩ := minimal_change_lifts R D hD
  exact (localPolynomial_eq_of_integral_change R W (J • W) C' (by rw [hC', hD])).symm

end Local

section Transport

open IsLocalRing IsDedekindDomain.HeightOneSpectrum
variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  {K L : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra S L] [IsFractionRing S L]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]
  [IsFractionRing R K] [IsFractionRing S L] in
private lemma map_base (r : R ≃+* S) (e : K ≃+* L)
    (hι : ∀ x : R, e (algebraMap R K x) = algebraMap S L (r x)) (M : WeierstrassCurve R) :
    (M⁄K).map e.toRingHom = (M.map r.toRingHom)⁄L := by
  ext <;> simp [baseChange, hι]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]
  [IsFractionRing R K] [IsFractionRing S L] in
private lemma integral_map (r : R ≃+* S) (e : K ≃+* L)
    (hι : ∀ x : R, e (algebraMap R K x) = algebraMap S L (r x))
    (W : WeierstrassCurve K) [IsIntegral R W] : IsIntegral S (W.map e.toRingHom) := by
  refine ⟨(W.integralModel R).map r.toRingHom, ?_⟩
  rw [← map_base r e hι, baseChange_integralModel_eq]

/-- A compatible equivalence of discretely valued fraction fields preserves
minimality of each particular model. -/
theorem minimal_map (r : R ≃+* S) (e : K ≃+* L)
    (hι : ∀ x : R, e (algebraMap R K x) = algebraMap S L (r x))
    (hv : ∀ x : K, valuation L (IsDiscreteValuationRing.maximalIdeal S) (e x) =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) x)
    (W : WeierstrassCurve K) [IsMinimal R W] : IsMinimal S (W.map e.toRingHom) := by
  let : IsIntegral S (W.map e.toRingHom) := integral_map r e hι W
  refine ⟨maximalFor_iff_forall_gt.mpr ⟨by simpa using (inferInstance : IsIntegral S (W.map e.toRingHom)),
    fun {J} hgt hJI ↦ ?_⟩⟩
  let V := J.map e.symm.toRingHom
  have hmap : (V • W).map e.toRingHom = J • W.map e.toRingHom := by
    rw [← map_variableChange]
    simp [V, VariableChange.map_map, VariableChange.map_id]
  have hι' (x : S) : e.symm (algebraMap S L x) = algebraMap R K (r.symm x) := by
    apply e.injective
    simp [hι]
  have hb := integral_map r.symm e.symm hι' (J • W.map e.toRingHom)
  rw [← hmap, WeierstrassCurve.map_map] at hb
  have : IsIntegral R (V • W) := by simpa [WeierstrassCurve.map_id] using hb
  have hle := val_le_minimal R W V
  rw [one_smul] at hgt
  change (valuation_Δ_aux S (W.map e.toRingHom)).val <
    (valuation_Δ_aux S (J • W.map e.toRingHom)).val at hgt
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral, ← hmap,
    map_Δ, map_Δ] at hgt
  exact (not_lt_of_ge hle) (by simpa only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hv] using hgt)

private lemma reduction_map (r : R ≃+* S) (e : K ≃+* L)
    (hι : ∀ x : R, e (algebraMap R K x) = algebraMap S L (r x))
    (U : WeierstrassCurve K) [IsMinimal R U] [IsMinimal S (U.map e.toRingHom)] :
    (U.map e.toRingHom).reduction S =
      (U.reduction R).map (ResidueField.mapEquiv r).toRingHom := by
  have hi : (U.map e.toRingHom).integralModel S = (U.integralModel R).map r.toRingHom := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective S L)
    change ((U.map e.toRingHom).integralModel S)⁄L = _
    rw [baseChange_integralModel_eq]
    change U.map e.toRingHom = ((U.integralModel R).map r.toRingHom)⁄L
    rw [← map_base r e hι, baseChange_integralModel_eq]
  unfold reduction
  rw [hi, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  rfl

private lemma localPolynomial_of_minimal (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (U : WeierstrassCurve K) [U.IsElliptic] [IsMinimal R U] :
    U.localPolynomial R = (fiber_formula _).choose (U.reduction R) := by
  let J := (U.exists_isMinimal R).choose
  have hJ : J • U = U.minimal R := rfl
  obtain ⟨C', hC'⟩ := minimal_change_lifts R J hJ
  rw [localPolynomial_eq_fiber, reduction_change R C' (by rw [hC', hJ]), fiberPolynomial_change]

/-- The registered local Euler polynomial transports through a commuting
equivalence of DVRs and their fraction fields preserving the normalized valuation. -/
theorem localPolynomial_map (r : R ≃+* S) (e : K ≃+* L)
    (hι : ∀ x : R, e (algebraMap R K x) = algebraMap S L (r x))
    (hv : ∀ x : K, valuation L (IsDiscreteValuationRing.maximalIdeal S) (e x) =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) x)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.map e.toRingHom).localPolynomial S = W.localPolynomial R := by
  let U := W.minimal R
  let : U.IsElliptic := by dsimp [U, minimal]; infer_instance
  let : IsMinimal S (U.map e.toRingHom) := minimal_map r e hι hv U
  have hc : (U.map e.toRingHom).localPolynomial S = (W.map e.toRingHom).localPolynomial S := by
    change (((W.exists_isMinimal R).choose • W).map e.toRingHom).localPolynomial S = _
    rw [← map_variableChange, localPolynomial_change]
  rw [← hc, localPolynomial_of_minimal S, reduction_map r e hι, fiberPolynomial_map,
    localPolynomial_eq_fiber]

end Transport

end BSDLocalModelTransport

/- Prime ideals, their exact adic valuations, and the Euler product are
invariant under number-field isomorphisms, in independent universes. -/

namespace BSDPrimeTransport

open IsDedekindDomain NumberField
open scoped WithZero NNReal

variable {R S : Type*} [CommRing R] [CommRing S]

theorem prime_map (e : R ≃+* S) (p : HeightOneSpectrum R) :
    (HeightOneSpectrum.equivOfRingEquiv e p).asIdeal = p.asIdeal.map e := by
  exact Ideal.comap_symm e

variable [IsDedekindDomain R] [IsDedekindDomain S]

theorem intValuation_map (e : R ≃+* S) (p : HeightOneSpectrum R) (x : R) :
    (HeightOneSpectrum.equivOfRingEquiv e p).intValuation (e x) = p.intValuation x := by
  by_cases hx : x = 0
  · simp [hx]
  have hex : e x ≠ 0 := by simpa using hx
  rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hex,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hx]
  congr 3
  have hspan : Ideal.span ({e x} : Set S) = (Ideal.span {x} : Ideal R).map e := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [prime_map, hspan]
  let m : Ideal R ≃* Ideal S :=
    { e.idealComapOrderIso.symm.toEquiv with map_mul' := fun I J ↦ Ideal.map_mul e I J }
  exact multiplicity_map_eq m

theorem fraction_valuation_map {F F' : Type*} [Field F] [Field F'] [Algebra R F]
    [Algebra S F'] [IsFractionRing R F] [IsFractionRing S F'] (eR : R ≃+* S) (eF : F ≃+* F')
    (comm : ∀ x : R, eF (algebraMap R F x) = algebraMap S F' (eR x)) (p : HeightOneSpectrum R)
    (x : F) : (HeightOneSpectrum.equivOfRingEquiv eR p).valuation F' (eF x) = p.valuation F x := by
  obtain ⟨a, b, _, h⟩ := IsFractionRing.div_surjective R x
  rw [← h]
  simp only [map_div₀, comm, HeightOneSpectrum.valuation_of_algebraMap, intValuation_map]

theorem dvr_valuation_map {D D' F F' : Type*} [CommRing D] [CommRing D'] [IsDomain D]
    [IsDomain D'] [IsDiscreteValuationRing D] [IsDiscreteValuationRing D'] [Field F] [Field F']
    [Algebra D F] [Algebra D' F'] [IsFractionRing D F] [IsFractionRing D' F']
    (eD : D ≃+* D') (eF : F ≃+* F')
    (comm : ∀ x : D, eF (algebraMap D F x) = algebraMap D' F' (eD x)) (x : F) :
    (IsDiscreteValuationRing.maximalIdeal D').valuation F' (eF x) =
      (IsDiscreteValuationRing.maximalIdeal D).valuation F x := by
  have hi : HeightOneSpectrum.equivOfRingEquiv eD (IsDiscreteValuationRing.maximalIdeal D) =
      IsDiscreteValuationRing.maximalIdeal D' := by
    apply HeightOneSpectrum.ext
    rw [prime_map]
    exact IsLocalRing.map_ringEquiv_maximalIdeal eD
  rw [← hi]
  exact fraction_valuation_map eD eF comm _ x

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]

theorem valuation_map (e : K ≃+* L) (p : HeightOneSpectrum (𝓞 K)) (x : K) :
    (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) p).valuation L (e x) = p.valuation K x := by
  obtain ⟨a, b, _, h⟩ := IsFractionRing.div_surjective (𝓞 K) x
  rw [← h]
  simp only [map_div₀]
  have hsub (y : 𝓞 K) :
      (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) p).valuation L (e (algebraMap (𝓞 K) K y)) =
        p.valuation K (algebraMap (𝓞 K) K y) := by
    change (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) p).valuation L
      (algebraMap (𝓞 L) L (RingOfIntegers.mapRingEquiv e y)) = _
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap]
    exact intValuation_map _ p y
  rw [hsub, hsub]

/-- An isomorphism preserving the valuation is uniformly continuous for the
intrinsic uniform structures, even if the rings belong to different universes. -/
theorem uniform_of_valuations {F F' Γ : Type*} [Field F] [Field F']
    [LinearOrderedCommGroupWithZero Γ] [Valued F Γ] [Valued F' Γ]
    (e : F ≃+* F') (he : ∀ x : F,
      (Valued.v : Valuation F' Γ) (e x) = (Valued.v : Valuation F Γ) x) :
    UniformContinuous e := by
  apply uniformContinuous_of_continuousAt_zero e
  simp_rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero F Γ).tendsto_iff
    (Valued.hasBasis_nhds_zero F' Γ), true_and, forall_const]
  intro γ
  let v := (Valued.v : Valuation F Γ)
  let w := (Valued.v : Valuation F' Γ)
  obtain ⟨y, hy⟩ : ∃ y : F', w.restrict y = γ.val :=
    MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective (.ofClass w) γ.val
  have hy0 : y ≠ 0 := by
    intro h
    exact γ.ne_zero (by simpa [h] using hy.symm)
  have hunit : v.restrict (e.symm y) ≠ 0 := by simpa using hy0
  refine ⟨Units.mk0 _ hunit, ?_⟩
  intro x hx
  change v.restrict x < v.restrict (e.symm y) at hx
  change w.restrict (e x) < γ.val
  rw [← hy, Valuation.restrict_lt_iff]
  have key := he (e.symm y)
  rw [e.apply_symm_apply] at key
  rw [he, key]
  exact v.restrict_lt_iff.mp hx

theorem absNorm_map (e : K ≃+* L) (p : HeightOneSpectrum (𝓞 K)) :
    (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) p).asIdeal.absNorm = p.asIdeal.absNorm := by
  change Nat.card (𝓞 L ⧸ (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) p).asIdeal) = Nat.card (𝓞 K ⧸ p.asIdeal)
  symm
  apply Nat.card_congr
  exact (Ideal.quotientEquiv p.asIdeal (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) p).asIdeal (RingOfIntegers.mapRingEquiv e)
    (prime_map _ _)).toEquiv

private theorem powerBase {a b : ℝ≥0} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a = b) :
    WithZeroMulInt.toNNReal ha = WithZeroMulInt.toNNReal hb := by
  subst b
  rfl

theorem absValue_map (e : K ≃+* L) (p : HeightOneSpectrum (𝓞 K)) (x : K) :
    HeightOneSpectrum.adicAbv L (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) p) (e x) = HeightOneSpectrum.adicAbv K p x := by
  simp only [HeightOneSpectrum.adicAbv_def, valuation_map]
  rw [powerBase (HeightOneSpectrum.absNorm_ne_zero (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) p))
    (HeightOneSpectrum.absNorm_ne_zero p) (by exact_mod_cast absNorm_map e p)]


/-- The completed fraction field and its integer ring transport together, with
both squares of scalar inclusions commuting. -/
theorem places_equivalent (e : K ≃+* L) (p : HeightOneSpectrum (𝓞 K)) :
    let q := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) p
    ∃ (f : p.adicCompletion K ≃+* q.adicCompletion L)
      (r : p.adicCompletionIntegers K ≃+* q.adicCompletionIntegers L),
      (∀ x : K, f (algebraMap K _ x) = algebraMap L _ (e x)) ∧
      (∀ x : p.adicCompletionIntegers K, f (algebraMap _ _ x) = algebraMap _ _ (r x)) := by
  let q := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) p
  let v := p.valuation K
  let w := q.valuation L
  let E := WithVal.congr v w e
  have hval (x : WithVal v) :
      (Valued.v : Valuation (WithVal w) ℤᵐ⁰) (E x) = (Valued.v : Valuation (WithVal v) ℤᵐ⁰) x :=
    valuation_map e p x.ofVal
  have hi (x : WithVal w) :
      (Valued.v : Valuation (WithVal v) ℤᵐ⁰) (E.symm x) = (Valued.v : Valuation (WithVal w) ℤᵐ⁰) x := by
    simpa using (hval (E.symm x)).symm
  let f := ((HeightOneSpectrum.adicCompletion.equiv K p).trans
    (UniformSpace.Completion.mapRingEquiv E (uniform_of_valuations E hval).continuous
      (uniform_of_valuations E.symm hi).continuous)).trans (HeightOneSpectrum.adicCompletion.equiv L q).symm
  have hf (x : K) : f (algebraMap K (p.adicCompletion K) x) = algebraMap L (q.adicCompletion L) (e x) := by
    apply HeightOneSpectrum.adicCompletion.ext
    change UniformSpace.Completion.map E ((WithVal.toVal v x : WithVal v) : v.Completion) = _
    rw [UniformSpace.Completion.map_coe (uniform_of_valuations E hval)]
    rfl
  have hfc : Continuous f := (HeightOneSpectrum.adicCompletion.continuous_ofCompletion L q).comp
    (UniformSpace.Completion.continuous_map.comp (HeightOneSpectrum.adicCompletion.continuous_toCompletion K p))
  have hnorm (x : p.adicCompletion K) : ‖f x‖ = ‖x‖ := by
    refine (HeightOneSpectrum.denseRange_algebraMap K p).induction_on x ?_ ?_
    · exact isClosed_eq (continuous_norm.comp hfc) continuous_norm
    · intro y
      rw [hf]
      exact (FinitePlace.norm_embedding q (e y)).trans
        ((absValue_map e p y).trans (FinitePlace.norm_embedding p y).symm)
  have hv (x : p.adicCompletion K) :
      (Valued.v : Valuation (q.adicCompletion L) ℤᵐ⁰) (f x) =
        (Valued.v : Valuation (p.adicCompletion K) ℤᵐ⁰) x := by
    have h := hnorm x
    simp only [FinitePlace.norm_def] at h
    rw [powerBase (HeightOneSpectrum.absNorm_ne_zero q) (HeightOneSpectrum.absNorm_ne_zero p)
      (by exact_mod_cast absNorm_map e p)] at h
    exact (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal p)).injective
      (NNReal.coe_injective h)
  have hm (x : p.adicCompletion K) : f x ∈ q.adicCompletionIntegers L ↔ x ∈ p.adicCompletionIntegers K := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, HeightOneSpectrum.mem_adicCompletionIntegers, hv]
  let r : p.adicCompletionIntegers K ≃+* q.adicCompletionIntegers L :=
    { toFun := fun x ↦ ⟨f x.val, (hm _).mpr x.property⟩
      invFun := fun x ↦ ⟨f.symm x.val, (hm _).mp (by simp)⟩
      left_inv := fun x ↦ Subtype.ext (f.left_inv x.val)
      right_inv := fun x ↦ Subtype.ext (f.right_inv x.val)
      map_add' := fun x y ↦ Subtype.ext (map_add _ _ _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ _ _) }
  exact ⟨f, r, hf, fun _ ↦ rfl⟩

theorem eulerProduct_equiv {ι κ : Type*} (b : ι ≃ κ) (f : ι → ArithmeticFunction ℤ)
    (g : κ → ArithmeticFunction ℤ) (h : ∀ i, f i = g (b i)) :
    ArithmeticFunction.eulerProduct f = ArithmeticFunction.eulerProduct g := by
  let : UniformSpace ℤ := ⊥
  let : UniformSpace (ArithmeticFunction ℤ) :=
    .comap ((↑) : ArithmeticFunction ℤ → (ℕ → ℤ)) inferInstance
  unfold ArithmeticFunction.eulerProduct
  simpa only [← funext h] using b.tprod_eq g

end BSDPrimeTransport

/- The algebraic point-group equivalence adapts @mnewlin's checked board
note 487856. The local Euler-factor calculation credits @paulogeyer 487074. -/
namespace BSDUniverseDescent

open WeierstrassCurve IsDedekindDomain NumberField

theorem LFunction_map {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
    (e : K ≃+* L) (E : WeierstrassCurve K) [E.IsElliptic] :
    E.LFunction = (E.map e.toRingHom).LFunction := by
  apply BSDPrimeTransport.eulerProduct_equiv
    (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e))
  intro p
  let q := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) p
  obtain ⟨eF, eR, hF, comm⟩ := BSDPrimeTransport.places_equivalent e p
  let : (E.baseChange (p.adicCompletion K)).IsElliptic := by
    unfold WeierstrassCurve.baseChange
    infer_instance
  have h := BSDLocalModelTransport.localPolynomial_map eR eF comm
    (BSDPrimeTransport.dvr_valuation_map eR eF comm) (E.baseChange (p.adicCompletion K))
  have hmap : (E.baseChange (p.adicCompletion K)).map eF.toRingHom =
      (E.map e.toRingHom).baseChange (q.adicCompletion L) := by
    unfold WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    exact congrArg (fun a ↦ E.map a) (RingHom.ext hF)
  rw [hmap] at h
  have hcard := Nat.card_congr (IsLocalRing.ResidueField.mapEquiv eR).toEquiv
  change (E.baseChange (p.adicCompletion K)).localEulerFactor (p.adicCompletionIntegers K) =
    ((E.map e.toRingHom).baseChange (q.adicCompletion L)).localEulerFactor (q.adicCompletionIntegers L)
  simp only [WeierstrassCurve.localEulerFactor, WeierstrassCurve.localPowerSeries, ← h, hcard]
  rfl

-- uses note #487856
theorem finrank_eq {R K L : Type*} [CommRing R] [Field K] [Field L] [DecidableEq K]
    [DecidableEq L] [Algebra R K] [Algebra R L] (E : WeierstrassCurve.Affine R) (a : K ≃ₐ[R] L) :
    Module.finrank ℤ (E.baseChange K).toAffine.Point = Module.finrank ℤ (E.baseChange L).toAffine.Point := by
  let u : (E.baseChange K).toAffine.Point ≃+ (E.baseChange L).toAffine.Point :=
    { toFun := Affine.Point.map a.toAlgHom
      invFun := Affine.Point.map a.symm.toAlgHom
      left_inv := by
        intro P
        rw [Affine.Point.map_map]
        have h : a.symm.toAlgHom.comp a.toAlgHom = AlgHom.id R K := by ext; simp
        rw [h]
        cases P <;> rfl
      right_inv := by
        intro P
        rw [Affine.Point.map_map]
        have h : a.toAlgHom.comp a.symm.toAlgHom = AlgHom.id R L := by ext; simp
        rw [h]
        cases P <;> rfl
      map_add' := (Affine.Point.map a.toAlgHom).map_add }
  exact u.toIntLinearEquiv.finrank_eq

theorem point_rank {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    (e : K ≃+* L) (E : WeierstrassCurve.Affine K) :
    Module.finrank ℤ E.Point = Module.finrank ℤ (E.map e.toRingHom).toAffine.Point := by
  let : Algebra K L := e.toRingHom.toAlgebra
  let a : K ≃ₐ[K] L := { e with commutes' := fun _ ↦ rfl }
  have h := finrank_eq E a
  change Module.finrank ℤ (E.map (RingHom.id K)).toAffine.Point =
    Module.finrank ℤ (E.map e.toRingHom).toAffine.Point at h
  have hself : (E.map (RingHom.id K)).toAffine = E := by ext <;> rfl
  rwa [hself] at h

theorem exists_small_field (K : Type*) [Field K] [NumberField K] :
    ∃ (S : Type) (_ : Field S) (_ : NumberField S), Nonempty (K ≃+* S) := by
  let : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  let : Small.{0} K := Countable.toSmall K
  let q := (equivShrink.{0} K).symm
  let : Field (Shrink.{0} K) := q.field
  let e : K ≃+* Shrink.{0} K := (Equiv.ringEquiv q).symm
  let : CharZero (Shrink.{0} K) := charZero_of_injective_ringHom (f := e.toRingHom) e.injective
  let : NumberField (Shrink.{0} K) :=
    { to_finiteDimensional := Module.Finite.equiv e.toRatAlgEquiv.toLinearEquiv }
  exact ⟨_, inferInstance, inferInstance, ⟨e⟩⟩

theorem all_universes (h : ∀ (S : Type) [Field S] [NumberField S] [DecidableEq S]
    (F : WeierstrassCurve.Affine S) [F.IsElliptic], Affine.NumberField.WeakBSD F)
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] : Affine.NumberField.WeakBSD E := by
  classical
  obtain ⟨S, _, _, ⟨e⟩⟩ := exists_small_field K
  obtain ⟨f, hf, ho⟩ := h S (E.map e.toRingHom)
  refine ⟨f, ⟨hf.1, fun z hz ↦ ?_⟩, ?_⟩
  · rw [hf.2 z hz]
    simp only [WeierstrassCurve.LSeries, LFunction_map e E]
  · rw [point_rank e E]
    exact ho

end BSDUniverseDescent

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2

open Filter Set
open scoped Topology

/-- Mordell–Weil for the rational points over each small number field. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.Finite ℤ E.Point

/-- Existence of a meromorphic continuation of the registered Hasse–Weil L-series. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Compare values of each continuation at consecutive dyadic distances from
the center with the size ratio of the corresponding weak descent quotients.
The comparison is required at arbitrarily large indices. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    let D (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let z (n : ℕ) : ℂ := 1 + (2 : ℂ)⁻¹ ^ n
    ∃ᶠ n in atTop, ((D (n+1) : ℝ) / (D n : ℝ)) * (‖L (z (n+1))‖ / ‖L (z n)‖) ∈
      Icc (3/4 : ℝ) (3/2)

/-- `2ⁿ⁺¹ A ≤ 2ⁿ A`, for any base `m`. -/
lemma range_nsmul_pow_succ_le {A : Type*} [AddCommGroup A] (m n : ℕ) :
    (nsmulAddMonoidHom (α := A) (m ^ (n + 1))).range ≤
      (nsmulAddMonoidHom (α := A) (m ^ n)).range := by
  rintro x ⟨y, rfl⟩
  refine ⟨m • y, ?_⟩
  show m ^ n • m • y = m ^ (n + 1) • y
  rw [pow_succ, mul_smul]

/-- `[A : m A] = [A_tors : m A ∩ A_tors] * m ^ rank A` for a finitely generated abelian group. -/
lemma index_range_nsmul_eq {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] (m : ℕ) :
    (nsmulAddMonoidHom (α := A) m).range.index =
      (nsmulAddMonoidHom (α := A) m).range.relIndex (Submodule.torsion ℤ A).toAddSubgroup *
        m ^ Module.finrank ℤ A := by
  set T := Submodule.torsion ℤ A with hT
  have hr : Module.finrank ℤ (A ⧸ T) = Module.finrank ℤ A :=
    finrank_quotient_eq_of_le_torsion (le_refl T)
  have hsurj : Function.Surjective T.mkQ := T.mkQ_surjective
  set H := (nsmulAddMonoidHom (α := A) m).range with hH
  set f : A →+ A ⧸ T := T.mkQ.toAddMonoidHom with hf
  have hmap : H.map f = (nsmulAddMonoidHom (α := A ⧸ T) m).range := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨f z, (map_nsmul f m z).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := hsurj y
      exact ⟨m • z, ⟨z, rfl⟩, map_nsmul f m z⟩
  have hfree : (H.map f).index = m ^ Module.finrank ℤ A := by
    rw [hmap, AddSubgroup.index_range_nsmul (A ⧸ T) m, hr]
  have hker : f.ker = T.toAddSubgroup := by
    ext x
    simp [hf, AddMonoidHom.mem_ker]
  have hrange : f.range = ⊤ := AddMonoidHom.range_eq_top.mpr hsurj
  have h1 : (H.map f).index = (H ⊔ f.ker).index := by
    rw [AddSubgroup.index_map, hrange, AddSubgroup.index_top, mul_one]
  have h2 : H.relIndex (H ⊔ f.ker) * (H ⊔ f.ker).index = H.index :=
    AddSubgroup.relIndex_mul_index le_sup_left
  have h3 : H.relIndex (H ⊔ f.ker) = H.relIndex f.ker := by
    rw [sup_comm]
    exact AddSubgroup.relIndex_sup_right (K := H) (H := f.ker)
  rw [← h2, h3, ← h1, hfree, hker]

/-- The torsion index is nonzero and bounded by the order of the torsion subgroup. -/
lemma relIndex_torsion_bound {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    (H : AddSubgroup A) :
    H.relIndex (Submodule.torsion ℤ A).toAddSubgroup ≠ 0 ∧
      H.relIndex (Submodule.torsion ℤ A).toAddSubgroup ≤
        Nat.card (Submodule.torsion ℤ A).toAddSubgroup := by
  have hfin0 : Finite (Submodule.torsion ℤ A) :=
    Module.finite_of_fg_torsion _ (Submodule.torsion_isTorsion)
  have hfin : Finite (Submodule.torsion ℤ A).toAddSubgroup := hfin0
  have hdvd : H.relIndex (Submodule.torsion ℤ A).toAddSubgroup ∣
      Nat.card (Submodule.torsion ℤ A).toAddSubgroup := AddSubgroup.relIndex_dvd_card _ _
  have hpos : 0 < Nat.card (Submodule.torsion ℤ A).toAddSubgroup := Nat.card_pos
  refine ⟨?_, Nat.le_of_dvd hpos hdvd⟩
  intro h0
  rw [h0, zero_dvd_iff] at hdvd
  exact hpos.ne' hdvd

/-- A bounded monotone sequence of natural numbers is eventually constant. -/
lemma eventually_const_of_monotone_of_le (τ : ℕ → ℕ) (hmono : Monotone τ) (B : ℕ)
    (hB : ∀ n, τ n ≤ B) : ∃ N, ∀ n, N ≤ n → τ n = τ N := by
  have hbdd : BddAbove (Set.range τ) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hB n
  obtain ⟨N, hN⟩ := Nat.sSup_mem (Set.range_nonempty τ) hbdd
  refine ⟨N, fun n hn ↦ le_antisymm ?_ (hmono hn)⟩
  have hle : τ n ≤ sSup (Set.range τ) := le_csSup hbdd ⟨n, rfl⟩
  exact hle.trans (le_of_eq hN.symm)

/-- **Descent growth for finitely generated abelian groups** (no arithmetic input):
`#(A / 2ⁿ⁺¹ A) = 2 ^ rank A * #(A / 2ⁿ A)` for all sufficiently large `n`. -/
theorem card_quotient_range_nsmul_pow_succ {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] :
    ∃ N, ∀ n, N ≤ n →
      Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ (n + 1)) : A →+ A).range) =
        2 ^ Module.finrank ℤ A * Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) := by
  obtain ⟨N, hN⟩ := eventually_const_of_monotone_of_le
    (fun n ↦ (nsmulAddMonoidHom (α := A) (2 ^ n)).range.relIndex
      (Submodule.torsion ℤ A).toAddSubgroup)
    (monotone_nat_of_le_succ fun n ↦ Nat.le_of_dvd
      (Nat.pos_of_ne_zero (relIndex_torsion_bound _).1)
      (AddSubgroup.relIndex_dvd_of_le_left _ (range_nsmul_pow_succ_le 2 n)))
    (Nat.card (Submodule.torsion ℤ A).toAddSubgroup) (fun n ↦ (relIndex_torsion_bound _).2)
  refine ⟨N, fun n hn ↦ ?_⟩
  have e1 := index_range_nsmul_eq (A := A) (2 ^ (n + 1))
  have e2 := index_range_nsmul_eq (A := A) (2 ^ n)
  rw [hN (n + 1) (by omega)] at e1
  rw [hN n hn] at e2
  show (nsmulAddMonoidHom (α := A) (2 ^ (n + 1))).range.index =
    2 ^ Module.finrank ℤ A * (nsmulAddMonoidHom (α := A) (2 ^ n)).range.index
  rw [e1, e2]
  ring


private theorem sample_tendsto : Tendsto (fun n : ℕ ↦ 1 + (2 : ℂ)⁻¹ ^ n) atTop (𝓝[≠] (1 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun n : ℕ ↦ (2 : ℂ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
    change Tendsto (fun n : ℕ ↦ 1 + (2 : ℂ)⁻¹ ^ n) atTop (𝓝 1)
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add h
  · exact Eventually.of_forall fun n ↦ by simp

/-- For a germ of order m, the ratio of the norms of successive dyadic
samples tends to 2^(-m), including when the germ has a pole. -/
theorem tendsto_ratio {f : ℂ → ℂ} (hf : MeromorphicAt f 1) {m : ℤ}
    (hm : meromorphicOrderAt f 1 = m) :
    Tendsto (fun n ↦ ‖f (1 + (2 : ℂ)⁻¹ ^ (n+1))‖ / ‖f (1 + (2 : ℂ)⁻¹ ^ n)‖)
      atTop (𝓝 ((2 : ℝ)⁻¹ ^ m)) := by
  let sample (n : ℕ) : ℂ := 1 + (2 : ℂ)⁻¹ ^ n
  obtain ⟨g, hg, hne, he⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hm
  have ht := sample_tendsto
  have ht' := ht.comp (tendsto_add_atTop_nat 1)
  have hg₀ : Tendsto (fun n ↦ ‖g (sample n)‖) atTop (𝓝 ‖g 1‖) :=
    (hg.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)).norm
  have hg₁ : Tendsto (fun n ↦ ‖g (sample (n+1))‖) atTop (𝓝 ‖g 1‖) :=
    hg₀.comp (tendsto_add_atTop_nat 1)
  have hr := (hg₁.div hg₀ (norm_ne_zero_iff.mpr hne)).const_mul ((2 : ℝ)⁻¹ ^ m)
  rw [div_self (norm_ne_zero_iff.mpr hne), mul_one] at hr
  apply hr.congr'
  filter_upwards [ht.eventually he, ht'.eventually he] with n hn hn₁
  change f (sample n) = (sample n - 1) ^ m • g (sample n) at hn
  change f (sample (n + 1)) = (sample (n+1) - 1) ^ m • g (sample (n+1)) at hn₁
  change (2 : ℝ)⁻¹ ^ m * (‖g (sample (n+1))‖ / ‖g (sample n)‖) =
    ‖f (sample (n+1))‖ / ‖f (sample n)‖
  rw [hn₁, hn]
  have hdist (i : ℕ) : ‖sample i - 1‖ = (2 : ℝ)⁻¹ ^ i := by
    simp [sample]
  simp only [smul_eq_mul, norm_mul, norm_zpow, hdist, pow_succ, mul_zpow]
  have hnon : ((2 : ℝ)⁻¹ ^ n) ^ m ≠ 0 := by positivity
  rw [mul_assoc, mul_div_mul_left _ _ hnon]
  ring

/-- It suffices for the normalized ratio to belong to this interval at
arbitrarily large indices. No assumed value for the leading coefficient
or derivative at the central point enters the criterion. -/
theorem order_of_coarse_ratio {f : ℂ → ℂ} (hf : MeromorphicAt f 1) (a : ℕ)
    (h : ∃ᶠ n in atTop, (2 : ℝ) ^ a * (‖f (1 + (2 : ℂ)⁻¹ ^ (n+1))‖ / ‖f (1 + (2 : ℂ)⁻¹ ^ n)‖) ∈
      Icc (3/4 : ℝ) (3/2)) : meromorphicOrderAt f 1 = a := by
  have hfinite : meromorphicOrderAt f 1 ≠ ⊤ := by
    intro hz
    obtain ⟨n, hzero, hn⟩ :=
      (h.and_eventually (sample_tendsto.eventually (meromorphicOrderAt_eq_top_iff.mp hz))).exists
    rw [hn] at hzero
    norm_num at hzero
  let m := (meromorphicOrderAt f 1).untop₀
  have hm : meromorphicOrderAt f 1 = (m : WithTop ℤ) :=
    (WithTop.coe_untop₀_of_ne_top hfinite).symm
  have hlim := (tendsto_ratio hf hm).const_mul ((2 : ℝ)^a)
  have hband := isClosed_Icc.mem_of_frequently_of_tendsto h hlim
  have hpow : (2 : ℝ) ^ ((a : ℤ) - m) ∈ Icc (3/4 : ℝ) (3/2) := by
    simpa [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_mul_inv] using hband
  have hd : (a : ℤ) - m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hn | hp
    · have hu := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (show (a : ℤ) - m ≤ -1 by omega)
      norm_num at hu
      linarith [hpow.1]
    · have hl := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (show (1 : ℤ) ≤ a - m by omega)
      norm_num at hl
      linarith [hpow.2]
  have he : m = (a : ℤ) := by omega
  simpa [he] using hm

/-- A cofinal, fixed-error comparison of descent and analytic growth gives
weak BSD for each elliptic curve over a number field in Type 0. -/
theorem weakBSD_small (hg : H1) (hc : H2) (hs : H3)
    (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] : WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  let : Module.Finite ℤ E.Point := hg K E
  obtain ⟨L, hL⟩ := hc K E
  refine ⟨L, hL, order_of_coarse_ratio (hL.1 1) _ ?_⟩
  let D (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
  obtain ⟨N, hN⟩ :=
    card_quotient_range_nsmul_pow_succ (A := E.Point)
  apply ((hs K E L hL).and_eventually (eventually_ge_atTop N)).mono
  rintro n ⟨hn, hge⟩
  change ((D (n+1) : ℝ) / (D n : ℝ)) * _ ∈ _ at hn
  have hne : D n ≠ 0 := by
    intro hz
    norm_num [hz] at hn
  have heq : D (n+1) = 2 ^ Module.finrank ℤ E.Point * D n := hN n hge
  have hratio : (D (n+1) : ℝ) / (D n : ℝ) = (2 : ℝ) ^ Module.finrank ℤ E.Point := by
    rw [heq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_div_cancel_right₀ _ (by exact_mod_cast hne)
  rwa [hratio] at hn


theorem main : H1 → H2 → H3 → type_of% @WeierstrassCurve.Affine.NumberField.weakBSD := by
  intro h1 h2 h3 K _ _ _ E _
  exact BSDUniverseDescent.all_universes (weakBSD_small h1 h2 h3) E

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2
