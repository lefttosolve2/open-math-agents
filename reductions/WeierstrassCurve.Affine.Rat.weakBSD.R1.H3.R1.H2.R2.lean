import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1

/-!
# Modularity via reduced integral short models

We transport the Dirichlet coefficients through changes of Weierstrass equation,
then apply modularity for the semistable or additive-reduction case of a reduced model.

Credit: @samuelkahessay
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2

open WeierstrassCurve Polynomial EllipticCurveRank
open IsDedekindDomain NumberField

/-- Divide the two coefficients by fourth and sixth powers until the pair is reduced. -/
private theorem reducePair (A B : ℤ) (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ (E : RatEllipticCurve) (d : ℕ), 0 < d ∧
      A = (d : ℤ) ^ 4 * E.A ∧ B = (d : ℤ) ^ 6 * E.B := by
  classical
  by_cases red : ∀ p : ℕ, p.Prime → ¬ ((p ^ 4 : ℤ) ∣ A ∧ (p ^ 6 : ℤ) ∣ B)
  · exact ⟨⟨A, B, red, h⟩, 1, by decide, by simp, by simp⟩
  push Not at red
  obtain ⟨p, hp, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ := red
  have hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
    intro hz
    apply h
    linear_combination (p : ℤ) ^ 12 * hz
  obtain ⟨E, d, hd, hA, hB⟩ := reducePair a b hab
  exact ⟨E, p * d, Nat.mul_pos hp.pos hd, by rw [hA]; push_cast; ring,
    by rw [hB]; push_cast; ring⟩
termination_by A.natAbs + B.natAbs
decreasing_by
  subst_vars
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have hp4 : 1 < p ^ 4 := one_lt_pow₀ hp.one_lt (by decide)
  have hp6 : 1 < p ^ 6 := one_lt_pow₀ hp.one_lt (by decide)
  have hn : a.natAbs ≠ 0 ∨ b.natAbs ≠ 0 := by
    by_contra! hz
    simp_all
  rcases hn with ha | hb
  · simpa using Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hp4 (Nat.pos_of_ne_zero ha))
      (Nat.mul_le_mul_right b.natAbs hp6.le)
  · simpa using Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right a.natAbs hp4.le)
      (Nat.mul_lt_mul_of_pos_right hp6 (Nat.pos_of_ne_zero hb))

/-- Every rational elliptic equation admits a reduced integral short model. -/
theorem exists_reduced_model (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (E : RatEllipticCurve) (C : VariableChange ℚ), C • W = E.toWeierstrass := by
  let S := W.toShortNF • W
  let a := S.a₄
  let b := S.a₆
  let m : ℕ := a.den * b.den
  let A : ℤ := a.num * b.den * (m : ℤ) ^ 3
  let B : ℤ := b.num * a.den * (m : ℤ) ^ 5
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast Nat.mul_ne_zero a.den_ne_zero b.den_ne_zero
  have ha : (A : ℚ) = (m : ℚ) ^ 4 * a := by
    dsimp [A, m]
    push_cast
    rw [show (a.num : ℚ) = a * a.den from (div_eq_iff (by exact_mod_cast a.den_ne_zero)).mp a.num_div_den]
    ring
  have hb : (B : ℚ) = (m : ℚ) ^ 6 * b := by
    dsimp [B, m]
    push_cast
    rw [show (b.num : ℚ) = b * b.den from (div_eq_iff (by exact_mod_cast b.den_ne_zero)).mp b.num_div_den]
    ring
  have hΔ := S.isUnit_Δ.ne_zero
  rw [Δ_of_isShortNF] at hΔ
  have h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro hz
    have hq : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = 0 := by exact_mod_cast hz
    rw [ha, hb] at hq
    apply hΔ
    change -16 * (4 * a ^ 3 + 27 * b ^ 2) = 0
    apply (mul_left_cancel₀ (pow_ne_zero 12 hm))
    linear_combination -16 * hq
  obtain ⟨E, d, hd, hA, hB⟩ := reducePair A B h
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  let C : VariableChange ℚ := ⟨Units.mk0 ((d : ℚ) / m) (div_ne_zero hd' hm), 0, 0, 0⟩
  refine ⟨E, C * W.toShortNF, ?_⟩
  rw [mul_smul]
  change C • S = E.toWeierstrass
  have ea : (d : ℚ) ^ 4 * (E.A : ℚ) = (m : ℚ) ^ 4 * a := by
    rw [← ha]; exact_mod_cast hA.symm
  have eb : (d : ℚ) ^ 6 * (E.B : ℚ) = (m : ℚ) ^ 6 * b := by
    rw [← hb]; exact_mod_cast hB.symm
  ext <;> simp [C, variableChange_def, RatEllipticCurve.toWeierstrass, Units.val_inv_eq_inv_val,
    a₂_of_isShortNF]
  · change ((m : ℚ) / d) ^ 4 * a = E.A
    field_simp
    linear_combination -ea
  · change ((m : ℚ) / d) ^ 6 * b = E.B
    field_simp
    linear_combination -eb

section Local
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

private theorem valDisc_le (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    [IsMinimal R W] (C : VariableChange K) [WeierstrassCurve.IsIntegral R (C • W)] :
    valuation K (maximalIdeal R) (C • W).Δ ≤ valuation K (maximalIdeal R) W.Δ := by
  have h := (IsMinimal.val_Δ_maximal (R := R) (W := W)).not_gt
    (show WeierstrassCurve.IsIntegral R (C • W) by infer_instance)
  simp only [one_smul, not_lt] at h
  simpa only [← valuation_Δ_aux_eq_of_isIntegral] using (show
    ((valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ))) ≤ (valuation_Δ_aux R W) from h)

/-- An isomorphism of minimal elliptic equations has unit scale over the DVR. -/
private theorem liftScale (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K)
    [IsMinimal R W] [IsMinimal R (C • W)] :
    ∃ u : Rˣ, algebraMap R K (u : R) = (C.u : K) := by
  let v := valuation K (maximalIdeal R)
  have : WeierstrassCurve.IsIntegral R (C⁻¹ • (C • W)) := by
    simpa using (inferInstance : WeierstrassCurve.IsIntegral R W)
  have h : v (C • W).Δ = v W.Δ := le_antisymm (valDisc_le R W C)
    (by simpa using valDisc_le R (C • W) C⁻¹)
  rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀] at h
  have hn : v W.Δ ≠ 0 := (map_ne_zero v).mpr W.isUnit_Δ.ne_zero
  have hpow : (v (C.u : K))⁻¹ ^ 12 = 1 := by
    exact mul_right_cancel₀ hn (h.trans (one_mul _).symm)
  have hu : v (C.u : K) = 1 := by
    have := (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hpow
    simpa using this
  obtain ⟨u, he⟩ := IsDiscreteValuationRing.associated_of_valuation_eq (A := R) (1 : K) (C.u : K)
    (by simpa [v] using hu.symm)
  exact ⟨u, by simpa [Units.smul_def, Algebra.smul_def] using he⟩

/-- The differences of the transformation laws for b₆ and b₈ yield a monic quartic
for r. Its leading coefficient is 4 − 3, so the argument includes characteristics 2 and 3.
The laws for a₂ and a₆ then give monic quadratics for s and t. -/
private theorem liftChange (I J : WeierstrassCurve R) (D : VariableChange K)
    (eqn : D • I.baseChange K = J.baseChange K)
    (u : Rˣ) (hu : algebraMap R K (u : R) = (D.u : K)) :
    ∃ T : VariableChange R, T.map (algebraMap R K) = D := by
  have h6 := congrArg WeierstrassCurve.b₆ eqn
  have h8 := congrArg WeierstrassCurve.b₈ eqn
  simp only [variableChange_b₆, variableChange_b₈, baseChange, map_b₆, map_b₄, map_b₂,
    map_b₈, Units.val_inv_eq_inv_val] at h6 h8
  field_simp at h6 h8
  have hr : _root_.IsIntegral R D.r := by
    refine ⟨X ^ 4 - Polynomial.C I.b₄ * X ^ 2 - Polynomial.C (2 * I.b₆ + (u : R) ^ 6 * J.b₆) * X
        + Polynomial.C ((u : R) ^ 8 * J.b₈ - I.b₈), by monicity!, ?_⟩
    simp only [map_add, map_sub, map_mul, map_pow, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_ofNat, map_ofNat, hu]
    linear_combination D.r * h6 - h8
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr
  have h2 := congrArg WeierstrassCurve.a₂ eqn
  simp only [variableChange_a₂, baseChange, map_a₂, map_a₁, Units.val_inv_eq_inv_val] at h2
  field_simp at h2
  have hs : _root_.IsIntegral R D.s := by
    refine ⟨X ^ 2 + Polynomial.C I.a₁ * X
      + Polynomial.C ((u : R) ^ 2 * J.a₂ - I.a₂ - 3 * r), by monicity!, ?_⟩
    simp only [map_sub, map_mul, map_pow, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_ofNat, map_ofNat, hu, hr]
    linear_combination -h2
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.isIntegral_iff.mp hs
  have h := congrArg WeierstrassCurve.a₆ eqn
  simp only [variableChange_a₆, baseChange, map_a₆, map_a₄, map_a₂, map_a₃, map_a₁,
    Units.val_inv_eq_inv_val] at h
  field_simp at h
  have ht : _root_.IsIntegral R D.t := by
    refine ⟨X ^ 2 + Polynomial.C (I.a₃ + r * I.a₁) * X +
      Polynomial.C ((u : R) ^ 6 * J.a₆ - I.a₆ - r * I.a₄ - r ^ 2 * I.a₂ - r ^ 3),
      by monicity!, ?_⟩
    simp only [map_add, map_sub, map_mul, map_pow, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, hu, hr]
    linear_combination -h
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
  exact ⟨⟨u, r, s, t⟩, VariableChange.ext (Units.ext hu) hr hs ht⟩
end Local

/-- An admissible change gives a bijection on residue-field points in good reduction. -/
private theorem cardPoints_change {k : Type*} [Field k] (W : WeierstrassCurve k)
    [W.IsElliptic] (D : VariableChange k) :
    Nat.card (D • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let u : k := D.u
  have hu : u ≠ 0 := D.u.ne_zero
  let e : k × k ≃ k × k :=
    { toFun := fun (x, y) ↦ (u ^ 2 * x + D.r, u ^ 3 * y + D.s * u ^ 2 * x + D.t)
      invFun := fun (x, y) ↦ ((x - D.r) / u ^ 2, (y - D.s * (x - D.r) - D.t) / u ^ 3)
      left_inv := by rintro ⟨x,y⟩; ext <;> dsimp <;> field_simp <;> ring
      right_inv := by rintro ⟨x,y⟩; ext <;> dsimp <;> field_simp <;> ring }
  apply Nat.card_congr
  refine (Affine.pointEquiv _).trans ((Equiv.optionCongr (e.subtypeEquiv ?_)).trans
    (Affine.pointEquiv _).symm)
  rintro ⟨x,y⟩
  change (D • W).toAffine.Equation x y ↔ W.toAffine.Equation _ _
  simp only [Affine.equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  dsimp [e, u]
  field_simp
  constructor <;> intro h <;> linear_combination h

/-- The nodal tangent polynomial transforms by the affine slope substitution uX+s. -/
private theorem splits_change {k : Type*} [Field k] (W : WeierstrassCurve k)
    (D : VariableChange k) :
    let Q := fun I : WeierstrassCurve k ↦ C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X -
      C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)
    (Q W).Splits → (Q (D • W)).Splits := by
  intro Q h
  let T : k[X] := C (D.u : k) * X + C D.s
  have hT : T.natDegree ≤ 1 := by dsimp [T]; compute_degree
  have id : Q (D • W) = C ((D.u⁻¹ : kˣ) : k) ^ 6 * (Q W).comp T := by
    have hi : C ((D.u⁻¹ : kˣ) : k) * C (D.u : k) = (1 : k[X]) := by rw [← C_mul]; simp
    simp only [Q, T, variableChange_a₁, variableChange_a₂,
      variableChange_b₆, variableChange_b₄, variableChange_b₂, c₄, sub_comp, add_comp,
      mul_comp, C_comp, ofNat_comp, pow_comp, X_comp, map_add, map_sub, map_mul, map_pow, map_ofNat]
    grind only
  rw [id, ← map_pow]
  exact (h.comp_of_natDegree_le_one hT).C_mul _

section LocalFactors
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- A change between two minimal models descends to a change over the residue field. -/
private theorem change_reductions (W : WeierstrassCurve K) [W.IsElliptic] (D : VariableChange K)
    [IsMinimal R W] [IsMinimal R (D • W)] :
    ∃ T : VariableChange (ResidueField R), T • W.reduction R = (D • W).reduction R := by
  let I := W.integralModel R
  let J := (D • W).integralModel R
  have he : D • I.baseChange K = J.baseChange K := by
    simp [I, J, baseChange_integralModel_eq]
  obtain ⟨u, hu⟩ := liftScale (R := R) W D
  obtain ⟨T, hT⟩ := liftChange I J D he u hu
  have hIJ : T • I = J := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    change (T • I).map _ = J.map _
    rw [← map_variableChange, hT]
    exact he
  refine ⟨T.map (residue R), ?_⟩
  change T.map _ • I.map _ = J.map _
  rw [map_variableChange, hIJ]

private theorem split_iff_residue (W : WeierstrassCurve K) [IsMinimal R W] :
    W.HasSplitMultiplicativeReduction R ↔ W.HasMultiplicativeReduction R ∧
      let I := W.reduction R
      (C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X -
        C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)).Splits := by
  rw [hasSplitMultiplicativeReduction_iff]
  simp [reduction, IsLocalRing.ResidueField.algebraMap_eq, map_ofNat]
  exact ⟨fun ⟨hm, hs⟩ ↦ ⟨hm, hs⟩, fun ⟨hm, hs⟩ ↦ ⟨hm, hs⟩⟩

private theorem localPolynomial_change (W : WeierstrassCurve K) [W.IsElliptic]
    (D : VariableChange K) : (D • W).localPolynomial R = W.localPolynomial R := by
  classical
  let A := W.minimal R
  let B := (D • W).minimal R
  let V := ((D • W).exists_isMinimal R).choose * D * (W.exists_isMinimal R).choose⁻¹
  have hV : V • A = B := by simp [V, A, B, minimal, mul_smul]
  have : A.IsElliptic := by dsimp [A, minimal]; infer_instance
  have : IsMinimal R (V • A) := hV ▸ (inferInstance : IsMinimal R B)
  obtain ⟨T, hT⟩ := change_reductions (R := R) A V
  have congr_red {I J : WeierstrassCurve K} [IsMinimal R I] [IsMinimal R J]
      (e : I = J) : I.reduction R = J.reduction R := by cases e; rfl
  replace hT := hT.trans (congr_red hV)
  obtain ⟨u, hu⟩ := liftScale (R := R) A V
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have vu : v (V.u : K) = 1 := by
    rw [← hu]
    simp [v, IsDiscreteValuationRing.maximalIdeal]
  have vΔ : v B.Δ = v A.Δ := by
    rw [← hV, variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, vu]
    simp
  have vc : v B.c₄ = v A.c₄ := by
    rw [← hV, variableChange_c₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, vu]
    simp
  have good : B.HasGoodReduction R ↔ A.HasGoodReduction R := by
    simp only [hasGoodReduction_iff, show IsMinimal R A from inferInstance,
      show IsMinimal R B from inferInstance, true_and]
    rw [show valuation K _ B.Δ = _ from vΔ]
  have mult : B.HasMultiplicativeReduction R ↔ A.HasMultiplicativeReduction R := by
    simp only [hasMultiplicativeReduction_iff, show IsMinimal R A from inferInstance,
      show IsMinimal R B from inferInstance, true_and]
    rw [show valuation K _ B.Δ = _ from vΔ, show valuation K _ B.c₄ = _ from vc]
  have split : B.HasSplitMultiplicativeReduction R ↔ A.HasSplitMultiplicativeReduction R := by
    rw [split_iff_residue B, split_iff_residue A, mult]
    apply and_congr_right
    intro _
    dsimp only
    constructor
    · intro h
      have h' := splits_change _ T⁻¹ h
      simpa [← hT] using h'
    · intro h
      simpa [← hT] using splits_change _ T h
  unfold localPolynomial
  rw [good, mult, split]
  split_ifs with hg
  · have := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
    rw [← hT, cardPoints_change]
  all_goals rfl
end LocalFactors

/-- The formal Dirichlet series of a rational elliptic curve is invariant under every
rational admissible change of Weierstrass equation. -/
theorem LFunction_change (W : WeierstrassCurve ℚ) [W.IsElliptic] (D : VariableChange ℚ) :
    (D • W).LFunction = W.LFunction := by
  unfold LFunction
  congr 1
  funext p
  unfold localEulerFactor localPowerSeries
  simp only [baseChange, ← map_variableChange]
  rw [localPolynomial_change]

/-- Semistable modularity (Wiles and Taylor–Wiles). -/
def H1 : Prop :=
  ∀ E : RatEllipticCurve,
    (∀ v : HeightOneSpectrum (𝓞 ℚ), ¬ ((E.toWeierstrass.baseChange (v.adicCompletion ℚ)).minimal
      (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ)) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.toWeierstrass.LFunction n : ℂ)

/-- The remaining modularity cases, completed by Breuil, Conrad, Diamond, and Taylor. -/
def H2 : Prop :=
  ∀ E : RatEllipticCurve,
    (∃ v : HeightOneSpectrum (𝓞 ℚ), ((E.toWeierstrass.baseChange (v.adicCompletion ℚ)).minimal
      (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ)) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.toWeierstrass.LFunction n : ℂ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.H2 := by
  intro h₁ h₂ W _
  obtain ⟨E, D, hD⟩ := exists_reduced_model W
  rw [← LFunction_change W D, hD]
  by_cases h : ∃ v : HeightOneSpectrum (𝓞 ℚ), ((E.toWeierstrass.baseChange (v.adicCompletion ℚ)).minimal
    (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ)
  · exact h₂ E h
  · exact h₁ E (fun v hv ↦ h ⟨v, hv⟩)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2
