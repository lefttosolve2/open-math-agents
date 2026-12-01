import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1
import Mathlib

/-
Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2:
the registered L-function of E/Q is an Euler product over rational primes whose factor at
every prime not dividing the discriminant of a fixed integral model W is 1 - a_p X + p X^2,
with a_p = p + 1 - #W(F_p).

* Scaling the coordinates by the product of the denominators gives an integral model W.
  The L-function does not change, by invariance under changes of variables (proved here,
  as in the step R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H1.R1.H1).
* The Euler product over the finite places of Q is reindexed by rational primes and cast
  to C, comparing partial products.
* At p not dividing the discriminant of W, the model W is minimal with good reduction.
  The chosen minimal model differs from it by an integral change of variables, so the
  reductions have the same number of points, and the residue field is F_p.
-/


namespace OMA.LInv

open WeierstrassCurve

variable {F : Type*} [Field F]

lemma equation_smul (W : WeierstrassCurve F) (D : VariableChange F) (x y : F) :
    (D • W).toAffine.Equation x y ↔
      W.toAffine.Equation (D.u ^ 2 * x + D.r) (D.u ^ 3 * y + D.s * D.u ^ 2 * x + D.t) := by
  have hu : (D.u : F) ≠ 0 := D.u.ne_zero
  have hi : ((D.u⁻¹ : Fˣ) : F) = (D.u : F)⁻¹ := Units.val_inv_eq_inv_val _
  rw [Affine.equation_iff', Affine.equation_iff']
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, hi]
  constructor
  · intro h
    have := congrArg (fun z => (D.u : F) ^ 6 * z) h
    simp only [mul_zero] at this
    rw [← this]
    field_simp
    ring
  · intro h
    have e : ∀ z : F, (D.u : F) ^ 6 * z = 0 → z = 0 := fun z hz =>
      (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hu)
    apply e
    rw [← h]
    field_simp
    ring

lemma card_point_smul (W : WeierstrassCurve F) [W.IsElliptic] (D : VariableChange F) :
    Nat.card (D • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hu : (D.u : F) ≠ 0 := D.u.ne_zero
  let f : (D • W).toAffine.Point → W.toAffine.Point := fun P =>
    match P with
    | .zero => .zero
    | .some x y h =>
      .some _ _ (Affine.equation_iff_nonsingular.mp ((equation_smul W D x y).mp
        (Affine.equation_iff_nonsingular.mpr h)))
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hxy
    · rfl
    · simp [f] at hxy
    · simp [f] at hxy
    · simp only [f, Affine.Point.some.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have hx : x = x' := by
        have := h1
        have h2u : (D.u : F) ^ 2 ≠ 0 := pow_ne_zero _ hu
        have := add_right_cancel this
        exact mul_left_cancel₀ h2u this
      subst hx
      have hy : y = y' := by
        have := add_right_cancel (add_right_cancel h2)
        exact mul_left_cancel₀ (pow_ne_zero _ hu) this
      subst hy
      rfl
  · rintro (_ | ⟨X, Y, h⟩)
    · exact ⟨.zero, rfl⟩
    · let x := (D.u : F)⁻¹ ^ 2 * (X - D.r)
      let y := (D.u : F)⁻¹ ^ 3 * (Y - D.s * (X - D.r) - D.t)
      have hX : (D.u : F) ^ 2 * x + D.r = X := by simp only [x]; field_simp; ring
      have hY : (D.u : F) ^ 3 * y + D.s * (D.u : F) ^ 2 * x + D.t = Y := by
        simp only [x, y]; field_simp; ring
      have heq : (D • W).toAffine.Equation x y := by
        rw [equation_smul, hX, hY]
        exact Affine.equation_iff_nonsingular.mpr h
      refine ⟨.some _ _ (Affine.equation_iff_nonsingular.mp heq), ?_⟩
      simp only [f, Affine.Point.some.injEq]
      exact ⟨hX, hY⟩

open Polynomial in
/-- The quadratic whose splitting decides split multiplicative reduction. -/
noncomputable def splitPoly (V : WeierstrassCurve F) : F[X] :=
  C V.c₄ * X ^ 2 + C (V.a₁ * V.c₄) * X - C (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄)

open Polynomial in
lemma splitPoly_smul (V : WeierstrassCurve F) (D : VariableChange F) :
    C ((D.u : F) ^ 6) * splitPoly (D • V) =
      (splitPoly V).comp (C (D.u : F) * X + C D.s) := by
  have hu : (D.u : F) ≠ 0 := D.u.ne_zero
  have hi : ((D.u⁻¹ : Fˣ) : F) = (D.u : F)⁻¹ := Units.val_inv_eq_inv_val _
  set u : F := (D.u : F) with hu_def
  have e2 : u ^ 6 * (D • V).c₄ = V.c₄ * u ^ 2 := by
    rw [variableChange_c₄, hi]; field_simp
  have e1 : u ^ 6 * ((D • V).a₁ * (D • V).c₄) = 2 * V.c₄ * u * D.s + V.a₁ * V.c₄ * u := by
    rw [variableChange_c₄, variableChange_a₁, hi]; field_simp; ring
  have e0 : u ^ 6 * (54 * (D • V).b₆ - 3 * (D • V).b₂ * (D • V).b₄ + (D • V).a₂ * (D • V).c₄) =
      (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄) - V.c₄ * D.s ^ 2 - V.a₁ * V.c₄ * D.s := by
    rw [variableChange_c₄, variableChange_b₂, variableChange_b₄, variableChange_b₆,
      variableChange_a₂, hi]
    simp only [c₄, b₂, b₄, b₆]
    field_simp
    ring
  calc C (u ^ 6) * splitPoly (D • V)
      = C (u ^ 6 * (D • V).c₄) * X ^ 2 + C (u ^ 6 * ((D • V).a₁ * (D • V).c₄)) * X -
          C (u ^ 6 * (54 * (D • V).b₆ - 3 * (D • V).b₂ * (D • V).b₄ +
            (D • V).a₂ * (D • V).c₄)) := by
        simp only [splitPoly, map_mul]; ring
    _ = C (V.c₄ * u ^ 2) * X ^ 2 + C (2 * V.c₄ * u * D.s + V.a₁ * V.c₄ * u) * X -
          C ((54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄) - V.c₄ * D.s ^ 2 -
            V.a₁ * V.c₄ * D.s) := by rw [e2, e1, e0]
    _ = _ := by
        simp only [splitPoly, sub_comp, add_comp, mul_comp, C_comp, X_comp, pow_comp,
          map_mul, map_add, map_sub, map_pow, map_ofNat, ofNat_comp]
        ring

open Polynomial in
lemma splits_splitPoly_smul (V : WeierstrassCurve F) (D : VariableChange F) :
    (splitPoly (D • V)).Splits ↔ (splitPoly V).Splits := by
  have hu : (D.u : F) ≠ 0 := D.u.ne_zero
  have key := splitPoly_smul V D
  have hdeg1 : (C (D.u : F) * X + C D.s).degree ≤ 1 := by compute_degree!
  constructor
  · intro h
    have h1 : (C ((D.u : F) ^ 6) * splitPoly (D • V)).Splits := h.C_mul _
    rw [key] at h1
    have h2 := h1.comp_of_degree_le_one
      (g := C (D.u : F)⁻¹ * (X - C D.s)) (by compute_degree!)
    have hc : (C (D.u : F) * X + C D.s).comp (C (D.u : F)⁻¹ * (X - C D.s)) = X := by
      simp only [add_comp, mul_comp, C_comp, X_comp]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hu, C_1, one_mul]; ring
    rwa [comp_assoc, hc, comp_X] at h2
  · intro h
    have h1 := (h.comp_of_degree_le_one hdeg1).C_mul ((D.u : F) ^ 6)⁻¹
    rwa [← key, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (pow_ne_zero _ hu), C_1, one_mul] at h1

section DVR

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDedekindDomain

lemma mem_of_val_le_one {x : K}
    (h : (IsDiscreteValuationRing.maximalIdeal R).valuation K x ≤ 1) :
    ∃ y : R, algebraMap R K y = x := by
  have hall : ∀ w : HeightOneSpectrum R, w.valuation K x ≤ 1 := by
    intro w
    have : w = IsDiscreteValuationRing.maximalIdeal R := by
      ext1
      exact IsLocalRing.eq_maximalIdeal w.isMaximal
    rwa [this]
  obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hall
  exact ⟨y, hy⟩

lemma val_Δ_eq {W₁ W₂ : WeierstrassCurve K} (D : VariableChange K) (hD : W₂ = D • W₁)
    [h₁ : IsMinimal R W₁] [h₂ : IsMinimal R W₂] :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K W₂.Δ =
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W₁.Δ := by
  have m₁ := h₁.val_Δ_maximal
  have m₂ := h₂.val_Δ_maximal
  have i₂ : IsIntegral R W₂ := inferInstance
  have i₁ : IsIntegral R W₁ := inferInstance
  have p₁ : IsIntegral R (D • W₁) := hD ▸ i₂
  have back : D⁻¹ • W₂ = W₁ := by rw [hD, smul_smul, inv_mul_cancel, one_smul]
  have p₂ : IsIntegral R (D⁻¹ • W₂) := back ▸ i₁
  have a : valuation_Δ_aux R W₁ ≤ valuation_Δ_aux R W₂ →
      valuation_Δ_aux R W₂ ≤ valuation_Δ_aux R W₁ := by
    have := m₁.2 p₁
    simp only [one_smul, ← hD] at this
    exact this
  have b : valuation_Δ_aux R W₂ ≤ valuation_Δ_aux R W₁ →
      valuation_Δ_aux R W₁ ≤ valuation_Δ_aux R W₂ := by
    have := m₂.2 p₂
    simp only [one_smul, back] at this
    exact this
  have e : valuation_Δ_aux R W₂ = valuation_Δ_aux R W₁ := by
    rcases le_total (valuation_Δ_aux R W₁) (valuation_Δ_aux R W₂) with h | h
    · exact le_antisymm (a h) h
    · exact le_antisymm h (b h)
  have := congrArg Subtype.val e
  rwa [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral] at this


open Polynomial in
lemma lift_of_quad {x : K} (a b : R)
    (h : x ^ 2 + algebraMap R K a * x + algebraMap R K b = 0) :
    ∃ y : R, algebraMap R K y = x :=
  IsIntegrallyClosed.isIntegral_iff.mp
    ⟨X ^ 2 + C a * X + C b, by monicity!, by simpa [eval₂_add, eval₂_mul] using h⟩

open Polynomial in
lemma lift_of_cubic {x : K} (a b c : R)
    (h : x ^ 3 + algebraMap R K a * x ^ 2 + algebraMap R K b * x + algebraMap R K c = 0) :
    ∃ y : R, algebraMap R K y = x :=
  IsIntegrallyClosed.isIntegral_iff.mp
    ⟨X ^ 3 + C a * X ^ 2 + C b * X + C c, by monicity!, by simpa [eval₂_add, eval₂_mul] using h⟩

open Polynomial in
lemma lift_of_quartic {x : K} (a b c d : R)
    (h : x ^ 4 + algebraMap R K a * x ^ 3 + algebraMap R K b * x ^ 2 + algebraMap R K c * x +
      algebraMap R K d = 0) :
    ∃ y : R, algebraMap R K y = x :=
  IsIntegrallyClosed.isIntegral_iff.mp
    ⟨X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d, by monicity!,
      by simpa [eval₂_add, eval₂_mul] using h⟩

lemma exists_lift {W₁ W₂ : WeierstrassCurve K} (D : VariableChange K) (hD : W₂ = D • W₁)
    [IsMinimal R W₁] [IsMinimal R W₂] (hΔ : W₁.Δ ≠ 0) :
    ∃ D' : VariableChange R, D'.map (algebraMap R K) = D := by
  set v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have hi : ((D.u⁻¹ : Kˣ) : K) = (D.u : K)⁻¹ := Units.val_inv_eq_inv_val _
  have hu : (D.u : K) ≠ 0 := D.u.ne_zero
  -- the scaling factor is a unit of `R`
  have hval := val_Δ_eq R D hD
  have hΔ2 : W₂.Δ = (D.u : K)⁻¹ ^ 12 * W₁.Δ := by rw [hD, variableChange_Δ, hi]
  have hv0 : v W₁.Δ ≠ 0 := (Valuation.ne_zero_iff _).mpr hΔ
  have hpow : v (D.u : K)⁻¹ ^ 12 = 1 := by
    rw [hΔ2, map_mul, map_pow] at hval
    exact mul_right_cancel₀ hv0 (hval.trans (one_mul _).symm)
  have hvi : v (D.u : K)⁻¹ = 1 := by
    rcases lt_trichotomy (v (D.u : K)⁻¹) 1 with h | h | h
    · exact absurd hpow (pow_lt_one₀ zero_le h (by norm_num)).ne
    · exact h
    · exact absurd hpow (one_lt_pow₀ h (by norm_num)).ne'
  have hvu : v (D.u : K) = 1 := by
    have := map_mul v (D.u : K) (D.u : K)⁻¹
    rw [mul_inv_cancel₀ hu, map_one, hvi, mul_one] at this
    exact this.symm
  obtain ⟨u₀, hu₀⟩ := mem_of_val_le_one R hvu.le
  obtain ⟨u₁, hu₁⟩ := mem_of_val_le_one R hvi.le
  have h01 : u₀ * u₁ = 1 := by
    apply IsFractionRing.injective R K
    rw [map_mul, hu₀, hu₁, mul_inv_cancel₀ hu, map_one]
  -- integral coefficients
  have a₁₁ := integralModel_a₁_eq R W₁
  have a₂₁ := integralModel_a₂_eq R W₁
  have a₃₁ := integralModel_a₃_eq R W₁
  have a₄₁ := integralModel_a₄_eq R W₁
  have a₆₁ := integralModel_a₆_eq R W₁
  have b₂₁ := integralModel_b₂_eq R W₁
  have b₄₁ := integralModel_b₄_eq R W₁
  have b₆₁ := integralModel_b₆_eq R W₁
  have b₈₁ := integralModel_b₈_eq R W₁
  have a₂₂ := integralModel_a₂_eq R W₂
  have a₆₂ := integralModel_a₆_eq R W₂
  have b₆₂ := integralModel_b₆_eq R W₂
  have b₈₂ := integralModel_b₈_eq R W₂
  -- relations
  have k6 : (D.u : K) ^ 6 * W₂.b₆ =
      W₁.b₆ + 2 * D.r * W₁.b₄ + D.r ^ 2 * W₁.b₂ + 4 * D.r ^ 3 := by
    rw [hD, variableChange_b₆, hi]; field_simp
  have k8 : (D.u : K) ^ 8 * W₂.b₈ =
      W₁.b₈ + 3 * D.r * W₁.b₆ + 3 * D.r ^ 2 * W₁.b₄ + D.r ^ 3 * W₁.b₂ + 3 * D.r ^ 4 := by
    rw [hD, variableChange_b₈, hi]; field_simp
  have k2 : (D.u : K) ^ 2 * W₂.a₂ = W₁.a₂ - D.s * W₁.a₁ + 3 * D.r - D.s ^ 2 := by
    rw [hD, variableChange_a₂, hi]; field_simp
  have k6' : (D.u : K) ^ 6 * W₂.a₆ = W₁.a₆ + D.r * W₁.a₄ + D.r ^ 2 * W₁.a₂ + D.r ^ 3 -
      D.t * W₁.a₃ - D.t ^ 2 - D.r * D.t * W₁.a₁ := by
    rw [hD, variableChange_a₆, hi]; field_simp
  -- `r` is integral
  obtain ⟨r₀, hr₀⟩ : ∃ y : R, algebraMap R K y = D.r := by
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := (3 : R)) (b := -2) (by norm_num) with
      h3 | h2
    · obtain ⟨w, hw⟩ := h3.exists_left_inv
      apply lift_of_quartic R (w * (integralModel R W₁).b₂) (integralModel R W₁).b₄ (integralModel R W₁).b₆ (w * ((integralModel R W₁).b₈ - u₀ ^ 8 * (integralModel R W₂).b₈))
      have hw' : (algebraMap R K w) * 3 = 1 := by
        have := congrArg (algebraMap R K) hw
        simp only [map_mul, map_one, map_ofNat] at this
        exact this
      simp only [map_mul, map_sub, map_pow, b₂₁, b₄₁, b₆₁, b₈₁, b₈₂, hu₀]
      linear_combination (-(algebraMap R K w)) * k8 - (D.r ^ 4 + W₁.b₄ * D.r ^ 2 + W₁.b₆ * D.r) * hw'
    · obtain ⟨w, hw⟩ := (h2.neg.mul h2.neg).exists_left_inv
      apply lift_of_cubic R (w * (integralModel R W₁).b₂) (w * 2 * (integralModel R W₁).b₄) (w * ((integralModel R W₁).b₆ - u₀ ^ 6 * (integralModel R W₂).b₆))
      have hw' : (algebraMap R K w) * 4 = 1 := by
        have := congrArg (algebraMap R K) hw
        simp only [map_mul, map_neg, map_one, map_ofNat] at this
        linear_combination this
      simp only [map_mul, map_sub, map_pow, map_ofNat, b₂₁, b₄₁, b₆₁, b₆₂, hu₀]
      linear_combination (-(algebraMap R K w)) * k6 - D.r ^ 3 * hw'
  -- `s` is integral
  obtain ⟨s₀, hs₀⟩ : ∃ y : R, algebraMap R K y = D.s := by
    apply lift_of_quad R (integralModel R W₁).a₁ (-((integralModel R W₁).a₂ + 3 * r₀ - u₀ ^ 2 * (integralModel R W₂).a₂))
    simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat, a₁₁, a₂₁, a₂₂, hu₀, hr₀]
    linear_combination k2
  -- `t` is integral
  obtain ⟨t₀, ht₀⟩ : ∃ y : R, algebraMap R K y = D.t := by
    apply lift_of_quad R ((integralModel R W₁).a₃ + r₀ * (integralModel R W₁).a₁)
      (-((integralModel R W₁).a₆ + r₀ * (integralModel R W₁).a₄ + r₀ ^ 2 * (integralModel R W₁).a₂ + r₀ ^ 3 - u₀ ^ 6 * (integralModel R W₂).a₆))
    simp only [map_mul, map_sub, map_add, map_neg, map_pow, a₁₁, a₂₁, a₃₁, a₄₁, a₆₁, a₆₂, hu₀,
      hr₀]
    linear_combination k6'
  refine ⟨⟨⟨u₀, u₁, h01, by rw [mul_comm, h01]⟩, r₀, s₀, t₀⟩, ?_⟩
  ext
  · simp [hu₀]
  · exact hr₀
  · exact hs₀
  · exact ht₀


lemma integralModel_smul {W₁ W₂ : WeierstrassCurve K} [IsIntegral R W₁] [IsIntegral R W₂]
    (D' : VariableChange R) (hD : W₂ = D'.map (algebraMap R K) • W₁) :
    integralModel R W₂ = D' • integralModel R W₁ := by
  apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
  show (integralModel R W₂).map (algebraMap R K) = (D' • integralModel R W₁).map (algebraMap R K)
  rw [← map_variableChange]
  have e₁ := baseChange_integralModel_eq R W₁
  have e₂ := baseChange_integralModel_eq R W₂
  simp only [baseChange] at e₁ e₂
  rw [e₁, e₂, hD]

lemma reduction_smul {W₁ W₂ : WeierstrassCurve K} [IsMinimal R W₁] [IsMinimal R W₂]
    (D' : VariableChange R) (hD : W₂ = D'.map (algebraMap R K) • W₁) :
    W₂.reduction R = D'.map (IsLocalRing.residue R) • W₁.reduction R := by
  simp only [reduction]
  rw [integralModel_smul R D' hD, map_variableChange]

open Polynomial in
lemma map_splitPoly (V : WeierstrassCurve R) :
    Polynomial.map (algebraMap R (IsLocalRing.ResidueField R))
      (C V.c₄ * X ^ 2 + C (V.a₁ * V.c₄) * X - C (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄)) =
    splitPoly (V.map (IsLocalRing.residue R)) := by
  rw [← IsLocalRing.ResidueField.algebraMap_eq]
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, map_C,
    Polynomial.map_pow, map_X]
  simp only [splitPoly, map_c₄, map_a₁, map_a₂, map_b₂, map_b₄, map_b₆]
  simp only [map_mul, map_sub, map_add, map_ofNat]

lemma val_unit_eq_one (a : Rˣ) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K (a : R)) = 1 := by
  set v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have h1 : v (algebraMap R K (a : R)) ≤ 1 := HeightOneSpectrum.valuation_le_one _ _
  have h2 : v (algebraMap R K ((a⁻¹ : Rˣ) : R)) ≤ 1 := HeightOneSpectrum.valuation_le_one _ _
  have h3 : v (algebraMap R K (a : R)) * v (algebraMap R K ((a⁻¹ : Rˣ) : R)) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  by_contra hne
  have hlt : v (algebraMap R K (a : R)) < 1 := lt_of_le_of_ne h1 hne
  have := mul_lt_one_of_lt_of_le hlt h2
  rw [h3] at this
  exact lt_irrefl _ this

lemma localPolynomial_smul (W : WeierstrassCurve K) (C : VariableChange K) (hΔ : W.Δ ≠ 0) :
    (C • W).localPolynomial R = W.localPolynomial R := by
  set M₁ := W.minimal R with hM₁
  set M₂ := (C • W).minimal R with hM₂
  set D₁ := (W.exists_isMinimal R).choose
  set D₂ := ((C • W).exists_isMinimal R).choose
  have e₁ : M₁ = D₁ • W := rfl
  have e₂ : M₂ = D₂ • C • W := rfl
  have hD : M₂ = (D₂ * C * D₁⁻¹) • M₁ := by
    rw [e₂, e₁, smul_smul, smul_smul, mul_assoc (D₂ * C), inv_mul_cancel, mul_one]
  have hΔ₁ : M₁.Δ ≠ 0 := by
    rw [e₁, variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
  obtain ⟨D', hD'⟩ := exists_lift R (D₂ * C * D₁⁻¹) hD hΔ₁
  rw [← hD'] at hD
  have hval := val_Δ_eq R _ hD
  have hred := reduction_smul R D' hD
  have hc₄ : (IsDiscreteValuationRing.maximalIdeal R).valuation K M₂.c₄ =
      (IsDiscreteValuationRing.maximalIdeal R).valuation K M₁.c₄ := by
    rw [hD, variableChange_c₄, map_mul, map_pow]
    have : (((D'.map (algebraMap R K)).u⁻¹ : Kˣ) : K) =
        algebraMap R K ((D'.u⁻¹ : Rˣ) : R) := by simp
    rw [this, val_unit_eq_one, one_pow, one_mul]
  have hgood : M₂.HasGoodReduction R ↔ M₁.HasGoodReduction R := by
    rw [hasGoodReduction_iff, hasGoodReduction_iff, hval]
    exact ⟨fun h => ⟨inferInstance, h.2⟩, fun h => ⟨inferInstance, h.2⟩⟩
  have hmult : M₂.HasMultiplicativeReduction R ↔ M₁.HasMultiplicativeReduction R := by
    rw [hasMultiplicativeReduction_iff, hasMultiplicativeReduction_iff, hval, hc₄]
    exact ⟨fun h => ⟨inferInstance, h.2⟩, fun h => ⟨inferInstance, h.2⟩⟩
  have hsplit : M₂.HasSplitMultiplicativeReduction R ↔
      M₁.HasSplitMultiplicativeReduction R := by
    have hP : splitPoly ((integralModel R M₂).map (IsLocalRing.residue R)) =
        splitPoly (D'.map (IsLocalRing.residue R) •
          (integralModel R M₁).map (IsLocalRing.residue R)) := by
      simp only [reduction] at hred
      rw [hred]
    rw [hasSplitMultiplicativeReduction_iff, hasSplitMultiplicativeReduction_iff]
    constructor
    · rintro ⟨hm, hs⟩
      refine ⟨hmult.mp hm, ?_⟩
      have hs' : (splitPoly ((integralModel R M₂).map (IsLocalRing.residue R))).Splits := by
        convert hs using 1
        exact (map_splitPoly R _).symm
      rw [hP, splits_splitPoly_smul] at hs'
      convert hs' using 1
      exact map_splitPoly R _
    · rintro ⟨hm, hs⟩
      refine ⟨hmult.mpr hm, ?_⟩
      have hs' : (splitPoly ((integralModel R M₁).map (IsLocalRing.residue R))).Splits := by
        convert hs using 1
        exact (map_splitPoly R _).symm
      rw [← splits_splitPoly_smul _ (D'.map (IsLocalRing.residue R)), ← hP] at hs'
      convert hs' using 1
      exact map_splitPoly R _
  unfold localPolynomial
  by_cases hg : M₁.HasGoodReduction R
  · have hg' := hgood.mpr hg
    have hell : (M₁.reduction R).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
    rw [if_pos hg, if_pos hg', hred, card_point_smul]
  · have hg' : ¬ M₂.HasGoodReduction R := fun h => hg (hgood.mp h)
    rw [if_neg hg, if_neg hg']
    by_cases hs : M₁.HasSplitMultiplicativeReduction R
    · rw [if_pos hs, if_pos (hsplit.mpr hs)]
    · rw [if_neg hs, if_neg (fun h => hs (hsplit.mp h))]
      by_cases hm : M₁.HasMultiplicativeReduction R
      · rw [if_pos hm, if_pos (hmult.mpr hm)]
      · rw [if_neg hm, if_neg (fun h => hm (hmult.mp h))]

end DVR


lemma LFunction_smul (E : WeierstrassCurve ℚ) [E.IsElliptic] (C : VariableChange ℚ) :
    (C • E).LFunction = E.LFunction := by
  unfold LFunction
  congr 1
  funext p
  unfold localEulerFactor localPowerSeries
  have hb : (C • E).baseChange (p.adicCompletion ℚ) =
      C.map (algebraMap ℚ (p.adicCompletion ℚ)) • E.baseChange (p.adicCompletion ℚ) :=
    (map_variableChange _ _ _).symm
  have hΔ : (E.baseChange (p.adicCompletion ℚ)).Δ ≠ 0 := by
    simp only [baseChange, map_Δ]
    exact (map_ne_zero _).mpr E.isUnit_Δ.ne_zero
  rw [hb, localPolynomial_smul _ _ _ hΔ]

end OMA.LInv

namespace OMA.EP

open IsDedekindDomain NumberField ArithmeticFunction Filter

lemma cast_ofPowerSeries {q : ℕ} (hq : 1 < q) (A : PowerSeries ℤ) :
    ((ofPowerSeries q A : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) =
      ofPowerSeries q (PowerSeries.map (Int.castRingHom ℂ) A) := by
  ext n
  rw [intCoe_apply, ofPowerSeries_apply hq, ofPowerSeries_apply hq]
  by_cases h : ∃ k, q ^ k = n
  · obtain ⟨k, rfl⟩ := h
    rw [(Nat.pow_right_injective hq).extend_apply, (Nat.pow_right_injective hq).extend_apply]
    simp [PowerSeries.coeff_map]
  · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
    simp

lemma map_invOfUnit_one (P : PowerSeries ℤ) (h : PowerSeries.constantCoeff P = 1) :
    PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.invOfUnit P 1) =
      PowerSeries.invOfUnit (PowerSeries.map (Int.castRingHom ℂ) P) 1 := by
  set a := PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.invOfUnit P 1)
  set b := PowerSeries.invOfUnit (PowerSeries.map (Int.castRingHom ℂ) P) 1
  have ha : PowerSeries.map (Int.castRingHom ℂ) P * a = 1 := by
    rw [← map_mul, PowerSeries.mul_invOfUnit P 1 (by simp [h]), map_one]
  have hc : PowerSeries.constantCoeff (PowerSeries.map (Int.castRingHom ℂ) P) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h, map_one]
  have hb : b * PowerSeries.map (Int.castRingHom ℂ) P = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (by rw [hc, Units.val_one])
  calc a = (b * PowerSeries.map (Int.castRingHom ℂ) P) * a := by rw [hb, one_mul]
    _ = b := by rw [mul_assoc, ha, mul_one]

lemma cast_prod {ι : Type*} (f : ι → ArithmeticFunction ℤ) (s : Finset ι) :
    ((∏ i ∈ s, f i : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) =
      ∏ i ∈ s, (f i : ArithmeticFunction ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intCoe_one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, intCoe_mul, ih]

/-- Reindex an Euler product over the finite places of `ℚ` by rational primes and cast it to `ℂ`. -/
lemma cast_eulerProduct (A : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ)
    (hA : ∀ v, PowerSeries.constantCoeff (A v) = 1)
    (B : Nat.Primes → PowerSeries ℂ) (hB : ∀ p, PowerSeries.constantCoeff (B p) = 1)
    (hAB : ∀ v, PowerSeries.map (Int.castRingHom ℂ) (A v) =
      B (Rat.HeightOneSpectrum.primesEquiv v)) :
    ((eulerProduct fun v => ofPowerSeries (Rat.HeightOneSpectrum.primesEquiv v).val (A v) :
        ArithmeticFunction ℤ) : ArithmeticFunction ℂ) =
      eulerProduct fun p : Nat.Primes => ofPowerSeries (p : ℕ) (B p) := by
  classical
  set e : HeightOneSpectrum (𝓞 ℚ) ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv with he
  let P := fun w : HeightOneSpectrum (𝓞 ℚ) => (e w).val
  have hP : Function.Injective P := Subtype.val_injective.comp e.injective
  let : Northcott P := ⟨fun m => (Set.finite_Iic m).preimage hP.injOn⟩
  let Q := fun p : Nat.Primes => (p : ℕ)
  have hQ : Function.Injective Q := Subtype.val_injective
  let : Northcott Q := ⟨fun m => (Set.finite_Iic m).preimage hQ.injOn⟩
  ext n
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (tendsTo_eulerProduct_ofPowerSeries P A hA n)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (tendsTo_eulerProduct_ofPowerSeries Q B hB n)
  let T := t₀ ∪ s₀.map e.toEmbedding
  let s := T.map e.symm.toEmbedding
  have hs : s₀ ≤ s := by
    intro v hv
    refine Finset.mem_map.mpr ⟨e v, Finset.mem_union_right _ (Finset.mem_map_of_mem _ hv), ?_⟩
    simp
  rw [intCoe_apply, ← hs₀ s hs, ← ht₀ T Finset.subset_union_left, ← intCoe_apply, cast_prod,
    Finset.prod_map]
  congr 1
  apply Finset.prod_congr rfl
  intro p _
  have h1 : 1 < (e (e.symm p)).val := (e (e.symm p)).property.one_lt
  simp only [Equiv.coe_toEmbedding]
  rw [cast_ofPowerSeries h1, hAB]
  simp [Q]


open WeierstrassCurve OMA.LInv

lemma residue_card_eq (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v).val := by
  let p := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact p.val.Prime := ⟨p.property⟩
  let e := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  let f := (IsLocalRing.ResidueField.mapEquiv e.toRingEquiv).trans
    (PadicInt.residueField (p := p.val))
  rw [Nat.card_congr f.toEquiv, Nat.card_eq_fintype_card, ZMod.card]


lemma card_point_map_equiv {F F' : Type*} [Field F] [Field F'] (V : WeierstrassCurve F)
    (f : F ≃+* F') :
    Nat.card (V.map (f : F →+* F')).toAffine.Point = Nat.card V.toAffine.Point := by
  have hf : Function.Injective (f : F →+* F') := f.injective
  let g : V.toAffine.Point → (V.map (f : F →+* F')).toAffine.Point := fun P =>
    match P with
    | .zero => .zero
    | .some x y h => .some _ _ ((Affine.map_nonsingular (W := V) hf x y).mpr h)
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hxy
    · rfl
    · simp [g] at hxy
    · simp [g] at hxy
    · simp only [g, Affine.Point.some.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      obtain rfl := hf h1
      obtain rfl := hf h2
      rfl
  · rintro (_ | ⟨X, Y, h⟩)
    · exact ⟨.zero, rfl⟩
    · have hX : (f : F →+* F') (f.symm X) = X := f.apply_symm_apply X
      have hY : (f : F →+* F') (f.symm Y) = Y := f.apply_symm_apply Y
      have h' : V.toAffine.Nonsingular (f.symm X) (f.symm Y) := by
        rw [← Affine.map_nonsingular (W := V) hf, hX, hY]
        exact h
      refine ⟨.some _ _ h', ?_⟩
      simp only [g, Affine.Point.some.injEq]
      exact ⟨hX, hY⟩

/-- At a prime of good reduction for an integral model `W`, the local polynomial is
`1 - a X + p X ^ 2` with `a = p + 1 - #W(𝔽_p)`. -/
lemma localPolynomial_good (W : WeierstrassCurve ℤ) (v : HeightOneSpectrum (𝓞 ℚ))
    (hp : ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ W.Δ)) :
    ((W.map (Int.castRingHom ℚ)).baseChange (v.adicCompletion ℚ)).localPolynomial
        (v.adicCompletionIntegers ℚ) =
      1 - Polynomial.C (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) + 1 -
        (Nat.card ((W.map (Int.castRingHom
          (ZMod (Rat.HeightOneSpectrum.primesEquiv v : ℕ)))).toAffine.Point) : ℤ)) *
          Polynomial.X +
        Polynomial.C (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ)) * Polynomial.X ^ 2 := by
  classical
  set R := v.adicCompletionIntegers ℚ
  set K := v.adicCompletion ℚ
  set p := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.property⟩
  let k := IsLocalRing.ResidueField R
  let eR := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  let fk : k ≃+* ZMod (p : ℕ) := (IsLocalRing.ResidueField.mapEquiv eR.toRingEquiv).trans
    (PadicInt.residueField (p := (p : ℕ)))
  set EK := (W.map (Int.castRingHom ℚ)).baseChange K
  set WR := W.map (Int.castRingHom R)
  have hK : EK = WR.baseChange K := by
    simp only [EK, WR, baseChange, WeierstrassCurve.map_map]
    congr 1
    exact Subsingleton.elim _ _
  -- the discriminant is a unit
  have hunit : IsUnit WR.Δ := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    intro h0
    have : fk (IsLocalRing.residue R WR.Δ) = (W.Δ : ZMod (p : ℕ)) := by
      simp only [WR, map_Δ, eq_intCast, map_intCast]
    rw [h0, _root_.map_zero, eq_comm, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    exact hp this
  have hint : IsIntegral R EK := ⟨⟨WR, hK⟩⟩
  have hΔK : EK.Δ = algebraMap R K WR.Δ := by rw [hK, baseChange, map_Δ]
  have hvK : (IsDiscreteValuationRing.maximalIdeal R).valuation K EK.Δ = 1 := by
    rw [hΔK]
    exact val_unit_eq_one R hunit.unit
  have hΔne : EK.Δ ≠ 0 := by
    intro h; rw [h, _root_.map_zero] at hvK; exact zero_ne_one hvK
  have hmin : IsMinimal R EK := by
    refine ⟨⟨by simpa using hint, fun j _ _ => ?_⟩⟩
    have h1 : (valuation_Δ_aux R ((1 : VariableChange K) • EK) : WithZero (Multiplicative ℤ)) = 1 := by
      rw [one_smul, valuation_Δ_aux_eq_of_isIntegral, hvK]
    show valuation_Δ_aux R (j • EK) ≤ valuation_Δ_aux R ((1 : VariableChange K) • EK)
    rw [← Subtype.coe_le_coe, h1]
    exact (valuation_Δ_aux R (j • EK)).2
  have hgoodK : EK.HasGoodReduction R := ⟨hvK⟩
  -- the chosen minimal model
  set M := EK.minimal R
  have hM : M = (EK.exists_isMinimal R).choose • EK := rfl
  obtain ⟨D', hD'⟩ := exists_lift R _ hM hΔne
  rw [← hD'] at hM
  have hvM := val_Δ_eq R _ hM
  have hgoodM : M.HasGoodReduction R := ⟨hvM.trans hvK⟩
  have hred := reduction_smul R D' hM
  have hell : (EK.reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).mp hgoodK
  have hmodel : integralModel R EK = WR := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    show (integralModel R EK).map (algebraMap R K) = WR.map (algebraMap R K)
    have e₁ := baseChange_integralModel_eq R EK
    simp only [baseChange] at e₁ hK
    rw [e₁]
    exact hK
  have hredK : EK.reduction R = W.map (Int.castRingHom k) := by
    simp only [reduction, hmodel, WR, WeierstrassCurve.map_map]
    congr 1
  have hZ : W.map (Int.castRingHom (ZMod (p : ℕ))) = (W.map (Int.castRingHom k)).map (fk : k →+* ZMod (p : ℕ)) := by
    rw [WeierstrassCurve.map_map]
    congr 1
    exact Subsingleton.elim _ _
  have hcard : Nat.card (M.reduction R).toAffine.Point =
      Nat.card (W.map (Int.castRingHom (ZMod (p : ℕ)))).toAffine.Point := by
    rw [hred, card_point_smul, hredK, hZ, card_point_map_equiv]
  unfold localPolynomial
  rw [if_pos hgoodM, hcard, residue_card_eq]

lemma int_of_den_dvd (a : ℚ) (n : ℕ) (h : a.den ∣ n) : ∃ z : ℤ, (z : ℚ) = n * a := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨k * a.num, ?_⟩
  push_cast
  rw [mul_comm (a.den : ℚ), mul_assoc, Rat.den_mul_eq_num]

lemma exists_integral_model (E : WeierstrassCurve ℚ) :
    ∃ (W : WeierstrassCurve ℤ) (C : VariableChange ℚ), W.map (Int.castRingHom ℚ) = C • E := by
  set N : ℕ := E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den
  have hN : (N : ℚ) ≠ 0 := by
    simp only [N]; push_cast; positivity
  obtain ⟨z₁, h₁⟩ := int_of_den_dvd E.a₁ N (by simp only [N]; exact Dvd.intro (E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den) (by ring))
  obtain ⟨z₂, h₂⟩ := int_of_den_dvd E.a₂ N (by simp only [N]; exact Dvd.intro (E.a₁.den * E.a₃.den * E.a₄.den * E.a₆.den) (by ring))
  obtain ⟨z₃, h₃⟩ := int_of_den_dvd E.a₃ N (by simp only [N]; exact Dvd.intro (E.a₁.den * E.a₂.den * E.a₄.den * E.a₆.den) (by ring))
  obtain ⟨z₄, h₄⟩ := int_of_den_dvd E.a₄ N (by simp only [N]; exact Dvd.intro (E.a₁.den * E.a₂.den * E.a₃.den * E.a₆.den) (by ring))
  obtain ⟨z₆, h₆⟩ := int_of_den_dvd E.a₆ N (by simp only [N]; exact Dvd.intro (E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den) (by ring))
  let C : VariableChange ℚ := ⟨(Units.mk0 (N : ℚ) hN)⁻¹, 0, 0, 0⟩
  refine ⟨⟨z₁, N * z₂, N ^ 2 * z₃, N ^ 3 * z₄, N ^ 5 * z₆⟩, C, ?_⟩
  have hu : ((C.u⁻¹ : ℚˣ) : ℚ) = N := by simp [C]
  ext
  · simp only [map_a₁, variableChange_a₁, hu, C, eq_intCast]; push_cast; rw [h₁]; ring
  · simp only [map_a₂, variableChange_a₂, hu, C, eq_intCast]; push_cast; rw [h₂]; ring
  · simp only [map_a₃, variableChange_a₃, hu, C, eq_intCast]; push_cast; rw [h₃]; ring
  · simp only [map_a₄, variableChange_a₄, hu, C, eq_intCast]; push_cast; rw [h₄]; ring
  · simp only [map_a₆, variableChange_a₆, hu, C, eq_intCast]; push_cast; rw [h₆]; ring

lemma localPolynomial_coeff_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (V : WeierstrassCurve K) : (V.localPolynomial R).coeff 0 = 1 := by
  unfold localPolynomial
  split_ifs <;> simp

end OMA.EP

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1.H2 := by
  classical
  intro E _
  open OMA.EP OMA.LInv WeierstrassCurve IsDedekindDomain NumberField ArithmeticFunction Filter in
  obtain ⟨W, C, hW⟩ := exists_integral_model E
  set e : HeightOneSpectrum (𝓞 ℚ) ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv with he
  set E' := W.map (Int.castRingHom ℚ)
  have hWΔ : W.Δ ≠ 0 := by
    intro h
    have : E'.Δ = 0 := by simp [E', map_Δ, h]
    rw [hW, variableChange_Δ] at this
    exact (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) E.isUnit_Δ.ne_zero) this
  have hL : E.LFunction = E'.LFunction := by
    rw [show E' = C • E from hW]
    exact (LFunction_smul E C).symm
  let LP : HeightOneSpectrum (𝓞 ℚ) → Polynomial ℤ := fun v =>
    (E'.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ)
  let Q : Nat.Primes → Polynomial ℂ := fun p => (LP (e.symm p)).map (Int.castRingHom ℂ)
  refine ⟨W, Q, hWΔ, ?_, ?_, ?_⟩
  · intro p
    simp only [Q, Polynomial.coeff_map, LP, localPolynomial_coeff_zero, map_one]
  · let A := fun v : HeightOneSpectrum (𝓞 ℚ) =>
      (E'.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
    have hA (v) : PowerSeries.constantCoeff (A v) = 1 := by
      simp [A, WeierstrassCurve.localPowerSeries]
    have hE' : E'.LFunction = eulerProduct (fun v => ofPowerSeries (e v).val (A v)) := by
      unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor
      simp only [residue_card_eq, A, e]
    have hLP0 (v) : PowerSeries.constantCoeff (LP v : PowerSeries ℤ) = 1 := by
      rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero]
    rw [hL, hE']
    apply cast_eulerProduct A hA
    · intro p
      simp
    · intro v
      simp only [A, WeierstrassCurve.localPowerSeries]
      rw [map_invOfUnit_one _ (hLP0 v)]
      simp only [Q, Polynomial.polynomial_map_coe]
      rw [← he, Equiv.symm_apply_apply]
  · rw [Filter.eventually_cofinite]
    apply Set.Finite.subset ((W.Δ.natAbs.divisors.finite_toSet).preimage
      (Subtype.val_injective (p := Nat.Prime)).injOn)
    intro (p : Nat.Primes) hp
    have hp' : ¬ _ := hp
    show (p : ℕ) ∈ (W.Δ.natAbs.divisors : Set ℕ)
    rw [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, Int.natAbs_ne_zero.mpr hWΔ⟩
    by_contra hdvd
    apply hp'
    have hnd : ¬ (((e (e.symm p) : ℕ) : ℤ) ∣ W.Δ) := by
      rw [Equiv.apply_symm_apply]
      intro h
      exact hdvd (Int.natCast_dvd.mp h)
    have := localPolynomial_good W (e.symm p) hnd
    rw [← he, Equiv.apply_symm_apply] at this
    show Polynomial.map (Int.castRingHom ℂ) (LP (e.symm p)) = _
    simp only [LP, E']
    rw [this]
    simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul]
