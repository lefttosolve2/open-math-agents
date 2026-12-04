import OMAStatements.S_mo_303432

noncomputable section

namespace OMA.S_mo_303432

open Matrix

private theorem scalar_of_trace_annihilator {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [CommRing R] (M : Matrix ι ι R) :
    (∀ X : Matrix ι ι R, X.trace = 0 → (X * M).trace = 0) ↔
      ∃ a : R, M = a • (1 : Matrix ι ι R) := by
  constructor
  · intro h
    let k : ι := Classical.choice ‹Nonempty ι›
    refine ⟨M k k, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst j
      have this := h (single i i (1 : R) - single k k 1) (by simp [trace_sub])
      rw [sub_mul, trace_sub, trace_single_mul, trace_single_mul, one_smul, one_smul] at this
      simpa using sub_eq_zero.mp this
    · have this := h (single j i (1 : R)) (by simp [trace_single_eq_of_ne, Ne.symm hij])
      rw [trace_single_mul, one_smul] at this
      simpa [Matrix.one_apply_ne hij] using this
  · rintro ⟨a, rfl⟩ X hX
    rw [Matrix.mul_smul, mul_one, trace_smul, hX, smul_zero]

variable {R : Type*} [CommRing R]

private theorem trace_pairing_moment {ι : Type*} [Fintype ι]
    (A B X : Matrix ι ι R) :
    skForm (X * A) (-(B * X)) A B = 2 * (X * (A * B)).trace := by
  rw [skForm, mul_neg, sub_neg_eq_add, trace_add, trace_mul_cycle', mul_assoc, two_mul]

private theorem skForm_alt {ι : Type*} [Fintype ι] (A B : Matrix ι ι R) :
    skForm A B A B = 0 := by simp [skForm]

private theorem skForm_left_nondegenerate {ι : Type*} [Fintype ι] (A B : Matrix ι ι R)
    (h : ∀ A' B', skForm A B A' B' = 0) : A = 0 ∧ B = 0 := by
  constructor
  · apply Matrix.ext_iff_trace_mul_right.mpr
    intro X
    simpa [skForm] using h 0 X
  · apply Matrix.ext_iff_trace_mul_left.mpr
    intro X
    simpa [skForm] using h X 0

private theorem moment_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℂ) :
    (∀ X : Matrix ι ι ℂ, X.trace = 0 →
      (1 / 2 : ℂ) * skForm (X * A) (-(B * X)) A B = 0) ↔
      ∃ t : ℂ, A * B = t • (1 : Matrix ι ι ℂ) := by
  rw [← scalar_of_trace_annihilator]
  have hhalf (x : ℂ) : (1 / 2 : ℂ) * (2 * x) = x := by
    rw [← mul_assoc]
    norm_num
  simp only [trace_pairing_moment, hhalf]

private theorem small_chart {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι R} {lam : R} (hA : IsUnit A.det) :
    A * B = lam • (1 : Matrix ι ι R) ↔ B = lam • A⁻¹ := by
  constructor
  · intro h
    calc
      B = A⁻¹ * (A * B) := (Matrix.nonsing_inv_mul_cancel_left A B hA).symm
      _ = lam • A⁻¹ := by rw [h, Matrix.mul_smul, mul_one]
  · intro h
    rw [h, Matrix.mul_smul, Matrix.mul_nonsing_inv A hA]

private theorem large_chart [Algebra ℂ R]
    (A₀ A₁ : Matrix (Fin 4) (Fin 2) R) (B₀ B₁ : Matrix (Fin 2) (Fin 4) R)
    (lam : R) (h : A₀ * B₀ + A₁ * B₁ = lam • (1 : Matrix (Fin 4) (Fin 4) R))
    (hC : IsUnit (B₀ * A₀).det) (hD : IsUnit (B₁ * A₀).det) :
    lam = 0 ∧ A₁ = -(A₀ * (B₀ * A₀) * (B₁ * A₀)⁻¹) ∧
      B₁ = (B₁ * A₀) * (B₀ * A₀)⁻¹ * B₀ := by
  let C := B₀ * A₀
  let D := B₁ * A₀
  let P := A₀ * C⁻¹ * B₀
  have hC₁ : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv _ hC
  have hC₂ : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul _ hC
  have hD₁ : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv _ hD
  have hD₂ : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul _ hD
  have hTrace : P.trace = (2 : R) := by
    change (A₀ * C⁻¹ * B₀).trace = _
    rw [Matrix.trace_mul_comm (A₀ * C⁻¹) B₀, ← Matrix.mul_assoc]
    change (C * C⁻¹).trace = _
    rw [hC₁, Matrix.trace_fin_two]
    norm_num
  have hPA : P * A₀ = A₀ := by
    calc
      P * A₀ = A₀ * (C⁻¹ * C) := by simp [P, C, Matrix.mul_assoc]
      _ = A₀ := by rw [hC₂, Matrix.mul_one]
  have hAD : A₀ * C + A₁ * D = lam • A₀ := by
    simpa [C, D, Matrix.add_mul, Matrix.mul_assoc, Matrix.smul_mul] using
      congrArg (fun M : Matrix (Fin 4) (Fin 4) R => M * A₀) h
  have hA₁ : A₁ = A₀ * ((lam • (1 : Matrix (Fin 2) (Fin 2) R) - C) * D⁻¹) := by
    have hAD' : A₁ * D = A₀ * (lam • (1 : Matrix (Fin 2) (Fin 2) R) - C) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, eq_sub_iff_add_eq, add_comm]
      exact hAD
    calc
      A₁ = (A₁ * D) * D⁻¹ := by rw [Matrix.mul_assoc, hD₁, Matrix.mul_one]
      _ = A₀ * ((lam • 1 - C) * D⁻¹) := by rw [hAD', Matrix.mul_assoc]
  have hPA₁ : P * A₁ = A₁ := by
    calc
      P * A₁ = P * (A₀ * ((lam • (1 : Matrix (Fin 2) (Fin 2) R) - C) * D⁻¹)) := by rw [← hA₁]
      _ = A₁ := by rw [← Matrix.mul_assoc, hPA, ← hA₁]
  have hlamP : lam • P = lam • (1 : Matrix (Fin 4) (Fin 4) R) := by
    calc
      lam • P = P * (lam • (1 : Matrix (Fin 4) (Fin 4) R)) := by rw [Matrix.mul_smul, Matrix.mul_one]
      _ = lam • (1 : Matrix (Fin 4) (Fin 4) R) := by
        rw [← h, Matrix.mul_add, ← Matrix.mul_assoc, hPA, ← Matrix.mul_assoc, hPA₁, h]
  have hlam2 : lam * 2 = lam * 4 := by
    have ht := congrArg Matrix.trace hlamP
    rw [trace_smul, trace_smul, hTrace, trace_one] at ht
    simpa using ht
  have htwo : IsUnit (2 : R) := by
    have hc : IsUnit (2 : ℂ) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using hc.map (algebraMap ℂ R)
  have hlam : lam = 0 := by
    have hz : lam * 2 = 0 := by linear_combination -hlam2
    exact htwo.mul_right_cancel (hz.trans (zero_mul (2 : R)).symm)
  have hNegA₁ : A₁ = -(A₀ * C * D⁻¹) := by
    rw [hA₁, hlam, zero_smul, zero_sub, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc]
  have hZero : A₀ * (B₀ - (C * D⁻¹) * B₁) = 0 := by
    simpa [hNegA₁, hlam, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc, sub_eq_add_neg] using h
  have hB : B₀ - (C * D⁻¹) * B₁ = 0 := by
    have hh := congrArg (fun M => (C⁻¹ * B₀) * M) hZero
    rw [Matrix.mul_zero, ← Matrix.mul_assoc, Matrix.mul_assoc C⁻¹ B₀, hC₂, Matrix.one_mul] at hh
    exact hh
  have hB₁ : B₁ = D * C⁻¹ * B₀ := by
    calc
      B₁ = D * (D⁻¹ * B₁) := by rw [← Matrix.mul_assoc, hD₁, Matrix.one_mul]
      _ = D * (C⁻¹ * ((C * D⁻¹) * B₁)) := by
        rw [Matrix.mul_assoc C D⁻¹ B₁, ← Matrix.mul_assoc C⁻¹ C, hC₂, Matrix.one_mul]
      _ = D * (C⁻¹ * B₀) := congrArg (fun X => D * (C⁻¹ * X)) (sub_eq_zero.mp hB).symm
      _ = D * C⁻¹ * B₀ := (Matrix.mul_assoc D C⁻¹ B₀).symm
  exact ⟨hlam, hNegA₁, hB₁⟩

@[simp] private theorem evaluate_X [Algebra ℂ R] (p : MomentPoint R) (c : Coordinate) :
    evaluate p (takeClass (MvPolynomial.X c)) = val p c := by
  change (Ideal.Quotient.lift momentIdeal (MvPolynomial.aeval (val p)).toRingHom _)
    (Ideal.Quotient.mk momentIdeal (MvPolynomial.X c)) = val p c
  rw [Ideal.Quotient.lift_mk]
  exact MvPolynomial.aeval_X _ _

private def invariantLambda : invariants :=
  ⟨takeClass (MvPolynomial.X Coordinate.scalar), by
    intro S _ _ p g
    rw [evaluate_X, evaluate_X]
    rfl⟩

private theorem map_scalar_matrix {S n : Type*} [CommRing S] [DecidableEq n]
    (f : R →+* S) (r : R) :
    (r • (1 : Matrix n n R)).map f = (f r) • (1 : Matrix n n S) := by
  ext i j
  by_cases h : i = j <;> simp [h]

private def universalPoint : MomentPoint MomentRing where
  A := genericA.map takeClass
  B := genericB.map takeClass
  lam0 := takeClass (MvPolynomial.X Coordinate.scalar)
  equation := by
    have ht : momentEquation.map takeClass = 0 := by
      ext i j
      change Ideal.Quotient.mk momentIdeal (momentEquation i j) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(i,j), rfl⟩)
    rw [momentEquation, Matrix.map_sub takeClass (map_sub takeClass), Matrix.map_mul] at ht
    have hm := map_scalar_matrix (n := Fin 4) takeClass.toRingHom
      (MvPolynomial.X Coordinate.scalar)
    change _ = _ at hm
    rw [show ((MvPolynomial.X Coordinate.scalar : Polynomials) •
      (1 : Matrix (Fin 4) (Fin 4) Polynomials)).map takeClass =
      takeClass (MvPolynomial.X Coordinate.scalar) • 1 from hm] at ht
    exact sub_eq_zero.mp ht

private theorem evaluate_universalPoint : evaluate universalPoint = AlgHom.id ℂ MomentRing := by
  apply Ideal.Quotient.algHom_ext ℂ
  apply MvPolynomial.algHom_ext
  intro k
  change evaluate universalPoint (takeClass (MvPolynomial.X k)) = takeClass (MvPolynomial.X k)
  rw [evaluate_X]
  cases k <;> rfl

private def MomentPoint.map {S : Type*} [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (p : MomentPoint R) : MomentPoint S where
  A := p.A.map f
  B := p.B.map f
  lam0 := f p.lam0
  equation := by
    rw [← Matrix.map_mul, p.equation]
    exact map_scalar_matrix f.toRingHom p.lam0

private theorem evaluate_map {S : Type*} [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (p : MomentPoint R) : evaluate (p.map f) = f.comp (evaluate p) := by
  apply Ideal.Quotient.algHom_ext ℂ
  apply MvPolynomial.algHom_ext
  intro c
  change evaluate (p.map f) (takeClass (MvPolynomial.X c)) =
    f (evaluate p (takeClass (MvPolynomial.X c)))
  rw [evaluate_X, evaluate_X]
  cases c <;> rfl

private theorem evaluate_A [Algebra ℂ R] (p : MomentPoint R) :
    universalPoint.A.map (evaluate p) = p.A := by
  ext i j
  exact evaluate_X p (.a i j)

private theorem evaluate_B [Algebra ℂ R] (p : MomentPoint R) :
    universalPoint.B.map (evaluate p) = p.B := by
  ext i j
  exact evaluate_X p (.b i j)

private def invariantDetA : invariants :=
  ⟨universalPoint.A.det, by
    intro S _ _ p g
    have h (q : MomentPoint S) : evaluate q universalPoint.A.det = q.A.det := by
      calc
        evaluate q universalPoint.A.det = (universalPoint.A.map (evaluate q)).det :=
          RingHom.map_det (evaluate q).toRingHom _
        _ = q.A.det := congrArg Matrix.det (evaluate_A q)
    rw [h, h]
    simp [MomentPoint.act, Matrix.det_mul]⟩

private def invariantBA (i j : Fin 4) : invariants :=
  ⟨(universalPoint.B * universalPoint.A) i j, by
    intro S _ _ p g
    have hg := congrArg (fun g' : Matrix.SpecialLinearGroup (Fin 4) S =>
      (g' : Matrix (Fin 4) (Fin 4) S)) (inv_mul_cancel g)
    have hBA : (p.act g).B * (p.act g).A = p.B * p.A := by
      simp only [MomentPoint.act, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (↑g⁻¹ : Matrix (Fin 4) (Fin 4) S),
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
      simp
    have h (q : MomentPoint S) :
        (evaluate q) ((universalPoint.B * universalPoint.A) i j) = (q.B * q.A) i j := by
      change ((universalPoint.B * universalPoint.A).map (evaluate q)) i j = _
      rw [Matrix.map_mul, evaluate_A, evaluate_B]
    rw [h, h, hBA]⟩

private theorem same_momentPoint {p q : MomentPoint R}
    (hA : p.A = q.A) (hB : p.B = q.B) (ht : p.lam0 = q.lam0) : p = q := by
  cases p
  cases q
  cases hA
  cases hB
  cases ht
  rfl

private def smallDiagonal (t : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal (Fin.cons t (fun _ : Fin 3 => 1))

@[simp] private theorem smallDiagonal_det (t : R) : (smallDiagonal t).det = t := by
  simp [smallDiagonal, Matrix.det_diagonal, Fin.prod_univ_succ]

private def smallSection (t z : R) (ht : IsUnit t) : MomentPoint R where
  A := smallDiagonal t
  B := z • (smallDiagonal t)⁻¹
  lam0 := z
  equation := (small_chart (by simpa using ht)).mpr rfl

private theorem smallOrbit (p : MomentPoint R) (hp : IsUnit p.A.det) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 4) R,
        (smallSection p.A.det p.lam0 hp).act g = p := by
  let u := smallDiagonal p.A.det
  have hu : IsUnit u.det := by simpa [u] using hp
  have huProd : u.det * (u⁻¹).det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using
      congrArg Matrix.det (Matrix.mul_nonsing_inv u hu)
  have hg : (p.A * u⁻¹).det = 1 := by
    rw [Matrix.det_mul, ← smallDiagonal_det p.A.det]
    exact huProd
  let g : Matrix.SpecialLinearGroup (Fin 4) R := ⟨p.A * u⁻¹, hg⟩
  refine ⟨g, ?_⟩
  let q := (smallSection p.A.det p.lam0 hp).act g
  have hA : q.A = p.A := by
    change (p.A * u⁻¹) * u = p.A
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul u hu, Matrix.mul_one]
  refine same_momentPoint hA ?_ rfl
  have hq : IsUnit q.A.det := by rwa [hA]
  rw [(small_chart hq).mp q.equation, (small_chart hp).mp p.equation, hA]
  rfl

private abbrev invInclusion : invariants →ₐ[ℂ] MomentRing := invariants.val

private abbrev AmbientAway (s : invariants) := Localization.Away (invInclusion s)

private def localInclusion (s : invariants) : Localization.Away s →ₐ[ℂ] AmbientAway s :=
  IsLocalization.Away.mapₐ _ _ invInclusion s

private theorem localInclusion_injective (s : invariants) :
    Function.Injective (localInclusion s) :=
  IsLocalization.Away.mapₐ_injective_of_injective s Subtype.val_injective

@[simp] private theorem localInclusion_algebraMap (s r : invariants) :
    localInclusion s (algebraMap invariants (Localization.Away s) r) =
      algebraMap MomentRing (AmbientAway s) (invInclusion r) := by
  unfold localInclusion IsLocalization.Away.mapₐ IsLocalization.Away.map
  exact IsLocalization.map_eq (M := Submonoid.powers s)
    (T := Submonoid.powers (invInclusion s)) (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩) r

@[simp] private theorem eval_param_det [Algebra ℂ R] (p : MomentPoint R) :
    evaluate p (invInclusion invariantDetA) = p.A.det := by
  change evaluate p universalPoint.A.det = _
  rw [show evaluate p universalPoint.A.det = (universalPoint.A.map (evaluate p)).det from
    RingHom.map_det (evaluate p).toRingHom _, evaluate_A]

@[simp] private theorem eval_param_lambda [Algebra ℂ R] (p : MomentPoint R) :
    evaluate p (invInclusion invariantLambda) = p.lam0 := evaluate_X p .scalar

private theorem pointwise_equality_after_map {S : Type*} [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (f : R →ₐ[ℂ] S) (p : MomentPoint R) (a : invariants) :
    evaluate (p.map f) (invInclusion a) = f (evaluate p (invInclusion a)) := by
  rw [evaluate_map]
  rfl

private theorem equal_small_points [Algebra ℂ R] (p q : MomentPoint R) (hp : IsUnit p.A.det)
    (hA : p.A = q.A) (hL : p.lam0 = q.lam0) : p = q := by
  refine same_momentPoint hA ?_ hL
  have hq : IsUnit q.A.det := by rwa [← hA]
  rw [(small_chart hp).mp p.equation, (small_chart hq).mp q.equation, hA, hL]

private abbrev SmallPolys := MvPolynomial (Fin 2) ℂ
private abbrev smallDenom : SmallPolys := MvPolynomial.X 0
private abbrev SmallParams := Localization.Away smallDenom
private abbrev SmallQuotient := Localization.Away invariantDetA

private def smallParam (i : Fin 2) : SmallParams :=
  algebraMap SmallPolys SmallParams (MvPolynomial.X i)

private def smallUniversalSection : MomentPoint SmallParams :=
  smallSection (smallParam 0) (smallParam 1)
    (IsLocalization.Away.algebraMap_isUnit smallDenom)

private def smallRestrict : invariants →ₐ[ℂ] SmallParams :=
  (evaluate smallUniversalSection).comp invInclusion

@[simp] private theorem smallRestrict_det : smallRestrict invariantDetA = smallParam 0 := by
  change evaluate smallUniversalSection (invInclusion invariantDetA) = smallParam 0
  rw [eval_param_det]
  exact smallDiagonal_det _

@[simp] private theorem smallRestrict_lam : smallRestrict invariantLambda = smallParam 1 := by
  change evaluate smallUniversalSection (invInclusion invariantLambda) = smallParam 1
  exact eval_param_lambda _

private def smallToParams : SmallQuotient →ₐ[ℂ] SmallParams :=
  IsLocalization.Away.liftAlgHom invariantDetA
    (f := smallRestrict) (by rw [smallRestrict_det]; exact IsLocalization.Away.algebraMap_isUnit smallDenom)

private def smallFromPoly : SmallPolys →ₐ[ℂ] SmallQuotient :=
  MvPolynomial.aeval ![algebraMap invariants SmallQuotient invariantDetA,
    algebraMap invariants SmallQuotient invariantLambda]

private def smallFromParams : SmallParams →ₐ[ℂ] SmallQuotient :=
  IsLocalization.Away.liftAlgHom smallDenom (f := smallFromPoly) (by
    have h : smallFromPoly smallDenom = algebraMap invariants SmallQuotient invariantDetA := by
      simp [smallFromPoly]
    rw [h]
    exact IsLocalization.Away.algebraMap_isUnit invariantDetA)

@[simp] private theorem smallToParams_mk (r : invariants) :
    smallToParams (algebraMap invariants SmallQuotient r) = smallRestrict r := by
  simp [smallToParams]

@[simp] private theorem smallFromParams_X (i : Fin 2) :
    smallFromParams (smallParam i) = ![algebraMap invariants SmallQuotient invariantDetA,
      algebraMap invariants SmallQuotient invariantLambda] i := by
  simp [smallFromParams, smallParam, smallFromPoly]

private theorem smallToFrom : smallToParams.comp smallFromParams = AlgHom.id ℂ SmallParams := by
  apply Localization.algHom_ext (Submonoid.powers smallDenom)
  apply MvPolynomial.algHom_ext
  intro i
  change smallToParams (smallFromParams (smallParam i)) = smallParam i
  fin_cases i <;> simp

private theorem map_smallDiagonal {S : Type*} [CommRing S] (f : R →+* S) (t : R) :
    (smallDiagonal t).map f = smallDiagonal (f t) := by
  ext i j
  by_cases h : i = j
  · subst j
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [smallDiagonal]
  · simp [smallDiagonal, Matrix.diagonal_apply_ne _ h]

private theorem smallFromTo : smallFromParams.comp smallToParams = AlgHom.id ℂ SmallQuotient := by
  apply Localization.algHom_ext (Submonoid.powers invariantDetA)
  ext r
  change smallFromParams (smallToParams (algebraMap invariants SmallQuotient r)) =
    algebraMap invariants SmallQuotient r
  rw [smallToParams_mk]
  apply localInclusion_injective invariantDetA
  rw [localInclusion_algebraMap]
  let S := AmbientAway invariantDetA
  let φ : MomentRing →ₐ[ℂ] S := Algebra.algHom ℂ MomentRing S
  let p : MomentPoint S := universalPoint.map φ
  let m : SmallParams →ₐ[ℂ] S := (localInclusion invariantDetA).comp smallFromParams
  have hpEval : evaluate p = φ := by
    dsimp only [p]
    rw [evaluate_map, evaluate_universalPoint, AlgHom.comp_id]
  have hpDet : p.A.det = φ (invInclusion invariantDetA) := by
    rw [← eval_param_det, hpEval]
  have hpLam : p.lam0 = φ (invInclusion invariantLambda) := by
    rw [← eval_param_lambda, hpEval]
  have hpUnit : IsUnit p.A.det := by
    rw [hpDet]
    exact IsLocalization.Away.algebraMap_isUnit (invInclusion invariantDetA)
  have hmt : m (smallParam 0) = p.A.det := by
    have h : m (smallParam 0) = φ (invInclusion invariantDetA) := by
      change localInclusion invariantDetA (smallFromParams (smallParam 0)) = _
      rw [smallFromParams_X]
      exact localInclusion_algebraMap invariantDetA invariantDetA
    exact h.trans hpDet.symm
  have hmz : m (smallParam 1) = p.lam0 := by
    have h : m (smallParam 1) = φ (invInclusion invariantLambda) := by
      change localInclusion invariantDetA (smallFromParams (smallParam 1)) = _
      rw [smallFromParams_X]
      exact localInclusion_algebraMap invariantDetA invariantLambda
    exact h.trans hpLam.symm
  have hsection : smallUniversalSection.map m = smallSection p.A.det p.lam0 hpUnit := by
    apply equal_small_points
    · change IsUnit ((smallDiagonal (smallParam 0)).map m).det
      rw [show (smallDiagonal (smallParam 0)).map m = smallDiagonal (m (smallParam 0)) from
        map_smallDiagonal m.toRingHom _, smallDiagonal_det, hmt]
      exact hpUnit
    · change (smallDiagonal (smallParam 0)).map m = smallDiagonal p.A.det
      exact (map_smallDiagonal m.toRingHom _).trans (congrArg smallDiagonal hmt)
    · exact hmz
  obtain ⟨g, hg⟩ := smallOrbit p hpUnit
  change m (smallRestrict r) = φ (invInclusion r)
  calc
    m (smallRestrict r) = evaluate (smallUniversalSection.map m) (invInclusion r) :=
      (pointwise_equality_after_map m smallUniversalSection r).symm
    _ = evaluate p (invInclusion r) := by
      rw [hsection]
      exact (r.property S _ g).symm.trans (congrArg (fun q => evaluate q (invInclusion r)) hg)
    _ = φ (invInclusion r) := by rw [hpEval]

private def smallEquiv : SmallQuotient ≃ₐ[ℂ] SmallParams :=
  AlgEquiv.ofAlgHom smallToParams smallFromParams smallToFrom smallFromTo

private abbrev firstHalf : Fin 2 → Fin 4 := Fin.castAdd 2
private abbrev secondHalf : Fin 2 → Fin 4 := Fin.natAdd 2

private def firstColumns (A : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 2) R :=
  A.submatrix id firstHalf

private def secondColumns (A : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 2) R :=
  A.submatrix id secondHalf

private def firstRows (B : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 2) (Fin 4) R :=
  B.submatrix firstHalf id

private def secondRows (B : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 2) (Fin 4) R :=
  B.submatrix secondHalf id

private def joinColumns {ι : Type*} (A B : Matrix ι (Fin 2) R) : Matrix ι (Fin 4) R :=
  fun i => Fin.append (A i) (B i)

private def joinRows {ι : Type*} (A B : Matrix (Fin 2) ι R) : Matrix (Fin 4) ι R :=
  Fin.append A B

@[simp] private theorem joinRows_first {ι : Type*} (A B : Matrix (Fin 2) ι R)
    (k : Fin 2) (j : ι) : joinRows A B (firstHalf k) j = A k j :=
  congrFun (Fin.append_left A B k) j

@[simp] private theorem joinRows_second {ι : Type*} (A B : Matrix (Fin 2) ι R)
    (k : Fin 2) (j : ι) : joinRows A B (secondHalf k) j = B k j :=
  congrFun (Fin.append_right A B k) j

@[simp] private theorem firstColumns_join (A B : Matrix (Fin 4) (Fin 2) R) :
    firstColumns (joinColumns A B) = A := by ext i j; simp [firstColumns, joinColumns]

@[simp] private theorem secondColumns_join (A B : Matrix (Fin 4) (Fin 2) R) :
    secondColumns (joinColumns A B) = B := by
  ext i j
  exact Fin.append_right (A i) (B i) j

@[simp] private theorem firstRows_join (A B : Matrix (Fin 2) (Fin 4) R) :
    firstRows (joinRows A B) = A := by
  ext i j
  exact congrFun (Fin.append_left A B i) j

@[simp] private theorem secondRows_join (A B : Matrix (Fin 2) (Fin 4) R) :
    secondRows (joinRows A B) = B := by
  ext i j
  exact congrFun (Fin.append_right A B i) j

private theorem joinColumns_mul_joinRows {ι κ : Type*}
    (A B : Matrix ι (Fin 2) R) (C D : Matrix (Fin 2) κ R) :
    joinColumns A B * joinRows C D = A * C + B * D := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [Fin.sum_univ_add (a := 2) (b := 2)]
  simp only [joinColumns, Fin.append_left, Fin.append_right, joinRows_first, joinRows_second]

private theorem joinColumns_submatrices (A : Matrix (Fin 4) (Fin 4) R) :
    joinColumns (firstColumns A) (secondColumns A) = A := by
  ext i j
  refine Fin.addCases (m := 2) (n := 2) (fun x => ?_) (fun x => ?_) j
  · exact Fin.append_left _ _ x
  · exact Fin.append_right _ _ x

private theorem joinRows_submatrices (B : Matrix (Fin 4) (Fin 4) R) :
    joinRows (firstRows B) (secondRows B) = B := by
  ext i j
  refine Fin.addCases (m := 2) (n := 2) (fun x => ?_) (fun x => ?_) i
  · exact congrFun (Fin.append_left _ _ x) j
  · exact congrFun (Fin.append_right _ _ x) j

private def paramC (p : MomentPoint R) : Matrix (Fin 2) (Fin 2) R :=
  firstRows p.B * firstColumns p.A

private def paramD (p : MomentPoint R) : Matrix (Fin 2) (Fin 2) R :=
  secondRows p.B * firstColumns p.A

private def makeLargePoint (C D : Matrix (Fin 2) (Fin 2) R) (hD : IsUnit D.det)
    (L : Matrix (Fin 4) (Fin 2) R) (P : Matrix (Fin 2) (Fin 4) R) : MomentPoint R where
  A := joinColumns L (-(L * C * D⁻¹))
  B := joinRows (C * P) (D * P)
  lam0 := 0
  equation := by
    rw [joinColumns_mul_joinRows, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc D⁻¹ D P, Matrix.nonsing_inv_mul D hD, Matrix.one_mul]
    simp

@[simp] private theorem makeLargePoint_C (C D : Matrix (Fin 2) (Fin 2) R)
    (hD : IsUnit D.det) (L : Matrix (Fin 4) (Fin 2) R) (P : Matrix (Fin 2) (Fin 4) R)
    (h : P * L = 1) : paramC (makeLargePoint C D hD L P) = C := by
  simp [paramC, makeLargePoint, Matrix.mul_assoc, h]

@[simp] private theorem makeLargePoint_D (C D : Matrix (Fin 2) (Fin 2) R)
    (hD : IsUnit D.det) (L : Matrix (Fin 4) (Fin 2) R) (P : Matrix (Fin 2) (Fin 4) R)
    (h : P * L = 1) : paramD (makeLargePoint C D hD L P) = D := by
  simp [paramD, makeLargePoint, Matrix.mul_assoc, h]

private theorem largePointDecomp [Algebra ℂ R] (p : MomentPoint R)
    (hC : IsUnit (paramC p).det) (hD : IsUnit (paramD p).det) :
    p = makeLargePoint (paramC p) (paramD p) hD (firstColumns p.A)
      ((paramC p)⁻¹ * firstRows p.B) := by
  have hm := joinColumns_mul_joinRows (firstColumns p.A) (secondColumns p.A)
    (firstRows p.B) (secondRows p.B)
  rw [joinColumns_submatrices, joinRows_submatrices, p.equation] at hm
  obtain ⟨ht, hA, hB⟩ := large_chart (firstColumns p.A) (secondColumns p.A)
    (firstRows p.B) (secondRows p.B) p.lam0 hm.symm hC hD
  change secondColumns p.A = -(firstColumns p.A * paramC p * (paramD p)⁻¹) at hA
  change secondRows p.B = paramD p * (paramC p)⁻¹ * firstRows p.B at hB
  apply same_momentPoint
  · change p.A = joinColumns (firstColumns p.A) (-(_ * _ * _))
    rw [← hA, joinColumns_submatrices]
  · change p.B = joinRows ((paramC p) * ((paramC p)⁻¹ * firstRows p.B))
      ((paramD p) * ((paramC p)⁻¹ * firstRows p.B))
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hC, ← Matrix.mul_assoc, ← hB, joinRows_submatrices]
  · exact ht

private theorem mul_joinColumns {ι κ : Type*} [Fintype κ]
    (M : Matrix ι κ R) (A B : Matrix κ (Fin 2) R) :
    M * joinColumns A B = joinColumns (M * A) (M * B) := by
  ext i j
  refine Fin.addCases (m := 2) (n := 2) (fun k => ?_) (fun k => ?_) j <;>
    simp only [Matrix.mul_apply, joinColumns, Fin.append_left, Fin.append_right]

private theorem joinRows_mul {ι κ : Type*} [Fintype ι]
    (A B : Matrix (Fin 2) ι R) (M : Matrix ι κ R) :
    joinRows A B * M = joinRows (A * M) (B * M) := by
  ext i j
  refine Fin.addCases (m := 2) (n := 2) (fun k => ?_) (fun k => ?_) i <;>
    simp only [joinRows_first, joinRows_second, Matrix.mul_apply]

private def twoRows (L : Matrix (Fin 4) (Fin 2) R) (i j : Fin 4) : Matrix (Fin 2) (Fin 2) R :=
  L.submatrix ![i,j] id

private theorem twoRows_det (L : Matrix (Fin 4) (Fin 2) R) (i j : Fin 4) :
    (twoRows L i j).det = L i 0 * L j 1 - L i 1 * L j 0 := by
  rw [Matrix.det_fin_two]
  rfl

private theorem det_PL (P : Matrix (Fin 2) (Fin 4) R) (L : Matrix (Fin 4) (Fin 2) R) :
    (P * L).det = ∑ i : Fin 4, ∑ j : Fin 4, P 0 i * P 1 j * (twoRows L i j).det := by
  simp only [twoRows_det]
  simp only [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_four]
  ring

private theorem local_pivot [IsLocalRing R] (P : Matrix (Fin 2) (Fin 4) R)
    (L : Matrix (Fin 4) (Fin 2) R) (h : P * L = 1) :
    ∃ i j : Fin 4, i ≠ j ∧ IsUnit (twoRows L i j).det := by
  by_contra! hn
  let I := IsLocalRing.maximalIdeal R
  have hsum : (∑ i : Fin 4, ∑ j : Fin 4, P 0 i * P 1 j * (twoRows L i j).det) ∈ I := by
    apply I.sum_mem
    intro i _
    apply I.sum_mem
    intro j _
    apply I.mul_mem_left
    by_cases he : i = j
    · subst j
      simp [twoRows_det, mul_comm]
    · have ho := hn i j he
      exact not_not.mp (fun hc => ho (IsLocalRing.notMem_maximalIdeal.mp hc))
  rw [← det_PL, h, Matrix.det_one] at hsum
  exact Ideal.IsMaximal.ne_top (show (IsLocalRing.maximalIdeal R).IsMaximal from inferInstance)
    (Ideal.eq_top_of_isUnit_mem I hsum isUnit_one)

private theorem move_two (i j : Fin 4) (h : i ≠ j) :
    ∃ e : Equiv.Perm (Fin 4), e 0 = i ∧ e 1 = j := by
  let s := Equiv.swap (0 : Fin 4) i
  have hs : s 0 = i := Equiv.swap_apply_left _ _
  let k := s.symm j
  have hk : k ≠ 0 := by
    intro hk0
    have he : j = i := by
      have hh := congrArg s hk0
      simpa only [k, Equiv.apply_symm_apply, hs] using hh
    exact h he.symm
  let e := (Equiv.swap (1 : Fin 4) k).trans s
  refine ⟨e, ?_, ?_⟩
  · change s (Equiv.swap 1 k 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (Ne.symm hk), hs]
  · change s (Equiv.swap 1 k 1) = j
    rw [Equiv.swap_apply_left]
    exact s.apply_symm_apply j

private def stdHead : Matrix (Fin 4) (Fin 2) R := joinRows 1 0
private def stdTail : Matrix (Fin 4) (Fin 2) R := joinRows 0 1
private def stdPrj : Matrix (Fin 2) (Fin 4) R := joinColumns 1 0

private def squareBlocks (A B C D : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  joinColumns (joinRows A C) (joinRows B D)

private theorem fromBlocks_squareBlocks (A B C D : Matrix (Fin 2) (Fin 2) R) :
    (squareBlocks A B C D).submatrix
      (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) finSumFinEquiv =
      Matrix.fromBlocks A B C D := by
  have hl (i : Fin 2) : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (.inl i) = firstHalf i := rfl
  have hr (i : Fin 2) : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (.inr i) = secondHalf i := rfl
  ext (i | i) (j | j) <;>
    simp only [Matrix.submatrix_apply, hl, hr, squareBlocks, joinColumns, Fin.append_left,
      Fin.append_right, joinRows_first, joinRows_second, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

private theorem squareBlocks_det_upper (A B D : Matrix (Fin 2) (Fin 2) R) :
    (squareBlocks A B 0 D).det = A.det * D.det := by
  rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4),
    fromBlocks_squareBlocks, Matrix.det_fromBlocks_zero₂₁]

private theorem squareBlocks_det_lower (A C D : Matrix (Fin 2) (Fin 2) R) :
    (squareBlocks A 0 C D).det = A.det * D.det := by
  rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4),
    fromBlocks_squareBlocks, Matrix.det_fromBlocks_zero₁₂]

private theorem mul_stdHead {ι : Type*} (M : Matrix ι (Fin 4) R) :
    M * (stdHead : Matrix (Fin 4) (Fin 2) R) = M.submatrix id firstHalf := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_add (a := 2) (b := 2)]
  simp only [stdHead, joinRows_first, joinRows_second, Matrix.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero, Matrix.submatrix_apply, id_eq]
  simp [Matrix.one_apply]

private theorem stdPrj_mul {ι : Type*} (M : Matrix (Fin 4) ι R) :
    (stdPrj : Matrix (Fin 2) (Fin 4) R) * M = M.submatrix firstHalf id := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_add (a := 2) (b := 2)]
  simp only [stdPrj, joinColumns, Fin.append_left, Fin.append_right, Matrix.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero, Matrix.submatrix_apply, id_eq]
  simp [Matrix.one_apply]

private theorem stdPrj_stdHead : (stdPrj : Matrix (Fin 2) (Fin 4) R) *
    (stdHead : Matrix (Fin 4) (Fin 2) R) = (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [stdPrj_mul]
  ext i j
  exact congrFun (Fin.append_left (1 : Matrix (Fin 2) (Fin 2) R) 0 i) j

private theorem local_frame [IsLocalRing R] (L : Matrix (Fin 4) (Fin 2) R)
    (P : Matrix (Fin 2) (Fin 4) R) (h : P * L = 1) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 4) R,
      (g : Matrix (Fin 4) (Fin 4) R) * stdHead = L ∧
      stdPrj * (↑g⁻¹ : Matrix (Fin 4) (Fin 4) R) = P := by
  obtain ⟨i, j, hij, hu⟩ := local_pivot P L h
  obtain ⟨e, he0, he1⟩ := move_two i j hij
  let K := (stdTail : Matrix (Fin 4) (Fin 2) R).submatrix e.symm id
  let Q := joinColumns L K
  let V := L.submatrix (e ∘ firstHalf) id
  let W := L.submatrix (e ∘ secondHalf) id
  have hV : V = twoRows L i j := by
    ext a b
    fin_cases a
    · change L (e 0) b = L i b
      rw [he0]
    · change L (e 1) b = L j b
      rw [he1]
  have hQ : Q.submatrix e id = squareBlocks V 0 W 1 := by
    ext a b
    refine Fin.addCases (m := 2) (n := 2) (fun k => ?_) (fun k => ?_) b
    · refine Fin.addCases (m := 2) (n := 2) (fun l => ?_) (fun l => ?_) a <;>
        simp only [Q, squareBlocks, Matrix.submatrix_apply, id_eq, joinColumns,
          Fin.append_left, joinRows_first, joinRows_second, V, W, Function.comp_apply]
    · have hk : K (e a) k = (stdTail : Matrix (Fin 4) (Fin 2) R) a k := by
        simp [K]
      simp only [Q, squareBlocks, Matrix.submatrix_apply, id_eq, joinColumns,
        Fin.append_right, hk, stdTail]
  have hQu : IsUnit Q.det := by
    have hh : IsUnit (Q.submatrix e id).det := by
      rw [hQ, squareBlocks_det_lower, Matrix.det_one, mul_one, hV]
      exact hu
    rw [Matrix.det_permute] at hh
    exact isUnit_of_mul_isUnit_right hh
  obtain ⟨u, hu⟩ := hQu
  let J : Matrix (Fin 2) (Fin 2) R := Matrix.diagonal ![1, (↑u⁻¹ : R)]
  have hJ : J.det = (↑u⁻¹ : R) := by simp [J, Matrix.det_diagonal, Fin.prod_univ_two]
  let N := squareBlocks 1 (-((P * K) * J)) 0 J
  have hN : N.det = (↑u⁻¹ : R) := by
    dsimp only [N]
    rw [squareBlocks_det_upper, Matrix.det_one, one_mul, hJ]
  have hg : (Q * N).det = 1 := by rw [Matrix.det_mul, hN, ← hu, Units.mul_inv]
  let g : Matrix.SpecialLinearGroup (Fin 4) R := ⟨Q * N, hg⟩
  have hQhead : Q * (stdHead : Matrix (Fin 4) (Fin 2) R) = L := by
    rw [mul_stdHead]
    exact firstColumns_join L K
  have hNhead : N * (stdHead : Matrix (Fin 4) (Fin 2) R) = stdHead := by
    rw [mul_stdHead]
    exact firstColumns_join _ _
  have hleft : (g : Matrix (Fin 4) (Fin 4) R) * stdHead = L := by
    change (Q * N) * (stdHead : Matrix (Fin 4) (Fin 2) R) = L
    calc
      (Q * N) * (stdHead : Matrix (Fin 4) (Fin 2) R) = Q * (N * stdHead) :=
        Matrix.mul_assoc Q N stdHead
      _ = L := by rw [hNhead]; exact hQhead
  have hP : P * (g : Matrix (Fin 4) (Fin 4) R) = stdPrj := by
    change P * (Q * N) = stdPrj
    have hPQ : P * Q = joinColumns 1 (P * K) := by
      dsimp only [Q]
      rw [mul_joinColumns, h]
    rw [← Matrix.mul_assoc, hPQ]
    change joinColumns _ _ * joinColumns _ _ = _
    rw [mul_joinColumns, joinColumns_mul_joinRows, joinColumns_mul_joinRows]
    simp [stdPrj]
  refine ⟨g, hleft, ?_⟩
  have hgi : (g : Matrix (Fin 4) (Fin 4) R) * (↑g⁻¹ : Matrix (Fin 4) (Fin 4) R) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
    rfl
  calc
    stdPrj * (↑g⁻¹ : Matrix (Fin 4) (Fin 4) R) =
        (P * (g : Matrix (Fin 4) (Fin 4) R)) * (↑g⁻¹ : Matrix (Fin 4) (Fin 4) R) :=
      congrArg (fun M : Matrix (Fin 2) (Fin 4) R => M * (↑g⁻¹ : Matrix (Fin 4) (Fin 4) R)) hP.symm
    _ = P * ((g : Matrix (Fin 4) (Fin 4) R) * (↑g⁻¹ : Matrix (Fin 4) (Fin 4) R)) :=
      Matrix.mul_assoc P _ _
    _ = P := by rw [hgi, Matrix.mul_one]

private def largeSection (C D : Matrix (Fin 2) (Fin 2) R) (hD : IsUnit D.det) : MomentPoint R :=
  makeLargePoint C D hD stdHead stdPrj

private theorem local_largeOrbit [Algebra ℂ R] [IsLocalRing R] (p : MomentPoint R)
    (hC : IsUnit (paramC p).det) (hD : IsUnit (paramD p).det) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 4) R,
      (largeSection (paramC p) (paramD p) hD).act g = p := by
  let L := firstColumns p.A
  let P := (paramC p)⁻¹ * firstRows p.B
  have h : P * L = 1 := by
    change ((paramC p)⁻¹ * firstRows p.B) * firstColumns p.A = 1
    rw [Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul _ hC
  obtain ⟨g, hleft, hright⟩ := local_frame L P h
  refine ⟨g, ?_⟩
  have he : (largeSection (paramC p) (paramD p) hD).act g =
      makeLargePoint (paramC p) (paramD p) hD L P := by
    apply same_momentPoint
    · simp only [largeSection, MomentPoint.act, makeLargePoint, mul_joinColumns]
      refine congrArg₂ joinColumns hleft ?_
      let G : Matrix (Fin 4) (Fin 4) R := g
      let Head : Matrix (Fin 4) (Fin 2) R := stdHead
      change G * -(Head * paramC p * (paramD p)⁻¹) = _
      calc
        G * -(Head * paramC p * (paramD p)⁻¹) =
            -((G * Head) * paramC p * (paramD p)⁻¹) := by
          rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        _ = _ := congrArg (fun A : Matrix (Fin 4) (Fin 2) R =>
          -(A * paramC p * (paramD p)⁻¹)) hleft
    · simp only [largeSection, MomentPoint.act, makeLargePoint, joinRows_mul]
      refine congrArg₂ joinRows ?_ ?_
      · exact (Matrix.mul_assoc (paramC p) stdPrj (↑g⁻¹ : Matrix (Fin 4) (Fin 4) R)).trans
          (congrArg (fun A : Matrix (Fin 2) (Fin 4) R => paramC p * A) hright)
      · exact (Matrix.mul_assoc (paramD p) stdPrj (↑g⁻¹ : Matrix (Fin 4) (Fin 4) R)).trans
          (congrArg (fun A : Matrix (Fin 2) (Fin 4) R => paramD p * A) hright)
    · rfl
  exact he.trans (largePointDecomp p hC hD).symm

private theorem ringMap_mat_inv {S ι : Type*} [CommRing S] [Fintype ι] [DecidableEq ι]
    (f : R →+* S) (D : Matrix ι ι R) (hD : IsUnit D.det) :
    D⁻¹.map f = (D.map f)⁻¹ := by
  have hD' : IsUnit (D.map f).det := by
    change IsUnit (f.mapMatrix D).det
    rw [← RingHom.map_det]
    exact hD.map f
  have hh : (D.map f) * (D⁻¹.map f) = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv D hD, Matrix.map_one _ (map_zero f) (map_one f)]
  calc
    D⁻¹.map f = (D.map f)⁻¹ * ((D.map f) * (D⁻¹.map f)) :=
      (Matrix.nonsing_inv_mul_cancel_left _ _ hD').symm
    _ = (D.map f)⁻¹ := by rw [hh, Matrix.mul_one]

private theorem map_large_section {S : Type*} [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (C D : Matrix (Fin 2) (Fin 2) R) (hD : IsUnit D.det)
    (hD' : IsUnit (D.map f).det) :
    (largeSection C D hD).map f = largeSection (C.map f) (D.map f) hD' := by
  have hh : D⁻¹.map f = (D.map f)⁻¹ := ringMap_mat_inv f.toRingHom _ hD
  let H : Matrix (Fin 4) (Fin 2) R := stdHead
  let HS : Matrix (Fin 4) (Fin 2) S := stdHead
  let P : Matrix (Fin 2) (Fin 4) R := stdPrj
  let PS : Matrix (Fin 2) (Fin 4) S := stdPrj
  have hstd : (stdHead : Matrix (Fin 4) (Fin 2) R).map f = stdHead := by
    ext i j
    refine Fin.addCases (m := 2) (n := 2) (fun k => ?_) (fun k => ?_) i
    · simp only [stdHead, Matrix.map_apply, joinRows_first]
      by_cases h : k = j
      · subst j; simp
      · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne h, map_zero]
    · simp only [stdHead, Matrix.map_apply, joinRows_second, Matrix.zero_apply, map_zero]
  have hprj : (stdPrj : Matrix (Fin 2) (Fin 4) R).map f = stdPrj := by
    ext i j
    refine Fin.addCases (m := 2) (n := 2) (fun k => ?_) (fun k => ?_) j
    · simp only [stdPrj, joinColumns, Matrix.map_apply, Fin.append_left]
      by_cases h : i = k
      · subst k; simp
      · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne h, map_zero]
    · simp only [stdPrj, joinColumns, Matrix.map_apply, Fin.append_right, Matrix.zero_apply, map_zero]
  apply same_momentPoint
  · ext i j
    refine Fin.addCases (m := 2) (n := 2) (fun k => ?_) (fun k => ?_) j
    · simpa only [largeSection, makeLargePoint, MomentPoint.map, Matrix.map_apply,
        joinColumns, Fin.append_left] using congrFun (congrFun hstd i) k
    · simp only [largeSection, makeLargePoint, MomentPoint.map, Matrix.map_apply,
        joinColumns, Fin.append_right, Matrix.neg_apply, map_neg, neg_inj]
      have he : (H * C * D⁻¹).map f = HS * C.map f * (D.map f)⁻¹ := by
        have hH : H.map f = HS := hstd
        rw [Matrix.map_mul, Matrix.map_mul, hH, hh]
      exact congrFun (congrFun he i) k
  · ext i j
    refine Fin.addCases (m := 2) (n := 2) (fun k => ?_) (fun k => ?_) i
    · simp only [largeSection, makeLargePoint, MomentPoint.map, Matrix.map_apply, joinRows_first]
      have he : (C * P).map f = C.map f * PS := by
        have hP : P.map f = PS := hprj
        rw [Matrix.map_mul, hP]
      exact congrFun (congrFun he k) j
    · simp only [largeSection, makeLargePoint, MomentPoint.map, Matrix.map_apply, joinRows_second]
      have he : (D * P).map f = D.map f * PS := by
        have hP : P.map f = PS := hprj
        rw [Matrix.map_mul, hP]
      exact congrFun (congrFun he k) j
  · exact map_zero f

private theorem largeSection_congr {C D C' D' : Matrix (Fin 2) (Fin 2) R}
    (hC : C = C') (hD : D = D') (u : IsUnit D.det) (u' : IsUnit D'.det) :
    largeSection C D u = largeSection C' D' u' := by
  subst C'
  subst D'
  rfl

private theorem eval_large_section {R : Type} [CommRing R] [Algebra ℂ R]
    (a : invariants) (p : MomentPoint R)
    (hC : IsUnit (paramC p).det) (hD : IsUnit (paramD p).det) :
    evaluate (largeSection (paramC p) (paramD p) hD) (invInclusion a) =
      evaluate p (invInclusion a) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_localization
  intro J hJ
  letI : J.IsMaximal := hJ
  let S := Localization.AtPrime J
  let f : R →ₐ[ℂ] S := Algebra.algHom ℂ R S
  -- Verify the equality after localizing by putting both points on the same orbit.
  have hc : paramC (p.map f) = (paramC p).map f := by
    change firstRows (p.B.map f) * firstColumns (p.A.map f) = (paramC p).map f
    rw [paramC, Matrix.map_mul]
    rfl
  have hd : paramD (p.map f) = (paramD p).map f := by
    change secondRows (p.B.map f) * firstColumns (p.A.map f) = (paramD p).map f
    rw [paramD, Matrix.map_mul]
    rfl
  have hC' : IsUnit (paramC (p.map f)).det := by
    rw [hc]
    exact (RingHom.map_det f.toRingHom (paramC p) ▸ (hC.map f.toRingHom))
  have hD' : IsUnit (paramD (p.map f)).det := by
    rw [hd]
    exact (RingHom.map_det f.toRingHom (paramD p) ▸ (hD.map f.toRingHom))
  have hsect : (largeSection (paramC p) (paramD p) hD).map f =
      largeSection (paramC (p.map f)) (paramD (p.map f)) hD' := by
    have hU : IsUnit ((paramD p).map f).det := hd ▸ hD'
    exact (map_large_section f _ _ hD hU).trans (largeSection_congr hc.symm hd.symm hU hD')
  obtain ⟨g, hg⟩ := local_largeOrbit (p.map f) hC' hD'
  change f (_ - _) = 0
  rw [map_sub, sub_eq_zero]
  rw [← pointwise_equality_after_map f, ← pointwise_equality_after_map f, hsect]
  exact (a.property S _ g).symm.trans (congrArg (fun q => evaluate q (invInclusion a)) hg)

private def invariantC : Matrix (Fin 2) (Fin 2) invariants :=
  fun i j => invariantBA (firstHalf i) (firstHalf j)

private def invariantD : Matrix (Fin 2) (Fin 2) invariants :=
  fun i j => invariantBA (secondHalf i) (firstHalf j)

private def largeDet : invariants := invariantC.det * invariantD.det

private theorem eval_invariantC [Algebra ℂ R] (p : MomentPoint R) :
    invariantC.map ((evaluate p).comp invInclusion) = paramC p := by
  ext i j
  change ((universalPoint.B * universalPoint.A).map (evaluate p))
    (firstHalf i) (firstHalf j) = _
  rw [Matrix.map_mul, evaluate_B, evaluate_A]
  rfl

private theorem eval_invariantD [Algebra ℂ R] (p : MomentPoint R) :
    invariantD.map ((evaluate p).comp invInclusion) = paramD p := by
  ext i j
  change ((universalPoint.B * universalPoint.A).map (evaluate p))
    (secondHalf i) (firstHalf j) = _
  rw [Matrix.map_mul, evaluate_B, evaluate_A]
  rfl

private theorem eval_largeDet [Algebra ℂ R] (p : MomentPoint R) :
    evaluate p (invInclusion largeDet) = (paramC p).det * (paramD p).det := by
  let f := (evaluate p).comp invInclusion
  change f (invariantC.det * invariantD.det) = _
  rw [map_mul]
  have hc : f invariantC.det = (invariantC.map f).det := RingHom.map_det f.toRingHom _
  have hd : f invariantD.det = (invariantD.map f).det := RingHom.map_det f.toRingHom _
  rw [hc, hd, eval_invariantC, eval_invariantD]

private abbrev LargeIndex := (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)
private abbrev LargePolys := MvPolynomial LargeIndex ℂ

private def polyC : Matrix (Fin 2) (Fin 2) LargePolys := fun i j => MvPolynomial.X (.inl (i,j))
private def polyD : Matrix (Fin 2) (Fin 2) LargePolys := fun i j => MvPolynomial.X (.inr (i,j))
private def largeDenom : LargePolys := polyC.det * polyD.det
private abbrev LargeParams := Localization.Away largeDenom
private abbrev LargeQuotient := Localization.Away largeDet

private abbrev largeParam (i : LargeIndex) : LargeParams :=
  algebraMap LargePolys LargeParams (MvPolynomial.X i)
private def parameterMatrixC : Matrix (Fin 2) (Fin 2) LargeParams :=
  polyC.map (algebraMap LargePolys LargeParams)
private def parameterMatrixD : Matrix (Fin 2) (Fin 2) LargeParams :=
  polyD.map (algebraMap LargePolys LargeParams)

private theorem parameterDetUnit : IsUnit (parameterMatrixC.det * parameterMatrixD.det) := by
  show IsUnit (((algebraMap LargePolys LargeParams).mapMatrix polyC).det *
    ((algebraMap LargePolys LargeParams).mapMatrix polyD).det)
  rw [← RingHom.map_det, ← RingHom.map_det, ← map_mul]
  exact IsLocalization.Away.algebraMap_isUnit largeDenom

private theorem parameterDUnit : IsUnit parameterMatrixD.det :=
  isUnit_of_mul_isUnit_right parameterDetUnit

private def largeUniversalSection : MomentPoint LargeParams :=
  largeSection parameterMatrixC parameterMatrixD parameterDUnit

private theorem largeUniversalSection_C : paramC largeUniversalSection = parameterMatrixC :=
  makeLargePoint_C _ _ parameterDUnit _ _ stdPrj_stdHead

private theorem largeUniversalSection_D : paramD largeUniversalSection = parameterMatrixD :=
  makeLargePoint_D _ _ parameterDUnit _ _ stdPrj_stdHead

private def largeRestrict : invariants →ₐ[ℂ] LargeParams :=
  (evaluate largeUniversalSection).comp invInclusion

@[simp] private theorem largeRestrict_det : largeRestrict largeDet =
    parameterMatrixC.det * parameterMatrixD.det := by
  change evaluate largeUniversalSection (invInclusion largeDet) = _
  rw [eval_largeDet, largeUniversalSection_C, largeUniversalSection_D]

private def largeToParams : LargeQuotient →ₐ[ℂ] LargeParams :=
  IsLocalization.Away.liftAlgHom largeDet (f := largeRestrict) (by
    rw [largeRestrict_det]; exact parameterDetUnit)

private def invariantEntry : LargeIndex → invariants
  | .inl (i,j) => invariantC i j
  | .inr (i,j) => invariantD i j

private def largeFromPoly : LargePolys →ₐ[ℂ] LargeQuotient :=
  MvPolynomial.aeval (fun i => algebraMap invariants LargeQuotient (invariantEntry i))

private def largeFromParams : LargeParams →ₐ[ℂ] LargeQuotient :=
  IsLocalization.Away.liftAlgHom largeDenom (f := largeFromPoly) (by
    have hC : polyC.map largeFromPoly = invariantC.map (algebraMap invariants LargeQuotient) := by
      ext i j
      simp [polyC, largeFromPoly, invariantEntry]
    have hD : polyD.map largeFromPoly = invariantD.map (algebraMap invariants LargeQuotient) := by
      ext i j
      simp [polyD, largeFromPoly, invariantEntry]
    unfold largeDenom
    rw [map_mul]
    have hc : largeFromPoly polyC.det = (polyC.map largeFromPoly).det :=
      RingHom.map_det largeFromPoly.toRingHom _
    have hd : largeFromPoly polyD.det = (polyD.map largeFromPoly).det :=
      RingHom.map_det largeFromPoly.toRingHom _
    rw [hc, hd, hC, hD]
    change IsUnit (((algebraMap invariants LargeQuotient).mapMatrix invariantC).det *
      ((algebraMap invariants LargeQuotient).mapMatrix invariantD).det)
    rw [← RingHom.map_det, ← RingHom.map_det, ← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit largeDet)

@[simp] private theorem largeToParams_mk (r : invariants) :
    largeToParams (algebraMap invariants LargeQuotient r) = largeRestrict r := by
  simp [largeToParams]

@[simp] private theorem largeFromParams_X (i : LargeIndex) :
    largeFromParams (largeParam i) = algebraMap invariants LargeQuotient (invariantEntry i) := by
  simp [largeFromParams, largeParam, largeFromPoly]

private theorem largeToFrom : largeToParams.comp largeFromParams = AlgHom.id ℂ LargeParams := by
  apply Localization.algHom_ext (Submonoid.powers largeDenom)
  apply MvPolynomial.algHom_ext
  intro i
  change largeToParams (largeFromParams (largeParam i)) = largeParam i
  rw [largeFromParams_X, largeToParams_mk]
  cases i with
  | inl i =>
    rcases i with ⟨i,j⟩
    have h := eval_invariantC largeUniversalSection
    change invariantC.map largeRestrict = _ at h
    rw [largeUniversalSection_C] at h
    exact congrFun (congrFun h i) j
  | inr i =>
    rcases i with ⟨i,j⟩
    have h := eval_invariantD largeUniversalSection
    change invariantD.map largeRestrict = _ at h
    rw [largeUniversalSection_D] at h
    exact congrFun (congrFun h i) j

private theorem largeFromTo : largeFromParams.comp largeToParams = AlgHom.id ℂ LargeQuotient := by
  apply Localization.algHom_ext (Submonoid.powers largeDet)
  ext r
  change largeFromParams (largeToParams (algebraMap invariants LargeQuotient r)) =
    algebraMap invariants LargeQuotient r
  rw [largeToParams_mk]
  apply localInclusion_injective largeDet
  rw [localInclusion_algebraMap]
  let S := AmbientAway largeDet
  let φ : MomentRing →ₐ[ℂ] S := Algebra.algHom ℂ MomentRing S
  let p : MomentPoint S := universalPoint.map φ
  let m : LargeParams →ₐ[ℂ] S := (localInclusion largeDet).comp largeFromParams
  have hpEval : evaluate p = φ := by
    dsimp only [p]
    rw [evaluate_map, evaluate_universalPoint, AlgHom.comp_id]
  have hpUnit : IsUnit ((paramC p).det * (paramD p).det) := by
    rw [← eval_largeDet, hpEval]
    exact IsLocalization.Away.algebraMap_isUnit (invInclusion largeDet)
  have hMC : parameterMatrixC.map m = paramC p := by
    ext i j
    change m (largeParam (.inl (i,j))) = _
    simp only [m, AlgHom.comp_apply, largeFromParams_X, localInclusion_algebraMap]
    have hc := eval_invariantC p
    rw [hpEval] at hc
    exact congrFun (congrFun hc i) j
  have hMD : parameterMatrixD.map m = paramD p := by
    ext i j
    change m (largeParam (.inr (i,j))) = _
    simp only [m, AlgHom.comp_apply, largeFromParams_X, localInclusion_algebraMap]
    have hd := eval_invariantD p
    rw [hpEval] at hd
    exact congrFun (congrFun hd i) j
  have hD : IsUnit (paramD p).det := isUnit_of_mul_isUnit_right hpUnit
  have hsection : largeUniversalSection.map m = largeSection (paramC p) (paramD p) hD := by
    have ht : IsUnit (parameterMatrixD.map m).det := hMD.symm ▸ hD
    exact (map_large_section m parameterMatrixC parameterMatrixD parameterDUnit ht).trans
      (largeSection_congr hMC hMD ht hD)
  change m (largeRestrict r) = φ (invInclusion r)
  calc
    m (largeRestrict r) = evaluate (largeUniversalSection.map m) (invInclusion r) :=
      (pointwise_equality_after_map m largeUniversalSection r).symm
    _ = evaluate p (invInclusion r) := by
      rw [hsection]
      exact eval_large_section r p (isUnit_of_mul_isUnit_left hpUnit) hD
    _ = φ (invInclusion r) := by rw [hpEval]

private def largeEquiv : LargeQuotient ≃ₐ[ℂ] LargeParams :=
  AlgEquiv.ofAlgHom largeToParams largeFromParams largeToFrom largeFromTo

private theorem height_point_poly {ι : Type} [Finite ι] (x : ι → ℂ) :
    (RingHom.ker (MvPolynomial.aeval (R := ℂ) x).toRingHom).height = (Nat.card ι : ℕ∞) := by
  revert x
  induction ι using Finite.induction_empty_option with
  | of_equiv e H =>
    intro x
    let F := MvPolynomial.renameEquiv ℂ e
    let f := MvPolynomial.aeval (R := ℂ) (x ∘ e)
    have hf : (MvPolynomial.aeval x).comp F.toAlgHom = f := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [F, f]
    have hmap : Ideal.map F.toRingEquiv.toRingHom (RingHom.ker f.toRingHom) =
        RingHom.ker (MvPolynomial.aeval x).toRingHom := by
      rw [← hf]
      change Ideal.map F.toRingEquiv.toRingHom
        (Ideal.comap F.toRingEquiv.toRingHom (RingHom.ker (MvPolynomial.aeval (R := ℂ) x).toRingHom)) = _
      exact Ideal.map_comap_of_surjective F.toRingEquiv.toRingHom F.surjective _
    calc
      (RingHom.ker (MvPolynomial.aeval (R := ℂ) x).toRingHom).height =
          (Ideal.map F.toRingEquiv.toRingHom (RingHom.ker f.toRingHom)).height :=
        congrArg Ideal.height hmap.symm
      _ = (RingHom.ker f.toRingHom).height := F.toRingEquiv.height_map _
      _ = _ := by rw [show f = MvPolynomial.aeval (x ∘ e) from rfl, H, Nat.card_congr e]
  | h_empty =>
    intro x
    let F : MvPolynomial PEmpty ℂ ≃ₐ[ℂ] ℂ := MvPolynomial.isEmptyAlgEquiv ℂ _
    have hf : MvPolynomial.aeval x = F.toAlgHom := by
      apply MvPolynomial.algHom_ext
      exact isEmptyElim
    have hbot : RingHom.ker F.toAlgHom.toRingHom = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot F.toAlgHom.toRingHom).mp F.injective
    rw [hf, hbot]
    simp
  | @h_option ι _ H =>
    intro x
    let F := MvPolynomial.optionEquivLeft ℂ ι
    let e := MvPolynomial.aeval (R := ℂ) x
    let e' := e.comp F.symm.toAlgHom
    let p := RingHom.ker (MvPolynomial.aeval (R := ℂ) (x ∘ some)).toRingHom
    let P := RingHom.ker e'.toRingHom
    have hE : e'.comp (Algebra.algHom ℂ (MvPolynomial ι ℂ) (Polynomial (MvPolynomial ι ℂ))) =
        MvPolynomial.aeval (x ∘ some) := by
      apply MvPolynomial.algHom_ext
      intro i
      change e (F.symm (Polynomial.C (MvPolynomial.X i))) = _
      rw [MvPolynomial.optionEquivLeft_symm_C_X]
      simp [e]
    have hm : ∀ t : ℂ, ∃ q, e' q = t := fun t => ⟨algebraMap ℂ _ t, e'.commutes t⟩
    letI : P.IsMaximal := RingHom.ker_isMaximal_of_surjective _ hm
    letI : P.LiesOver p := by
      constructor
      change RingHom.ker (MvPolynomial.aeval (x ∘ some)).toRingHom =
        RingHom.ker (e'.comp (Algebra.algHom ℂ (MvPolynomial ι ℂ) (Polynomial (MvPolynomial ι ℂ)))).toRingHom
      rw [hE]
    have hp : p.height = (Nat.card ι : ℕ∞) := H _
    have hP := Polynomial.height_eq_height_add_one p P
    have hF : Ideal.map F.toRingEquiv.toRingHom (RingHom.ker e.toRingHom) = P := by
      have hf : e'.comp F.toAlgHom = e := by ext <;> simp [e']
      rw [← hf]
      change Ideal.map F.toRingEquiv.toRingHom (Ideal.comap F.toRingEquiv.toRingHom P) = P
      exact Ideal.map_comap_of_surjective F.toRingEquiv.toRingHom F.surjective P
    change (RingHom.ker e.toRingHom).height = _
    calc
      (RingHom.ker e.toRingHom).height =
          (Ideal.map F.toRingEquiv.toRingHom (RingHom.ker e.toRingHom)).height :=
        (F.toRingEquiv.height_map _).symm
      _ = P.height := congrArg Ideal.height hF
      _ = _ := by rw [hP, hp]; simp [Nat.card_eq_fintype_card]

private theorem away_lift_eval {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (z : A) (f : A →ₐ[ℂ] B) (hz : IsUnit (f z)) :
    (IsLocalization.Away.liftAlgHom z (f := f) hz : Localization.Away z →ₐ[ℂ] B).comp
      (Algebra.algHom ℂ A (Localization.Away z)) = f := by
  apply AlgHom.ext
  intro t
  exact IsLocalization.Away.lift_eq (S := Localization.Away z) (g := f.toRingHom) z hz t

set_option maxHeartbeats 1000000 in
private theorem exhibit_chart_point {ι : Type} [Finite ι] (s : invariants)
    (z : MvPolynomial ι ℂ) (iso : Localization.Away s ≃ₐ[ℂ] Localization.Away z)
    (x : ι → ℂ) (hx : IsUnit (MvPolynomial.aeval x z)) :
    ChartPointOfDimension s (Nat.card ι) := by
  let e₀ : Localization.Away z →ₐ[ℂ] ℂ :=
    IsLocalization.Away.liftAlgHom z (f := MvPolynomial.aeval x) hx
  let e := e₀.comp iso.toAlgHom
  refine ⟨e, ?_, ?_, ?_⟩
  · letI : Fintype ι := Fintype.ofFinite ι
    letI : Algebra.Smooth ℂ (MvPolynomial ι ℂ) := ⟨inferInstance, inferInstance⟩
    letI : Algebra.Smooth (MvPolynomial ι ℂ) (Localization.Away z) :=
      Algebra.Smooth.of_isLocalization_Away z
    letI : Algebra.Smooth ℂ (Localization.Away z) := Algebra.Smooth.comp ℂ (MvPolynomial ι ℂ) _
    exact Algebra.Smooth.of_equiv iso.symm
  · let f : invariants →ₐ[ℂ] ℂ := e.comp (Algebra.algHom ℂ invariants (Localization.Away s))
    change (RingHom.ker f.toRingHom).IsMaximal
    exact RingHom.ker_isMaximal_of_surjective _ (fun t => ⟨algebraMap ℂ _ t, f.commutes t⟩)
  · have h₁ := IsLocalization.height_under (Submonoid.powers s) (RingHom.ker e.toRingHom)
    have h₂ := IsLocalization.height_under (Submonoid.powers z) (RingHom.ker e₀.toRingHom)
    have hE : e₀.comp (Algebra.algHom ℂ (MvPolynomial ι ℂ) (Localization.Away z)) =
        MvPolynomial.aeval (R := ℂ) x := away_lift_eval z (MvPolynomial.aeval (R := ℂ) x) hx
    have hI : Ideal.map iso.toRingEquiv.toRingHom (RingHom.ker e.toRingHom) =
        RingHom.ker e₀.toRingHom := by
      change Ideal.map iso.toRingEquiv.toRingHom
        (Ideal.comap iso.toRingEquiv.toRingHom (RingHom.ker e₀.toRingHom)) = _
      exact Ideal.map_comap_of_surjective iso.toRingEquiv.toRingHom iso.surjective _
    change ((RingHom.ker e.toRingHom).under invariants).height = _
    calc
      ((RingHom.ker e.toRingHom).under invariants).height = (RingHom.ker e.toRingHom).height := h₁
      _ = (Ideal.map iso.toRingEquiv.toRingHom (RingHom.ker e.toRingHom)).height :=
        (iso.toRingEquiv.height_map _).symm
      _ = (RingHom.ker e₀.toRingHom).height := congrArg Ideal.height hI
      _ = ((RingHom.ker e₀.toRingHom).under (MvPolynomial ι ℂ)).height := h₂.symm
      _ = (Nat.card ι : ℕ∞) := by
        change (RingHom.ker (e₀.comp (Algebra.algHom ℂ (MvPolynomial ι ℂ)
          (Localization.Away z))).toRingHom).height = _
        rw [hE]
        exact height_point_poly x

private def sampleLarge : LargeIndex → ℂ
  | .inl (i,j) => if i = j then 1 else 0
  | .inr (i,j) => if i = j then 1 else 0

private theorem sample_large_unit : IsUnit (MvPolynomial.aeval sampleLarge largeDenom) := by
  let f := MvPolynomial.aeval (R := ℂ) sampleLarge
  have hc : polyC.map f = 1 := by
    ext i j
    simp [polyC, f, sampleLarge, Matrix.one_apply]
  have hd : polyD.map f = 1 := by
    ext i j
    simp [polyD, f, sampleLarge, Matrix.one_apply]
  change IsUnit (f (polyC.det * polyD.det))
  rw [map_mul]
  have hC : f polyC.det = (polyC.map f).det := RingHom.map_det f.toRingHom _
  have hD : f polyD.det = (polyD.map f).det := RingHom.map_det f.toRingHom _
  rw [hC, hD, hc, hd]
  simp

theorem different_smooth_dimensions :
    ChartPointOfDimension invariantDetA 2 ∧ ChartPointOfDimension largeDet 8 := by
  constructor
  · simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
      exhibit_chart_point invariantDetA smallDenom smallEquiv (fun _ => 1)
        (by simp [smallDenom])
  · simpa only [LargeIndex, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin] using
      exhibit_chart_point largeDet largeDenom largeEquiv sampleLarge sample_large_unit

private theorem omega_alternating (v : V) : omega v v = 0 := skForm_alt v.1 v.2

private theorem omega_nondegenerate (v : V) (h : ∀ w, omega v w = 0) : v = 0 := by
  obtain ⟨hA, hB⟩ := skForm_left_nondegenerate v.1 v.2 (fun A B => h (A,B))
  exact Prod.ext hA hB

private theorem SL4_has_no_normal_unipotent_subgroup (H : Subgroup SL4)
    (normal : H.Normal) (unipotent : ∀ g ∈ H, IsNilpotent ((g : Mat4) - 1)) : H = ⊥ := by
  classical
  have traceOf (g : SL4) (hg : g ∈ H) : (g : Mat4).trace = 4 := by
    have h₀ := Matrix.isNilpotent_trace_of_isNilpotent (unipotent g hg)
    have h₁ : ((g : Mat4) - 1).trace = 0 := h₀.eq_zero
    rw [Matrix.trace_sub, Matrix.trace_one] at h₁
    simpa using sub_eq_zero.mp h₁
  apply le_antisymm ?_ bot_le
  intro g hg
  let M : Mat4 := g
  have hdiag (i j : Fin 4) (hij : i ≠ j) : M j i = 0 := by
    let E : Mat4 := Matrix.single i j 1
    let t : SL4 := Matrix.SpecialLinearGroup.transvection hij 1
    have ht : (t : Mat4) = 1 + E := rfl
    have he : E * E = 0 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : i = k
      · subst k
        simp [E, Matrix.single_apply, hij, Ne.symm hij]
      · simp [E, Matrix.single_apply, hk]
    have htInv : (↑t⁻¹ : Mat4) = 1 - E := by
      have hleft : (1 - E) * (t : Mat4) = 1 := by
        rw [ht, sub_mul, mul_add, mul_add, he]
        simp
      have hright : (t : Mat4) * (↑t⁻¹ : Mat4) = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
        rfl
      calc
        (↑t⁻¹ : Mat4) = ((1 - E) * (t : Mat4)) * (↑t⁻¹ : Mat4) := by rw [hleft, one_mul]
        _ = 1 - E := by rw [mul_assoc, hright, mul_one]
    have hh : (M * (1 + E) * M * (1 - E)).trace = 4 := by
      have hmember := H.mul_mem hg (normal.conj_mem g hg t)
      have htrace := traceOf (g * (t * g * t⁻¹)) hmember
      simp only [Matrix.SpecialLinearGroup.coe_mul, ht, htInv] at htrace
      simpa [M, Matrix.mul_assoc] using htrace
    have hM2 : (M * M).trace = 4 := by
      simpa only [Matrix.SpecialLinearGroup.coe_mul] using traceOf (g * g) (H.mul_mem hg hg)
    have hexpand : M * (1 + E) * M * (1 - E) =
        M * M + M * E * M - M * M * E - M * E * M * E := by
      noncomm_ring
    rw [hexpand, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, hM2,
      Matrix.trace_mul_comm (M * E) M, Matrix.mul_assoc M M E] at hh
    have hzero : (M * E * M * E).trace = 0 := by
      rw [← Matrix.mul_assoc M M E] at hh
      linear_combination -hh
    have hentry (a b : Fin 4) : (M * E) a b = if b = j then M a i else 0 := by
      by_cases h : b = j <;> simp [E, Matrix.mul_apply, Matrix.single_apply, h, Ne.symm]
    have htr : (M * E * M * E).trace = M j i * M j i := by
      have htemp : (M * E * M * E).trace = (M * E * M) j i := by
        change (M * E * M * Matrix.single i j 1).trace = _
        rw [Matrix.trace_mul_single]
        change (M * E * M) j i * 1 = _
        exact mul_one _
      rw [htemp, Matrix.mul_apply]
      simp [hentry, ite_mul]
    exact mul_self_eq_zero.mp (htr.symm.trans hzero)
  have hM : M - 1 = Matrix.diagonal (fun i => M i i - 1) := by
    ext i j
    by_cases h : i = j
    · subst j; simp
    · simp [h, hdiag j i (Ne.symm h), Matrix.one_apply_ne]
  obtain ⟨n, hn⟩ := unipotent g hg
  change (M - 1) ^ n = 0 at hn
  rw [hM, Matrix.diagonal_pow] at hn
  have hs (i : Fin 4) : M i i = 1 := by
    have hpow : (M i i - 1) ^ n = 0 := by
      simpa using congrFun (congrFun hn i) i
    exact sub_eq_zero.mp (IsNilpotent.eq_zero ⟨n, hpow⟩)
  have hG : M = 1 := by
    ext i j
    by_cases h : i = j
    · subst j; simpa using hs i
    · simp [h, hdiag j i (Ne.symm h), Matrix.one_apply_ne]
  have hg1 : g = 1 := Subtype.ext hG
  simp [hg1]

private theorem SL4_preserves_skForm (g : SL4) (A B A' B' : Mat4) :
    skForm ((g : Mat4) * A) (B * (↑g⁻¹ : Mat4))
      ((g : Mat4) * A') (B' * (↑g⁻¹ : Mat4)) = skForm A B A' B' := by
  have hgi : (↑g⁻¹ : Mat4) * (g : Mat4) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
    rfl
  have htrace (M : Mat4) : ((g : Mat4) * M * (↑g⁻¹ : Mat4)).trace = M.trace := by
    rw [Matrix.trace_mul_comm ((g : Mat4) * M), ← Matrix.mul_assoc, hgi, Matrix.one_mul]
  simp only [skForm, Matrix.trace_sub]
  rw [show ((g : Mat4) * A) * (B' * (↑g⁻¹ : Mat4)) = (g : Mat4) * (A * B') * (↑g⁻¹ : Mat4) by
      simp [Matrix.mul_assoc],
    show ((g : Mat4) * A') * (B * (↑g⁻¹ : Mat4)) = (g : Mat4) * (A' * B) * (↑g⁻¹ : Mat4) by
      simp [Matrix.mul_assoc], htrace, htrace]

private theorem omega_preserved (g : SL4) (v w : V) :
    omega (cotangentRepresentation g v) (cotangentRepresentation g w) = omega v w :=
  SL4_preserves_skForm g v.1 v.2 w.1 w.2

theorem assembledSolution : type_of% @main := by
  refine ⟨SL4_has_no_normal_unipotent_subgroup, omega_alternating, omega_nondegenerate,
    omega_preserved, ?_, ?_⟩
  · intro A B
    exact moment_zero_iff A B
  · exact ⟨invariantDetA, largeDet, different_smooth_dimensions⟩

end OMA.S_mo_303432

theorem OMA.solution : type_of% @OMA.S_mo_303432.main :=
  OMA.S_mo_303432.assembledSolution

end
