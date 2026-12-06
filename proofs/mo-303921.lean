import OMAStatements.S_mo_303921

namespace HasseX15Proof

open OMA.S_mo_303921 Polynomial

theorem hasse_mod_two {R : Type*} [CommRing R] [CharP R 2] (b : R) :
    displayHasse b = (1 - b) * scale b := by
  have h : (2 : R) = 0 := CharP.cast_eq_zero R 2
  unfold displayHasse cubic scale
  linear_combination (b^7+b^5+b^4+b^2+b) * h

theorem ordinary_point {K : Type*} [Field K] [CharP K 2] (b : K) (hb : cubic b = 0) :
    disc b ≠ 0 ∧ scale b ≠ 0 ∧ b ≠ 1 := by
  have h : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp [cubic] at hb
  have hb1 : b ≠ 1 := by
    rintro rfl
    simp [cubic, show (1 : K) + 1 = 0 by linear_combination h] at hb
  have hd : disc b = b + 1 := by
    unfold disc cubic at *
    linear_combination
      (b^4+b^3+1) * hb - (6*b^6+b^5+b^4+b^3+b+1) * h
  have hbs : displayHasse b = 1 := by simp [displayHasse,hb]
  have hg := hasse_mod_two b
  rw [hbs] at hg
  refine ⟨?_, ?_, hb1⟩
  · rw [hd]
    intro hzero
    apply hb1
    linear_combination hzero - h
  · intro hg0
    rw [hg0, mul_zero] at hg
    exact one_ne_zero hg

theorem infinitesimal_hasse {R : Type*} [CommRing R] [CharP R 2]
    (b e : R) (hb : cubic b = 0) (he : e^2 = 0) :
    displayHasse (b + e) = displayHasse b := by
  have h : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hec : cubic (b + e) = (b^2 + 1)*e := by
    unfold cubic at *
    linear_combination hb + (b*e^2+b^2*e)*h + (b+e)*he
  rw [displayHasse, displayHasse, hec, mul_pow, he, hb]
  simp

set_option maxHeartbeats 1000000 in
theorem critical_chart {K : Type} [Field K] [CharP K 2] (a : K) (ha : cubic a = 0) :
    ¬ coordinate.FormallyUnramified := by
  intro hu
  let U := TrivSqZeroExt K K
  let scalar : K →+* U := (TrivSqZeroExt.inlAlgHom K K K).toRingHom
  let residue : U →+* K := (TrivSqZeroExt.fstHom K K K).toRingHom
  have hr : residue.comp scalar = RingHom.id K := by ext x; rfl
  let q : ZMod 2 →+* U := scalar.comp (ZMod.castHom (by simp) K)
  let : CharP U 2 := charP_of_injective_ringHom
    (show Function.Injective scalar by
      intro x y h
      exact congrArg residue h) 2
  let e : U := DualNumber.eps
  have he : e ^ 2 = 0 := by rw [pow_two]; exact DualNumber.eps_mul_eps
  have hs : cubic (scalar a) = 0 := by simpa [cubic] using congrArg scalar ha
  let G₀ : P →+* U := Polynomial.eval₂RingHom q (scalar a)
  let G₁ : P →+* U := Polynomial.eval₂RingHom q (scalar a + e)
  have hsame : residue.comp G₀ = residue.comp G₁ := by
    apply Polynomial.ringHom_ext
    · intro c; simp [G₀, G₁]
    · simp only [RingHom.comp_apply, G₀, G₁, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, map_add]
      rw [show residue e = 0 from rfl, add_zero]
  have hU₀ : IsUnit (G₀ denominator) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
    have h := ordinary_point a ha
    change residue (G₀ denominator) ≠ 0
    have hG : G₀ denominator = disc (scalar a) * scale (scalar a) := by
      simp [denominator, G₀, disc, scale]
    rw [hG]
    have hscalar : residue (scalar a) = a := rfl
    simpa only [disc, scale, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one,
      hscalar] using mul_ne_zero h.1 h.2.1
  have hU₁ : IsUnit (G₁ denominator) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    have hh := RingHom.congr_fun hsame denominator
    change residue (G₀ denominator) = residue (G₁ denominator) at hh
    change IsUnit (residue (G₁ denominator))
    rw [← hh]
    exact hU₀.map residue
  let L₀ : Chart →+* U := IsLocalization.Away.lift denominator hU₀
  let L₁ : Chart →+* U := IsLocalization.Away.lift denominator hU₁
  have hcoord : L₀.comp coordinate = L₁.comp coordinate := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [coordinate, RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
      simp only [L₀, L₁, IsLocalization.Away.lift_eq, G₀, G₁, coe_eval₂RingHom, eval₂_C]
    · simp only [coordinate, RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
      simpa only [L₀, L₁, IsLocalization.Away.lift_eq, G₀, G₁, displayHasse, cubic,
        map_add, map_mul, map_pow, map_one, coe_eval₂RingHom, eval₂_X] using
        (infinitesimal_hasse _ _ hs he).symm
  have hres : residue.comp L₀ = residue.comp L₁ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers denominator)
    simpa [RingHom.comp_assoc, L₀, L₁] using hsame
  let chartParameter : Chart := algebraMap P Chart X
  have h₀ : L₀ chartParameter = scalar a := by
    simp only [chartParameter, L₀, IsLocalization.Away.lift_eq, G₀,
      coe_eval₂RingHom, eval₂_X]
  have h₁ : L₁ chartParameter = scalar a + e := by
    simp only [chartParameter, L₁, IsLocalization.Away.lift_eq, G₁,
      coe_eval₂RingHom, eval₂_X]
  let : Algebra P Chart := coordinate.toAlgebra
  let : Algebra.FormallyUnramified P Chart := hu
  let : Algebra P U := (L₀.comp coordinate).toAlgebra
  let M₀ : Chart →ₐ[P] U := ⟨L₀, fun _ => rfl⟩
  let M₁ : Chart →ₐ[P] U :=
    ⟨L₁, fun x => (RingHom.congr_fun hcoord x).symm⟩
  have hnil : IsNilpotent (RingHom.ker residue) :=
    ⟨2, TrivSqZeroExt.kerIdeal_sq K K⟩
  have hM := Algebra.FormallyUnramified.lift_unique_of_ringHom residue hnil M₀ M₁ hres
  have hv := DFunLike.congr_fun hM chartParameter
  change L₀ chartParameter = L₁ chartParameter at hv
  rw [h₀, h₁] at hv
  have hn : (1 : K) = 0 := by
    have ht := congrArg TrivSqZeroExt.snd hv
    change _ = _ at ht
    rw [TrivSqZeroExt.snd_add] at ht
    simpa only [show (scalar a).snd = 0 from rfl, show e.snd = 1 from rfl, zero_add] using ht.symm
  exact one_ne_zero hn

theorem concrete_critical_chart : ¬ coordinate.FormallyUnramified := by
  let K := AlgebraicClosure (ZMod 2)
  let p : Polynomial K := X ^ 3 + X + 1
  have hdeg : p.degree ≠ 0 := by
    intro h
    have hz : p.coeff 3 = 0 := coeff_eq_zero_of_degree_lt (by rw [h]; decide)
    have hv : p.coeff 3 = 1 := by
      norm_num [p, coeff_add, coeff_X_pow, coeff_X, coeff_one]
    exact one_ne_zero (hv.symm.trans hz)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hdeg
  exact critical_chart a (by simpa [IsRoot, p, cubic] using ha)

theorem simple_zero_in_same_chart :
    denominator.eval 1 ≠ 0 ∧ (displayHasse (X : P)).eval 1 = 0 ∧
      (derivative (displayHasse (X : P))).eval 1 = 1 := by
  have h : (2 : ZMod 2) = 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp [denominator, disc, scale]
    decide
  · simp [displayHasse, cubic]
    decide
  · simp [displayHasse, cubic, derivative_pow, derivative_mul, h]
    decide

section Completion

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

theorem completedStage_compatible (f : A →+* B) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow (twoIdeal B) hmn).comp (completedStage f n) =
      completedStage f m := by
  ext x
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective (twoIdeal A) A x
  have hc : Ideal.Quotient.mk ((twoIdeal A)^m) (c n) =
      Ideal.Quotient.mk ((twoIdeal A)^m) (c m) := by
    have eqIdeals : ((twoIdeal A)^m • (⊤ : Ideal A)) = (twoIdeal A)^m := by
      ext z
      simp
    exact congrArg (Ideal.quotientEquivAlgOfEq A eqIdeals) (c.mk_eq_mk hmn)
  have he := congrArg (atTwoStage f m) hc
  simpa [completedStage, atTwoStage] using he

noncomputable def completeAtTwo (f : A →+* B) :
    AdicCompletion (twoIdeal A) A →+* AdicCompletion (twoIdeal B) B :=
  AdicCompletion.liftRingHom _ (completedStage f) (completedStage_compatible f)

private theorem projection_eq (f : A →+* B) (n : ℕ)
    (x : AdicCompletion (twoIdeal A) A) :
    AdicCompletion.evalₐ (twoIdeal B) n (completeAtTwo f x) = completedStage f n x :=
  AdicCompletion.evalₐ_liftRingHom _ (completedStage f) (completedStage_compatible f) n x

def reductionStage (r : A →+* C) (h : r 2 = 0) : A ⧸ (twoIdeal A)^1 →+* C :=
  Ideal.Quotient.lift _ r (by
    intro x hx
    have hc : (twoIdeal A)^1 ≤ RingHom.ker r := by
      simpa [twoIdeal, Ideal.span_le, RingHom.mem_ker] using h
    exact (RingHom.mem_ker.mp (hc hx) : r x = 0))

@[simp] theorem reductionStage_mk (r : A →+* C) (h : r 2 = 0) (a : A) :
    reductionStage r h (Ideal.Quotient.mk _ a) = r a := rfl

noncomputable def completedReduction (r : A →+* C) (h : r 2 = 0) :
    AdicCompletion (twoIdeal A) A →+* C :=
  (reductionStage r h).comp (AdicCompletion.evalₐ _ 1).toRingHom

theorem completedReduction_surjective (r : A →+* C) (h : r 2 = 0)
    (hs : Function.Surjective r) : Function.Surjective (completedReduction r h) := by
  intro x
  obtain ⟨a,rfl⟩ := hs x
  use AdicCompletion.of (twoIdeal A) A a
  change reductionStage r h (AdicCompletion.evalₐ (twoIdeal A) 1 (AdicCompletion.of _ _ a)) = _
  rw [AdicCompletion.evalₐ_of, reductionStage_mk]

theorem completeAtTwo_not_unramified (f : A →+* B) (fbar : C →+* D)
    (r : A →+* C) (s : B →+* D) (hr : r 2 = 0) (hs : s 2 = 0)
    (hsurj : Function.Surjective s) (hsquare : s.comp f = fbar.comp r)
    (hcrit : ¬ fbar.FormallyUnramified) :
    ¬ (completeAtTwo f).FormallyUnramified := by
  intro h
  apply hcrit
  have hcomp : (completedReduction s hs).comp (completeAtTwo f) =
      fbar.comp (completedReduction r hr) := by
    ext x
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective
      (AdicCompletion.evalₐ (twoIdeal A) 1 x)
    change reductionStage s hs (AdicCompletion.evalₐ (twoIdeal B) 1 (completeAtTwo f x)) =
      fbar (reductionStage r hr (AdicCompletion.evalₐ (twoIdeal A) 1 x))
    rw [projection_eq]
    change reductionStage s hs (atTwoStage f 1 (AdicCompletion.evalₐ (twoIdeal A) 1 x)) = _
    rw [← ha]
    simpa only [RingHom.comp_apply, atTwoStage, Ideal.quotientMap_mk, reductionStage_mk] using RingHom.congr_fun hsquare a
  exact RingHom.FormallyUnramified.of_comp
    (hcomp ▸ h.comp (.of_surjective (completedReduction_surjective s hs hsurj)))

end Completion

noncomputable def modPolynomial : IntegralPolynomial →+* P :=
  Polynomial.mapRingHom (Int.castRingHom (ZMod 2))

theorem modPolynomial_surjective : Function.Surjective modPolynomial :=
  Polynomial.map_surjective _ ZMod.intCast_surjective

theorem modDenominator : modPolynomial integralDenominator = denominator := by
  simp [modPolynomial, integralDenominator, denominator, disc, scale]

noncomputable instance : IsLocalization.Away (modPolynomial integralDenominator) Chart := by
  rw [modDenominator]
  infer_instance

noncomputable def modChart : IntegralChart →+* Chart :=
  IsLocalization.Away.map IntegralChart Chart modPolynomial integralDenominator

theorem modChart_surjective : Function.Surjective modChart := by
  apply (IsLocalization.Away.map_surjective_iff _ _ _ _).2
  intro x
  obtain ⟨y,hy⟩ := modPolynomial_surjective x
  exact ⟨y,0,by simpa using hy⟩

theorem modCoordinate_commutes :
    modChart.comp integralCoordinate = coordinate.comp modPolynomial := by
  apply Polynomial.ringHom_ext
  · intro c
    simp [integralCoordinate, coordinate, modChart, modPolynomial,
      IsLocalization.Away.map]
  · simp [integralCoordinate, coordinate, modChart, modPolynomial,
      IsLocalization.Away.map, displayHasse, cubic]


noncomputable def formalHasseCoordinate :=
  completeAtTwo integralCoordinate

theorem formalHasseCoordinate_ramified : ¬ formalHasseCoordinate.FormallyUnramified := by
  have h₂ : (2 : P) = 0 := by
    exact CharP.cast_eq_zero P 2
  have hm : modPolynomial 2 = 0 := by rw [map_ofNat, h₂]
  have hc : modChart 2 = 0 := by
    have ht : algebraMap IntegralPolynomial IntegralChart (2 : IntegralPolynomial) = 2 :=
      map_ofNat _ _
    rw [← ht]
    simp [modChart, IsLocalization.Away.map, IsLocalization.map_eq, hm]
  exact completeAtTwo_not_unramified integralCoordinate coordinate modPolynomial modChart
    hm hc modChart_surjective modCoordinate_commutes concrete_critical_chart

theorem hasse_subring_not_formally_unramified :
    ¬ formalHasseCoordinate.range.subtype.FormallyUnramified := by
  intro h
  apply formalHasseCoordinate_ramified
  have hsurj := RingHom.FormallyUnramified.of_surjective
    formalHasseCoordinate.rangeRestrict_surjective
  exact hsurj.comp h


end HasseX15Proof

open HasseX15Proof OMA.S_mo_303921 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_303921.main :=
  ⟨hasse_mod_two (X : P),
    ⟨formalHasseCoordinate, projection_eq integralCoordinate,
      hasse_subring_not_formally_unramified⟩,
    simple_zero_in_same_chart⟩
