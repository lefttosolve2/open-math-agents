import OMAStatements.S_mo_64939

open OMA.S_mo_64939 Polynomial NumberField
open scoped nonZeroDivisors

private abbrev GLZ (p : ℕ) := Matrix.GeneralLinearGroup (Fin (p - 1)) ℤ
private abbrev ZVector (p : ℕ) := Fin (p - 1) → ℤ

private def matrixAction (p : ℕ) : GLZ p ≃* (ZVector p ≃ₗ[ℤ] ZVector p) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)

-- The only possible nontrivial rational minimal polynomial has degree p - 1.
private theorem matrix_cyclotomic {p : ℕ} [hp : Fact p.Prime] (A : GLZ p)
    (hA : orderOf A = p) :
    aeval ((A : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ).map (algebraMap ℤ ℚ))
      (cyclotomic p ℚ) = 0 := by
  let M := (A : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ)
  let Mq := (algebraMap ℤ ℚ).mapMatrix M
  have hpow : A ^ p = 1 := orderOf_dvd_iff_pow_eq_one.mp hA.dvd
  have hM : M ^ p = 1 := by
    have he := congrArg Units.val hpow
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using he
  have hMq : Mq ^ p = 1 := by
    change ((algebraMap ℤ ℚ).mapMatrix M) ^ p = 1
    rw [← map_pow, hM, map_one]
  have hMq_ne : Mq ≠ 1 := by
    intro he
    have hM1 : M = 1 := by
      apply Matrix.map_injective (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective)
      change (algebraMap ℤ ℚ).mapMatrix M = (algebraMap ℤ ℚ).mapMatrix 1
      rw [map_one]
      exact he
    have hA1 : A = 1 := Units.ext hM1
    rw [hA1, orderOf_one] at hA
    exact hp.1.ne_one hA.symm
  let f := cyclotomic p ℚ
  let g := minpoly ℚ Mq
  have hdvd : g ∣ f * (X - 1) := by
    apply minpoly.dvd ℚ Mq
    change aeval Mq (cyclotomic p ℚ * (X - 1)) = 0
    rw [cyclotomic_prime_mul_X_sub_one, map_sub, map_pow, aeval_X, map_one, hMq, sub_self]
  have hfg : f ∣ g := by
    by_contra h
    have hcop : IsCoprime f g := (cyclotomic.irreducible_rat hp.1.pos).coprime_iff_not_dvd.mpr h
    have hd : g ∣ X - 1 := hcop.symm.dvd_of_dvd_mul_left hdvd
    have he := minpoly.dvd_iff.mp hd
    exact hMq_ne (sub_eq_zero.mp (by simpa using he))
  have hdeg : g.natDegree ≤ f.natDegree := by
    calc
      _ ≤ Mq.charpoly.natDegree :=
        natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly _) (Matrix.charpoly_monic Mq).ne_zero
      _ = _ := by simp [f, Matrix.charpoly_natDegree_eq_dim, natDegree_cyclotomic,
        Nat.totient_prime hp.1]
  have hgf : g = f := eq_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic _ _)
    (minpoly.monic Mq.isIntegral) hfg hdeg
  change aeval Mq f = 0
  rw [← hgf]
  exact minpoly.aeval _ _

private theorem rational_coordinates {p : ℕ} [hp : Fact p.Prime] [NeZero p]
    {ζ : CyclotomicField p ℚ} (hζ : IsPrimitiveRoot ζ p)
    (A : GLZ p) (hA : orderOf A = p) :
    ∃ e : (Fin (p - 1) → ℚ) ≃ₗ[ℚ] CyclotomicField p ℚ,
      ∀ x, e (Matrix.mulVec
        ((A : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ).map (algebraMap ℤ ℚ)) x) =
        ζ * e x := by
  let K := CyclotomicField p ℚ
  let V := Fin (p - 1) → ℚ
  let M := (A : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ).map (algebraMap ℤ ℚ)
  let T : Module.End ℚ V := Matrix.toLinAlgEquiv' M
  have : NeZero (p : ℚ) := ⟨by exact_mod_cast hp.1.ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let b := hζ.powerBasis ℚ
  have hb : b.gen = ζ := hζ.powerBasis_gen ℚ
  have hmin : minpoly ℚ b.gen = cyclotomic p ℚ := by
    rw [hb]
    exact (hζ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hp.1.pos)).symm
  have hT : aeval T (minpoly ℚ b.gen) = 0 := by
    rw [hmin, aeval_algHom_apply, matrix_cyclotomic A hA, map_zero]
  let φ : K →ₐ[ℚ] Module.End ℚ V := b.lift T hT
  let : Module K V := Module.compHom V φ.toRingHom
  let : IsScalarTower ℚ K V := IsScalarTower.of_algebraMap_smul fun q x => by
    change (φ (algebraMap ℚ K q)) x = q • x
    rw [AlgHom.commutes]
    rfl
  let : Module.Finite K V := Module.Finite.of_restrictScalars_finite ℚ K V
  have hK : Module.finrank ℚ K = p - 1 := by
    rw [Module.finrank_eq_card_basis b.basis, Fintype.card_fin, ← PowerBasis.natDegree_minpoly,
      hmin, natDegree_cyclotomic, Nat.totient_prime hp.1]
  have hV : Module.finrank K V = 1 := by
    have h := Module.finrank_mul_finrank ℚ K V
    rw [hK, show Module.finrank ℚ V = p - 1 by simp [V]] at h
    have hpos : p - 1 ≠ 0 := by have := hp.1.two_le; omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hpos) (by simpa using h)
  let e : V ≃ₗ[K] K := LinearEquiv.ofFinrankEq _ _ (by simpa using hV)
  have hφ : φ ζ = T := by rw [← hb]; exact PowerBasis.lift_gen b T hT
  let er : V →ₗ[ℚ] K :=
    { toFun := e
      map_add' := e.map_add
      map_smul' := fun q x => by
        change e (q • x) = q • e x
        rw [← IsScalarTower.algebraMap_smul K q x, e.map_smul]
        exact (Algebra.smul_def q (e x)).symm }
  exact ⟨LinearEquiv.ofBijective er e.bijective, fun x => by
    change e (T x) = ζ * e x
    rw [← hφ]
    exact e.map_smul ζ x⟩

section IdealEquivalence

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {I J : (Ideal R)⁰}

private theorem ideal_exists_nonzero (I : (Ideal R)⁰) :
    ∃ x : (I : Ideal R), x.val ≠ 0 := by
  by_contra! h
  have he : (I : Ideal R) = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    simpa using h ⟨x, hx⟩
  exact (mem_nonZeroDivisors_iff_ne_zero.mp I.prop) (by simpa using he)

private theorem class_eq_of_linear_equiv (e : (I : Ideal R) ≃ₗ[R] (J : Ideal R)) :
    ClassGroup.mk0 I = ClassGroup.mk0 J := by
  obtain ⟨x, hx⟩ := ideal_exists_nonzero I
  have hex : (e x).val ≠ 0 := by
    intro h
    have hzero : e x = e 0 := by rw [map_zero]; exact Subtype.ext h
    exact hx (congrArg Subtype.val (e.injective hzero))
  have hmul (z : (I : Ideal R)) : (e x).val * z.val = x.val * (e z).val := by
    have : z.val • x = x.val • z := Subtype.ext (mul_comm _ _)
    simpa [map_smul, mul_comm] using congrArg (fun y : (I : Ideal R) => (e y).val) this
  refine ClassGroup.mk0_eq_mk0_iff.mpr ⟨(e x).val, x.val, hex, hx, ?_⟩
  ext w
  simp only [Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(e ⟨z, hz⟩).val, (e ⟨z, hz⟩).property, (hmul ⟨z, hz⟩).symm⟩
  · rintro ⟨z, hz, rfl⟩
    let w := e.symm ⟨z, hz⟩
    refine ⟨w.val, w.property, ?_⟩
    simpa [w] using hmul w

private noncomputable def multiplyToIdeal (I : Ideal R) (a : R) (ha : a ≠ 0) :
    I ≃ₗ[R] (Ideal.span {a} * I : Ideal R) :=
  LinearEquiv.ofBijective
    { toFun := fun x => ⟨a * x.val, Ideal.mem_span_singleton_mul.mpr ⟨x.val, x.property, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (mul_add _ _ _)
      map_smul' := fun r x => Subtype.ext (by change a * (r * x.val) = r * (a * x.val); ring) }
    ⟨fun x y h => Subtype.ext (mul_left_cancel₀ ha (congrArg Subtype.val h)),
      fun y => by
        obtain ⟨x, hx, he⟩ := Ideal.mem_span_singleton_mul.mp y.property
        exact ⟨⟨x, hx⟩, Subtype.ext he⟩⟩

private theorem ideal_class_eq_iff :
    ClassGroup.mk0 I = ClassGroup.mk0 J ↔ Nonempty ((I : Ideal R) ≃ₗ[R] (J : Ideal R)) := by
  constructor
  · intro he
    obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp he
    let u := multiplyToIdeal (I : Ideal R) x hx
    let v := multiplyToIdeal (J : Ideal R) y hy
    have hv : Nonempty ((I : Ideal R) ≃ₗ[R] (Ideal.span {y} * (J : Ideal R) : Ideal R)) :=
      hxy ▸ ⟨u⟩
    obtain ⟨w⟩ := hv
    exact ⟨w.trans v.symm⟩
  · rintro ⟨e⟩
    exact class_eq_of_linear_equiv e

end IdealEquivalence

private theorem stable_under_adjoin {R : Type*} [CommRing R] (W : Submodule ℤ R) (r : R)
    (hr : Algebra.adjoin ℤ {r} = ⊤) (hW : ∀ x ∈ W, r * x ∈ W) :
    ∀ s x, x ∈ W → s * x ∈ W := by
  intro s
  have hs : s ∈ Algebra.adjoin ℤ ({r} : Set R) := by rw [hr]; trivial
  induction hs using Algebra.adjoin_induction with
  | mem t ht =>
    obtain rfl : t = r := Set.mem_singleton_iff.mp ht
    exact hW
  | algebraMap n => exact fun x hx => by simpa only [Algebra.smul_def] using W.smul_mem n hx
  | add a b _ _ ha hb =>
    intro x hx
    rw [add_mul]
    exact W.add_mem (ha x hx) (hb x hx)
  | mul a b _ _ ha hb =>
    intro x hx
    rw [mul_assoc]
    exact ha _ (hb x hx)

private def castVector (p : ℕ) : ZVector p →ₗ[ℤ] (Fin (p - 1) → ℚ) :=
  (show ZVector p →+ (Fin (p - 1) → ℚ) from
      { toFun := fun x i => x i
        map_zero' := by ext i; simp
        map_add' := by intro x y; ext i; simp }).toIntLinearMap

private theorem castVector_injective (p : ℕ) : Function.Injective (castVector p) := by
  intro x y h
  funext i
  exact Int.cast_injective (congrFun h i : (x i : ℚ) = (y i : ℚ))

-- Clear denominators in a rational intertwiner to obtain an integral ideal.
private theorem integral_coordinates {p : ℕ} [hp : Fact p.Prime] [NeZero p]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)]
    {ζ : CyclotomicField p ℚ} (hζ : IsPrimitiveRoot ζ p)
    (A : GLZ p) (hA : orderOf A = p) :
    ∃ I : (Ideal (𝓞 (CyclotomicField p ℚ)))⁰,
      ∃ e : ZVector p ≃ₗ[ℤ] (I : Ideal (𝓞 (CyclotomicField p ℚ))),
        ∀ x, e (matrixAction p A x) = hζ.toInteger • e x := by
  let K := CyclotomicField p ℚ
  let R := 𝓞 K
  let r := hζ.toInteger
  let V := ZVector p
  obtain ⟨e, he⟩ := rational_coordinates hζ A hA
  let b := Pi.basisFun ℤ (Fin (p - 1))
  let f : V →ₗ[ℤ] K := (e.toLinearMap.restrictScalars ℤ).comp (castVector p)
  have hf : Function.Injective f := e.injective.comp (castVector_injective p)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (R⁰) (fun i => f (b i))
  choose c hc using hd
  let g : V →ₗ[ℤ] R := b.constr ℤ c
  let inc : R →ₗ[ℤ] K := (algebraMap R K).toAddMonoidHom.toIntLinearMap
  have hg : inc.comp g = (algebraMap R K d.val) • f := by
    apply b.ext
    intro i
    change (algebraMap R K) ((b.constr ℤ c) (b i)) = (algebraMap R K d.val) • f (b i)
    rw [Module.Basis.constr_basis]
    exact hc i
  have hgx (x : V) : (algebraMap R K) (g x) = (algebraMap R K d.val) * f x :=
    DFunLike.congr_fun hg x
  have hd0 : (algebraMap R K d.val) ≠ 0 := by
    intro h
    exact (mem_nonZeroDivisors_iff_ne_zero.mp d.prop)
      (IsFractionRing.injective R K (h.trans (map_zero (algebraMap R K)).symm))
  have hgi : Function.Injective g := by
    intro x y h
    apply hf
    apply mul_left_cancel₀ hd0
    rw [← hgx, ← hgx, h]
  have hgA (x : V) : g (matrixAction p A x) = r * g x := by
    apply IsFractionRing.injective R K
    rw [hgx, map_mul, hgx]
    have hcast : castVector p (matrixAction p A x) =
        Matrix.mulVec ((A : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ).map (algebraMap ℤ ℚ))
          (castVector p x) := by
      funext i
      exact RingHom.map_mulVec (algebraMap ℤ ℚ)
        (A : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ) x i
    change (algebraMap R K d.val) * e (castVector p (matrixAction p A x)) =
      ζ * ((algebraMap R K d.val) * e (castVector p x))
    rw [hcast, he]
    ring
  let W := g.range
  have hW : ∀ x ∈ W, r * x ∈ W := by
    rintro _ ⟨x, rfl⟩
    exact ⟨matrixAction p A x, hgA x⟩
  have hr : Algebra.adjoin ℤ {r} = ⊤ := by
    change Algebra.adjoin ℤ {hζ.toInteger} = ⊤
    rw [← hζ.integralPowerBasis_gen]
    exact hζ.integralPowerBasis.adjoin_gen_eq_top
  let I : Ideal R :=
    { toAddSubmonoid := W.toAddSubmonoid
      smul_mem' := fun s x hx => stable_under_adjoin W r hr hW s x hx }
  have hI : I ≠ 0 := by
    intro h
    let x : V := fun _ => 1
    have hmem : g x ∈ I := ⟨x, rfl⟩
    rw [h] at hmem
    have hz : g x = g 0 := by simpa using hmem
    have hx := congrFun (hgi hz) (⟨0, by have := hp.1.two_le; omega⟩ : Fin (p - 1))
    exact one_ne_zero hx
  let G : V →ₗ[ℤ] I :=
    { toFun := fun x => ⟨g x, ⟨x, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (g.map_add x y)
      map_smul' := fun n x => Subtype.ext (g.map_smul n x) }
  let E := LinearEquiv.ofBijective G
    ⟨fun _ _ h => hgi (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  exact ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩, E, fun x => Subtype.ext (hgA x)⟩

private theorem isConj_iff_intertwiner {p : ℕ} (A B : GLZ p) :
    IsConj A B ↔ ∃ c : ZVector p ≃ₗ[ℤ] ZVector p,
      ∀ x, c (matrixAction p A x) = matrixAction p B (c x) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨matrixAction p C, fun x => ?_⟩
    have he := congrArg (matrixAction p) (mul_inv_eq_iff_eq_mul.mp hC)
    simp only [map_mul] at he
    exact DFunLike.congr_fun he x
  · rintro ⟨c, hc⟩
    let C := (matrixAction p).symm c
    refine ⟨C, mul_inv_eq_iff_eq_mul.mpr ((matrixAction p).injective ?_)⟩
    simp only [map_mul, C, MulEquiv.apply_symm_apply]
    exact LinearEquiv.ext hc

private noncomputable def idealCoordinates {p : ℕ} [hp : Fact p.Prime] [NeZero p]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)]
    {ζ : CyclotomicField p ℚ} (hζ : IsPrimitiveRoot ζ p)
    (I : (Ideal (𝓞 (CyclotomicField p ℚ)))⁰) :
    ZVector p ≃ₗ[ℤ] (I : Ideal (𝓞 (CyclotomicField p ℚ))) := by
  let R := 𝓞 (CyclotomicField p ℚ)
  let J := (I : Ideal R).restrictScalars ℤ
  change ZVector p ≃ₗ[ℤ] J
  apply LinearEquiv.ofFinrankEq
  have hI : (I : Ideal R) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.prop
  rw [Ideal.finrank_eq_finrank hζ.integralPowerBasis.basis _ hI,
    Module.finrank_eq_card_basis hζ.integralPowerBasis.basis, Fintype.card_fin,
    hζ.integralPowerBasis_dim, Nat.totient_prime hp.1]
  simp [ZVector]

private def unitLinearEquiv {R : Type*} [CommRing R] (I : Ideal R) (u : Rˣ) :
    I ≃ₗ[ℤ] I :=
  ((show I ≃+ I from
    { toFun := fun x => (u : R) • x
      invFun := fun x => (↑u⁻¹ : R) • x
      left_inv := fun x => by
        change (↑u⁻¹ : R) • ((u : R) • x) = x
        rw [smul_smul, Units.inv_mul, one_smul]
      right_inv := fun x => by
        change (u : R) • ((↑u⁻¹ : R) • x) = x
        rw [smul_smul, Units.mul_inv, one_smul]
      map_add' := fun x y => smul_add _ _ _ })).toIntLinearEquiv

private noncomputable def matrixOfIdeal {p : ℕ} [hp : Fact p.Prime] [NeZero p]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)]
    {ζ : CyclotomicField p ℚ} (hζ : IsPrimitiveRoot ζ p)
    (I : (Ideal (𝓞 (CyclotomicField p ℚ)))⁰) : GLZ p :=
  let u := (hζ.toInteger_isPrimitiveRoot.isUnit hp.1.ne_zero).unit
  let e := idealCoordinates hζ I
  (matrixAction p).symm (e.trans ((unitLinearEquiv I.val u).trans e.symm))

private theorem matrixOfIdeal_intertwines {p : ℕ} [hp : Fact p.Prime] [NeZero p]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)]
    {ζ : CyclotomicField p ℚ} (hζ : IsPrimitiveRoot ζ p)
    (I : (Ideal (𝓞 (CyclotomicField p ℚ)))⁰) (x : ZVector p) :
    idealCoordinates hζ I (matrixAction p (matrixOfIdeal hζ I) x) =
      hζ.toInteger • idealCoordinates hζ I x := by
  simp only [matrixOfIdeal, MulEquiv.apply_symm_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  change ((hζ.toInteger_isPrimitiveRoot.isUnit hp.1.ne_zero).unit : 𝓞 (CyclotomicField p ℚ)) •
      idealCoordinates hζ I x = _
  rw [IsUnit.unit_spec]

private theorem matrixOfIdeal_order {p : ℕ} [hp : Fact p.Prime] [NeZero p]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)]
    {ζ : CyclotomicField p ℚ} (hζ : IsPrimitiveRoot ζ p)
    (I : (Ideal (𝓞 (CyclotomicField p ℚ)))⁰) : orderOf (matrixOfIdeal hζ I) = p := by
  let A := matrixOfIdeal hζ I
  let e := idealCoordinates hζ I
  let r := hζ.toInteger
  have hpow (n : ℕ) (x : ZVector p) : e (matrixAction p (A ^ n) x) = r ^ n • e x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' A n, map_mul, pow_succ' r n]
      change e (matrixAction p A (matrixAction p (A ^ n) x)) = (r * r ^ n) • e x
      change e (matrixAction p (matrixOfIdeal hζ I) (matrixAction p (A ^ n) x)) = _
      rw [matrixOfIdeal_intertwines hζ I, ih, mul_smul]
  apply orderOf_eq_prime
  · apply (matrixAction p).injective
    apply LinearEquiv.ext
    intro x
    apply e.injective
    change e (matrixAction p (A ^ p) x) = e (matrixAction p 1 x)
    have hr : r ^ p = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
    rw [hpow, hr, one_smul]
    simp
  · intro h1
    change A = 1 at h1
    obtain ⟨x, hx⟩ := ideal_exists_nonzero I
    have he := matrixOfIdeal_intertwines hζ I (e.symm x)
    change e (matrixAction p A (e.symm x)) = r • e (e.symm x) at he
    rw [h1, map_one] at he
    change e (e.symm x) = r • e (e.symm x) at he
    rw [LinearEquiv.apply_symm_apply] at he
    have hm : x.val = r * x.val := congrArg Subtype.val he
    apply hζ.toInteger_isPrimitiveRoot.ne_one hp.1.one_lt
    apply mul_right_cancel₀ hx
    simpa only [one_mul] using hm.symm

private theorem linear_over_adjoin {R : Type*} [CommRing R] (r : R)
    (hr : Algebra.adjoin ℤ {r} = ⊤) {I J : Ideal R} (e : I ≃ₗ[ℤ] J)
    (he : ∀ x : I, e (r • x) = r • e x) :
    ∀ s : R, ∀ x : I, e (s • x) = s • e x := by
  intro s
  have hs : s ∈ Algebra.adjoin ℤ ({r} : Set R) := by rw [hr]; trivial
  induction hs using Algebra.adjoin_induction with
  | mem s hs =>
    obtain rfl : s = r := Set.mem_singleton_iff.mp hs
    exact he
  | algebraMap n =>
    intro x
    simpa only [IsScalarTower.algebraMap_smul] using e.map_smul n x
  | add a b _ _ ha hb =>
    intro x
    rw [add_smul, map_add, ha, hb, add_smul]
  | mul a b _ _ ha hb =>
    intro x
    rw [mul_smul, ha, hb, mul_smul]

private theorem conj_of_coordinates {p : ℕ} {R : Type*} [CommRing R] {r : R}
    {I J : Ideal R} {A B : GLZ p}
    (e : ZVector p ≃ₗ[ℤ] I) (f : ZVector p ≃ₗ[ℤ] J)
    (hA : ∀ x, e (matrixAction p A x) = r • e x)
    (hB : ∀ x, f (matrixAction p B x) = r • f x)
    (l : I ≃ₗ[R] J) : IsConj A B := by
  let lz := l.restrictScalars ℤ
  refine (isConj_iff_intertwiner A B).mpr ⟨e.trans (lz.trans f.symm), fun x => ?_⟩
  apply f.injective
  change f (f.symm (l (e (matrixAction p A x)))) =
    f (matrixAction p B (f.symm (l (e x))))
  rw [LinearEquiv.apply_symm_apply, hB, LinearEquiv.apply_symm_apply, hA, l.map_smul]

private theorem matrixOfIdeal_conj_iff {p : ℕ} [hp : Fact p.Prime] [NeZero p]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)]
    {ζ : CyclotomicField p ℚ} (hζ : IsPrimitiveRoot ζ p)
    (I J : (Ideal (𝓞 (CyclotomicField p ℚ)))⁰) :
    IsConj (matrixOfIdeal hζ I) (matrixOfIdeal hζ J) ↔ ClassGroup.mk0 I = ClassGroup.mk0 J := by
  let A := matrixOfIdeal hζ I
  let B := matrixOfIdeal hζ J
  let e := idealCoordinates hζ I
  let f := idealCoordinates hζ J
  let r := hζ.toInteger
  have hr : Algebra.adjoin ℤ {r} = ⊤ := by
    change Algebra.adjoin ℤ {hζ.toInteger} = ⊤
    rw [← hζ.integralPowerBasis_gen]
    exact hζ.integralPowerBasis.adjoin_gen_eq_top
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (isConj_iff_intertwiner A B).mp h
    let l := e.symm.trans (c.trans f)
    have hl (x : (I : Ideal _)) : l (r • x) = r • l x := by
      obtain ⟨x, rfl⟩ := e.surjective x
      change f (c (e.symm (r • e x))) = r • f (c (e.symm (e x)))
      rw [← matrixOfIdeal_intertwines hζ I, LinearEquiv.symm_apply_apply,
        LinearEquiv.symm_apply_apply, hc, matrixOfIdeal_intertwines hζ J]
    exact class_eq_of_linear_equiv
      { l.toAddEquiv with map_smul' := linear_over_adjoin r hr l hl }
  · intro h
    obtain ⟨l⟩ := ideal_class_eq_iff.mp h
    exact conj_of_coordinates e f (matrixOfIdeal_intertwines hζ I)
      (matrixOfIdeal_intertwines hζ J) l

-- The Latimer–MacDuffee correspondence for the pth cyclotomic polynomial.
theorem OMA.solution : type_of% @OMA.S_mo_64939.main := by
  classical
  intro p hp
  have : NeZero p := ⟨hp.1.ne_zero⟩
  have : NeZero (p : ℚ) := ⟨by exact_mod_cast hp.1.ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let K := CyclotomicField p ℚ
  let R := 𝓞 K
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ K (Set.mem_singleton p) hp.1.ne_zero
  let F (I : (Ideal R)⁰) : MatrixClasses p :=
    ⟨ConjClasses.mk (matrixOfIdeal hζ I), matrixOfIdeal hζ I, matrixOfIdeal_order hζ I, rfl⟩
  have hF {I J : (Ideal R)⁰} : F I = F J ↔ ClassGroup.mk0 I = ClassGroup.mk0 J := by
    have he := ConjClasses.mk_eq_mk_iff_isConj.trans (matrixOfIdeal_conj_iff hζ I J)
    exact ⟨fun h => he.mp (congrArg Subtype.val h), fun h => Subtype.ext (he.mpr h)⟩
  have hsurj : Function.Surjective F := by
    rintro ⟨_, A, hA, rfl⟩
    obtain ⟨I, e, he⟩ := integral_coordinates hζ A hA
    use I
    apply Subtype.ext
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    exact conj_of_coordinates (idealCoordinates hζ I) e (matrixOfIdeal_intertwines hζ I)
      he (LinearEquiv.refl R (I : Ideal R))
  let G (C : ClassGroup R) : MatrixClasses p := F (ClassGroup.mk0_surjective C).choose
  have hG (I : (Ideal R)⁰) : G (ClassGroup.mk0 I) = F I :=
    hF.mpr (ClassGroup.mk0_surjective (ClassGroup.mk0 I)).choose_spec
  have hGi : Function.Injective G := by
    intro C D h
    exact (ClassGroup.mk0_surjective C).choose_spec.symm.trans
      ((hF.mp h).trans (ClassGroup.mk0_surjective D).choose_spec)
  have hGs : Function.Surjective G := by
    intro A
    obtain ⟨I, rfl⟩ := hsurj A
    exact ⟨ClassGroup.mk0 I, hG I⟩
  let E := Equiv.ofBijective G ⟨hGi, hGs⟩
  exact ⟨Finite.of_equiv (ClassGroup R) E, (Nat.card_congr E.symm).trans Nat.card_eq_fintype_card⟩
