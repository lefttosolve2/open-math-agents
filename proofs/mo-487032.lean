import OMAStatements.S_mo_487032

/-
The crux is that for every commutative ring A that is an integrally closed domain,
every scheme Z, every morphism b : Z ⟶ Spec A, and every ideal sheaf I
on Spec A, if the zero prime is outside I.support and b is a finite
blow-up of I, then b is an isomorphism.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_487032
open scoped nonZeroDivisors

universe u

private theorem finiteBlowUpIso (A : CommRingCat.{u}) [IsDomain A] [IsIntegrallyClosed A]
    (Z : Scheme.{u}) (b : Z ⟶ Spec A) (I : (Spec A).IdealSheafData)
    (hgen : (⊥ : PrimeSpectrum A) ∉ (I.support : Set (Spec A)))
    (hb : IsBlowUp b I) [IsFinite b] : IsIso b := by
  let K := CommRingCat.of (FractionRing A)
  let α : A ⟶ K := CommRingCat.ofHom (algebraMap A (FractionRing A))
  let g : Spec K ⟶ Spec A := Spec.map α
  have hg (x : Spec K) : g x = (⊥ : PrimeSpectrum A) := by
    have hx : x = (⊥ : PrimeSpectrum K) := Subsingleton.elim _ _
    subst x
    apply PrimeSpectrum.ext
    change Ideal.comap α.hom ⊥ = ⊥
    exact (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective A (FractionRing A))
  have htop : I.comap g = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    apply SetLike.coe_injective
    rw [Scheme.IdealSheafData.support_comap]
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx => hgen (hg x ▸ hx)
  have hc : IsEffectiveCartier (I.comap g) := by
    rw [htop]
    intro x
    refine ⟨⟨⊤, isAffineOpen_top _⟩, trivial, 1, one_mem _, ?_⟩
    simp
  obtain ⟨l, hl, _⟩ := hb.2 _ g hc
  letI : IsAffine Z := isAffine_of_isAffineHom b
  let e := Z.isoSpec
  let β := Spec.preimage (e.inv ≫ b)
  let ψ := Spec.preimage (l ≫ e.hom)
  have hβ : Spec.map β = e.inv ≫ b := Spec.map_preimage _
  have hψ : Spec.map ψ = l ≫ e.hom := Spec.map_preimage _
  have hcomp : β ≫ ψ = α := by
    apply Spec.map_injective
    rw [Spec.map_comp, hβ, hψ]
    simpa [Category.assoc] using hl
  have hbfin : IsFinite (Spec.map β) := hβ ▸ inferInstanceAs (IsFinite (e.inv ≫ b))
  have hfin := (IsFinite.SpecMap_iff β).mp hbfin
  have hrange (x : Γ(Z, ⊤)) : ψ.hom x ∈ α.hom.range := by
    have hi := (hfin.to_isIntegral x).map ψ.hom
    change (β ≫ ψ).hom.IsIntegralElem _ at hi
    rw [hcomp] at hi
    exact IsIntegrallyClosed.algebraMap_eq_of_integral hi
  let eα := RingEquiv.ofBijective α.hom.rangeRestrict
    ⟨RingHom.injective_codRestrict.mpr (IsFractionRing.injective A (FractionRing A)),
      RingHom.rangeRestrict_surjective _⟩
  let ρ : Γ(Z, ⊤) ⟶ A := CommRingCat.ofHom
    (eα.symm.toRingHom.comp (ψ.hom.codRestrict α.hom.range hrange))
  have hρ : β ≫ ρ = 𝟙 A := by
    ext a
    apply IsFractionRing.injective A (FractionRing A)
    change α.hom (eα.symm ⟨ψ.hom (β.hom a), _⟩) = α.hom a
    have ha := congrArg (fun k : A ⟶ K => k.hom a) hcomp
    change (eα (eα.symm ⟨ψ.hom (β.hom a), _⟩)).val = α.hom a
    rw [eα.apply_symm_apply]
    exact ha
  let s := Spec.map ρ ≫ e.inv
  have hs : s ≫ b = 𝟙 (Spec A) := by
    change (Spec.map ρ ≫ e.inv) ≫ b = _
    rw [Category.assoc, ← hβ, ← Spec.map_comp, hρ, Spec.map_id]
  obtain ⟨d, _, huniq⟩ := hb.2 Z b hb.1
  have h₁ : 𝟙 Z = d := huniq _ (Category.id_comp b)
  have h₂ : b ≫ s = d := huniq _ (by simp [Category.assoc, hs])
  exact ⟨⟨s, h₂.trans h₁.symm, hs⟩⟩

private theorem flatOfIsoStrictTransform
    {X Y Z : Scheme.{u}} [IsIntegral X] (f : X ⟶ Y) (b : Z ⟶ Y) [IsIso b]
    (I : Y.IdealSheafData) (U : X.Opens) (hU : (U : Set X).Nonempty)
    (hdis : Disjoint (f '' (U : Set X)) (I.support : Set Y))
    (hflat : FlatStrictTransform f b I) : Flat f := by
  let q := pullback.fst f b
  let p := pullback.snd f b
  letI : IsIso q := inferInstanceAs (IsIso (pullback.fst f b))
  letI : IsIntegral (pullback f b) := IsIntegral.of_isIso (inv q)
  let V : (pullback f b).Opens := ⟨(p ≫ b) ⁻¹' (I.support : Set Y)ᶜ,
    I.support.isClosed.isOpen_compl.preimage (p ≫ b).continuous⟩
  have hne : Set.Nonempty (↑V : Set ↥(pullback f b : Scheme.{u})) := by
    obtain ⟨x, hx⟩ := hU
    have hz : q (inv q x) = x := by
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
      rfl
    refine ⟨inv q x, ?_⟩
    change (p ≫ b) (inv q x) ∉ (I.support : Set Y)
    rw [← pullback.condition, Scheme.Hom.comp_apply, hz]
    exact fun h => Set.disjoint_left.mp hdis ⟨x, hx, rfl⟩ h
  letI : IsDominant V.ι := ⟨by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact V.2.dense hne⟩
  letI : IsSchemeTheoreticallyDominant V.ι := .of_isDominant _
  letI : IsIso V.ι.imageι :=
    (Scheme.isIso_subschemeι_iff_eq_bot _).2 V.ι.ker_eq_bot
  letI : Flat (V.ι.imageι ≫ p) := hflat
  have hp : Flat p := by
    have h : Flat (inv V.ι.imageι ≫ (V.ι.imageι ≫ p)) := inferInstance
    simpa using h
  letI : Flat p := hp
  have h : Flat (inv q ≫ p ≫ b) := inferInstance
  rw [← pullback.condition] at h
  simpa using h

private theorem genericFlatOpen {R S : Type u} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.FinitePresentation R S]
    (hinj : Function.Injective (algebraMap R S)) :
    ∃ U : (Spec (.of S)).Opens, (U : Set (Spec (.of S) : Scheme.{u})).Nonempty ∧
      Flat (U.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  let M := LocalizedModule R⁰ S
  haveI : Module.Free (FractionRing R) M := Module.Free.of_divisionRing _ _
  obtain ⟨r, hr, hfree, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    R⁰ (LocalizedModule.mkLinearMap R⁰ S) (FractionRing R)
  let φ := Localization.awayMap (algebraMap R S) r
  let S' := Localization.Away (algebraMap R S r)
  letI : Algebra (Localization.Away r) S' := φ.toAlgebra
  letI : IsScalarTower R (Localization.Away r) S' := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap R S' x = φ (algebraMap R (Localization.Away r) x)
    simpa [φ, Localization.awayMap, IsLocalization.Away.map] using
      (IsScalarTower.algebraMap_apply R S S' x)
  haveI : IsLocalization (Algebra.algebraMapSubmonoid S (Submonoid.powers r)) S' := by
    rw [Algebra.algebraMapSubmonoid_powers]
    infer_instance
  let e := (IsLocalizedModule.linearEquiv (Submonoid.powers r)
    (LocalizedModule.mkLinearMap (Submonoid.powers r) S)
    (IsScalarTower.toAlgHom R S S').toLinearMap).extendScalarsOfIsLocalization
      (Submonoid.powers r) (Localization.Away r)
  letI : Module.Free (Localization.Away r) (LocalizedModule.Away r S) := hfree
  letI : Module.Flat (Localization.Away r) (LocalizedModule.Away r S) := Module.Flat.of_free
  have hflat : φ.Flat :=
    RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_linearEquiv e.symm)
  let ψ : CommRingCat.of R ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap R S)
  let V : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen r
  refine ⟨Spec.map ψ ⁻¹ᵁ V, ?_, ?_⟩
  · refine ⟨(⊥ : PrimeSpectrum S), ?_⟩
    have hh : algebraMap R S r ≠ 0 := by
      intro h
      exact nonZeroDivisors.ne_zero hr (hinj (h.trans (map_zero _).symm))
    change algebraMap R S r ∉ (⊥ : PrimeSpectrum S).asIdeal
    simpa using hh
  · letI : MorphismProperty.RespectsIso @Flat.{u} :=
      MorphismProperty.respectsIso_of_isStableUnderComposition (by
        intro X Y g hg
        letI : IsIso g := hg
        exact inferInstanceAs (Flat g))
    haveI : Flat (Spec.map ψ ∣_ V) :=
      (MorphismProperty.arrow_mk_iso_iff @Flat.{u} (SpecMapRestrictBasicOpenIso ψ r)).mpr
        (Flat.SpecMap_iff.mpr hflat)
    have h : Flat ((Spec.map ψ ∣_ V) ≫ V.ι) := inferInstance
    rwa [morphismRestrict_ι] at h

-- The counterexample from MathOverflow 487032 is the inclusion of the even
-- subring of a polynomial ring in two variables.
open MvPolynomial

noncomputable section

private abbrev k := ULift.{u} ℚ
private abbrev B := MvPolynomial (Fin 2) k.{u}
private abbrev s : B.{u} := X 0
private abbrev t : B.{u} := X 1
private def A : Subalgebra k.{u} B.{u} :=
  Algebra.adjoin k ({s ^ 2, s * t, t ^ 2} : Set B)

private def a : A.{u} := ⟨s ^ 2, Algebra.subset_adjoin (by simp)⟩
private def b : A.{u} := ⟨s * t, Algebra.subset_adjoin (by simp)⟩
private def c : A.{u} := ⟨t ^ 2, Algebra.subset_adjoin (by simp)⟩

private theorem decompose (p : B.{u}) :
    ∃ x y z : A.{u}, p = (x : B) + y * s + z * t := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    exact ⟨algebraMap k A r, 0, 0, by simp [MvPolynomial.algebraMap_eq]⟩
  | add p q hp hq =>
    obtain ⟨x, y, z, rfl⟩ := hp
    obtain ⟨x', y', z', rfl⟩ := hq
    refine ⟨x + x', y + y', z + z', ?_⟩
    push_cast
    ring
  | mul_X p i hp =>
    obtain ⟨x, y, z, rfl⟩ := hp
    fin_cases i
    · refine ⟨y * a + z * b, x, 0, ?_⟩
      change (_ + _ * s + _ * t) * s = _
      push_cast
      change (_ + _ * s + _ * t) * s = _ * s ^ 2 + _ * (s * t) + _ * s + 0 * t
      ring
    · refine ⟨y * b + z * c, 0, x, ?_⟩
      change (_ + _ * s + _ * t) * t = _
      push_cast
      change (_ + _ * s + _ * t) * t = _ * (s * t) + _ * t ^ 2 + 0 * s + _ * t
      ring

private def sign : B.{u} →ₐ[k.{u}] B.{u} :=
  MvPolynomial.aeval (fun i => -X i)

private theorem fixed (x : A.{u}) : sign (x : B) = x := by
  obtain ⟨p, hp⟩ := x
  change sign p = p
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;>
      simp [sign, map_pow, map_mul, s, t] <;> ring
  | algebraMap r => exact sign.commutes r
  | add p q _ _ hp hq => simp only [map_add, hp, hq]
  | mul p q _ _ hp hq => simp only [map_mul, hp, hq]

private theorem two_ne_zero_k : (2 : k.{u}) ≠ 0 := by
  intro h
  have h' : (2 : ℚ) = 0 := congrArg ULift.down h
  norm_num at h'

private theorem two_ne_zero_B : (2 : B.{u}) ≠ 0 := by
  intro h
  apply two_ne_zero_k
  simpa only [map_ofNat, map_zero] using
    congrArg (constantCoeff : B →+* k) h

private theorem mem_of_fixed (p : B.{u}) (hp : sign p = p) : p ∈ A := by
  obtain ⟨x, y, z, rfl⟩ := decompose p
  simp only [map_add, map_mul, fixed] at hp
  have hs : sign s = -s := MvPolynomial.aeval_X _ _
  have ht : sign t = -t := MvPolynomial.aeval_X _ _
  rw [hs, ht] at hp
  have h : (2 : B) * ((y : B) * s + z * t) = 0 := by linear_combination -hp
  have hyz : (y : B) * s + z * t = 0 :=
    (mul_eq_zero.mp h).resolve_left two_ne_zero_B
  rw [add_assoc, hyz, add_zero]
  exact x.2

private theorem finiteAB : Module.Finite A.{u} B.{u} := by
  constructor
  use {1, s, t}
  apply top_unique
  intro p _
  obtain ⟨x, y, z, rfl⟩ := decompose p
  have hx : (x : B) = x • (1 : B) := (mul_one (x : B)).symm
  rw [hx]
  change x • (1 : B) + y • s + z • t ∈
    Submodule.span (↥A) (↑({1, s, t} : Finset B) : Set B)
  exact add_mem (add_mem
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private theorem noetherianA : IsNoetherianRing A.{u} := by
  have : Algebra.FiniteType k A.{u} :=
    Algebra.FiniteType.adjoin_of_finite (by simp)
  exact Algebra.FiniteType.isNoetherianRing k A

private theorem normalOfFixed {R S : Type u} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Algebra R S]
    (hinj : Function.Injective (algebraMap R S)) (σ : S →+* S)
    (hfix : ∀ r, σ (algebraMap R S r) = algebraMap R S r)
    (hrange : ∀ s, σ s = s → ∃ r, algebraMap R S r = s) : IsIntegrallyClosed R := by
  let K := FractionRing S
  let L := FractionRing R
  let e : L →ₐ[R] K :=
    { toRingHom := IsFractionRing.map (K := L) (L := K) hinj
      commutes' := fun x => by simp [IsFractionRing.map, IsScalarTower.algebraMap_apply R S K] }
  apply (isIntegrallyClosed_iff L).mpr
  intro x hx
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := S)
    ((hx.map e).tower_top (A := S))
  obtain ⟨m, n, hn, hx'⟩ := IsFractionRing.div_surjective R x
  have hn' : algebraMap R S n ≠ 0 := by
    intro h
    exact nonZeroDivisors.ne_zero hn (hinj (h.trans (map_zero _).symm))
  have hL : algebraMap R L n ≠ 0 := by
    intro h
    exact nonZeroDivisors.ne_zero hn ((IsFractionRing.injective R L) (h.trans (map_zero _).symm))
  have hxmul : x * algebraMap R L n = algebraMap R L m := by
    rw [← hx']
    exact div_mul_cancel₀ _ hL
  have heq : p * algebraMap R S n = algebraMap R S m := by
    apply IsFractionRing.injective S K
    simpa only [map_mul, hp, e.commutes, IsScalarTower.algebraMap_apply R S K] using
      congrArg e hxmul
  have hfixed : σ p = p := by
    apply mul_right_cancel₀ hn'
    have hs := congrArg σ heq
    simp only [map_mul, hfix] at hs
    exact hs.trans heq.symm
  obtain ⟨r, hr⟩ := hrange p hfixed
  refine ⟨r, e.injective ?_⟩
  change e (algebraMap R L r) = e x
  rw [e.commutes, IsScalarTower.algebraMap_apply R S K, hr, hp]

private theorem normalA : IsIntegrallyClosed A.{u} := by
  letI : IsIntegrallyClosed B.{u} := UniqueFactorizationMonoid.instIsIntegrallyClosed
  refine normalOfFixed (R := ↥A.{u}) (S := B.{u}) ?_ sign.{u}.toRingHom ?_ ?_
  · exact Subtype.val_injective
  · exact fixed.{u}
  · intro p hp
    exact ⟨⟨p, mem_of_fixed p hp⟩, rfl⟩

private theorem constant_sign (p : B.{u}) : constantCoeff (sign p) = constantCoeff p := by
  have h : (constantCoeff : B →+* k).comp sign.toRingHom = constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [sign, ← MvPolynomial.algebraMap_eq]
    · intro i
      simp [sign]
  exact RingHom.congr_fun h p

-- A trivialization of the relation a * t = b * s would express 1 as a sum
-- of multiples of polynomials with zero constant coefficient.
private theorem notFlatAB : ¬ Module.Flat A.{u} B.{u} := by
  intro h
  letI : Module.Flat A.{u} B.{u} := h
  let F : Fin 2 → A.{u} := ![a, -b]
  let P : Fin 2 → B.{u} := ![t, s]
  have hrel : ∑ i, F i • P i = 0 := by
    simp only [Fin.sum_univ_two, F, P, Matrix.cons_val_zero, Matrix.cons_val_one]
    change s ^ 2 * t + -(s * t) * s = 0
    ring
  have htriv : Module.IsTrivialRelation (R := ↥A.{u}) (M := B.{u}) F P :=
    @Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (↥A.{u}) B.{u} _ _ _ h
      (Fin 2) _ F P hrel
  obtain ⟨n, coeffs, ys, hys, hcoeffs⟩ := htriv
  have hdiv (j : Fin n) : ∃ r : B, (coeffs 0 j : B) = t * r ∧ constantCoeff r = 0 := by
    have h := congrArg (fun v : A => (v : B)) (hcoeffs j)
    simp only [Fin.sum_univ_two, F, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    change s ^ 2 * (coeffs 0 j : B) + -(s * t) * (coeffs 1 j : B) = 0 at h
    have heq : s * (s * (coeffs 0 j : B)) = s * (t * (coeffs 1 j : B)) := by
      linear_combination h
    have hprod : t ∣ s * (coeffs 0 j : B) :=
      ⟨coeffs 1 j, mul_left_cancel₀ (X_ne_zero 0) heq⟩
    have hnots : ¬ t ∣ s := by simpa [s, t, X_dvd_X]
    have htprime : Prime t := X_prime
    obtain ⟨r, hr⟩ := (htprime.dvd_mul.mp hprod).resolve_left hnots
    refine ⟨r, hr, ?_⟩
    have hsr : sign r = -r := by
      have h' := congrArg sign hr
      rw [fixed, map_mul, show sign t = -t from aeval_X _ _, hr] at h'
      apply mul_left_cancel₀ (X_ne_zero 1)
      linear_combination h'
    have h' := congrArg (constantCoeff : B →+* k) hsr
    rw [constant_sign, map_neg] at h'
    apply (mul_eq_zero.mp (show (2 : k) * constantCoeff r = 0 by linear_combination h')).resolve_left
    exact two_ne_zero_k
  choose rs hrs hz using hdiv
  have hsum := hys 0
  change t = ∑ j, (coeffs 0 j : B) * ys j at hsum
  simp_rw [hrs, mul_assoc] at hsum
  rw [← Finset.mul_sum] at hsum
  have hone : (1 : B) = ∑ j, rs j * ys j :=
    mul_left_cancel₀ (X_ne_zero 1) (by simpa using hsum)
  have hf := congrArg (constantCoeff : B →+* k) hone
  simp [hz] at hf

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487032.main) := by
  intro H
  let φ : CommRingCat.of (↥A) ⟶ CommRingCat.of B :=
    CommRingCat.ofHom (algebraMap (↥A) B)
  let f := Spec.map φ
  have hφ : φ.hom.Finite := RingHom.finite_algebraMap.mpr finiteAB
  letI : IsFinite f := (IsFinite.SpecMap_iff φ).mpr hφ
  letI : IsNoetherianRing (↥A) := noetherianA
  letI : LocallyOfFinitePresentation f :=
    (LocallyOfFinitePresentation.SpecMap_iff φ).mpr
      (RingHom.FinitePresentation.of_finiteType.mp hφ.to_finiteType)
  letI : Module.Finite (↥A) B := finiteAB
  letI : Module.FinitePresentation (↥A) B := Module.finitePresentation_of_finite (↥A) B
  obtain ⟨U, hU, hflat⟩ :=
    genericFlatOpen (R := ↥A) (S := B) Subtype.val_injective
  obtain ⟨Z, g, I, _, hdis, hb, hfin, ht⟩ := H _ _ f U hflat
  letI : IsFinite g := hfin
  have hgen : (⊥ : PrimeSpectrum (↥A)) ∉ (I.support : Set (Spec (CommRingCat.of (↥A)))) := by
    rw [← genericPoint_eq_bot_of_affine (CommRingCat.of (↥A))]
    refine ((genericPoint_spec _).mem_open_set_iff I.support.isClosed.isOpen_compl).mpr ?_
    obtain ⟨x, hx⟩ := hU
    exact ⟨f x, Set.mem_univ _, fun h => Set.disjoint_left.mp hdis ⟨x, hx, rfl⟩ h⟩
  letI : IsIntegrallyClosed (↥A) := normalA
  letI : IsIso g := finiteBlowUpIso _ _ _ _ hgen hb
  have hf : Flat f := flatOfIsoStrictTransform f g I U hU hdis ht
  exact notFlatAB (RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp hf))
