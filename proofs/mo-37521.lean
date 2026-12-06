import OMAStatements.S_mo_37521

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Polynomial

namespace OMA.S_mo_37521

noncomputable section

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

theorem curve_relation (a : R) : cx a * cy a = scalar a a := by
  apply sub_eq_zero.mp
  change Ideal.Quotient.mk (Ideal.span {equation a}) (polyX R) *
    Ideal.Quotient.mk (Ideal.span {equation a}) (polyY R) -
    Ideal.Quotient.mk (Ideal.span {equation a}) (coefficients R a) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

def curveLift (a : R) (f : R →+* S) (x y : S) (h : x * y = f a) : CurveRing a →+* S := by
  let e := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom f x) y
  change (Poly2 R ⧸ Ideal.span {equation a}) →+* S
  apply Ideal.Quotient.lift _ e
  intro p hp
  have hker : Ideal.span {equation a} ≤ RingHom.ker e := by
    refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    change e (equation a) = 0
    simp [e, equation, polyX, polyY, coefficients, h]
  exact hker hp

@[simp] theorem curveLift_scalar (a : R) (f : R →+* S) (x y : S) (h : x * y = f a) (r : R) :
    curveLift a f x y h (scalar a r) = f r := by
  change (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom f x) y)
    (coefficients R r) = f r
  simp [coefficients]

@[simp] theorem curveLift_cx (a : R) (f : R →+* S) (x y : S) (h : x * y = f a) :
    curveLift a f x y h (cx a) = x := by
  change (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom f x) y) (polyX R) = x
  simp [polyX]

@[simp] theorem curveLift_cy (a : R) (f : R →+* S) (x y : S) (h : x * y = f a) :
    curveLift a f x y h (cy a) = y := by
  change (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom f x) y) (polyY R) = y
  simp [polyY]

theorem curve_hom_ext {a : R} {f g : CurveRing a →+* S}
    (hc : ∀ r, f (scalar a r) = g (scalar a r))
    (hx : f (cx a) = g (cx a)) (hy : f (cy a) = g (cy a)) :
    f = g := by
  have H : f.comp (quotientMap a) = g.comp (quotientMap a) := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext hc hx
    · exact hy
  apply RingHom.ext
  intro z
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {equation a})
    (show Poly2 R ⧸ Ideal.span {equation a} from z)
  have hz : quotientMap a p = z := hp
  rw [← hz]
  exact DFunLike.congr_fun H p

def curveMap (a : R) (b : S) (f : R →+* S) (h : f a = b) : CurveRing a →+* CurveRing b :=
  curveLift a ((scalar b).comp f) (cx b) (cy b) (by rw [curve_relation, RingHom.comp_apply, h])

@[simp] theorem curveMap_scalar (a : R) (b : S) (f : R →+* S) (h : f a = b) (r : R) :
    curveMap a b f h (scalar a r) = scalar b (f r) := curveLift_scalar ..

@[simp] theorem curveMap_x (a : R) (b : S) (f : R →+* S) (h : f a = b) :
    curveMap a b f h (cx a) = cx b := curveLift_cx ..

@[simp] theorem curveMap_y (a : R) (b : S) (f : R →+* S) (h : f a = b) :
    curveMap a b f h (cy a) = cy b := curveLift_cy ..

theorem curve_pushout (a : R) (b : S) (f : R →+* S) (h : f a = b) :
    IsPushout (catScalar a) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (R := CurveRing a) (S := CurveRing b) (curveMap a b f h))
      (catScalar b) := by
  let top := CommRingCat.ofHom (R := CurveRing a) (S := CurveRing b) (curveMap a b f h)
  have hw : catScalar a ≫ top = CommRingCat.ofHom f ≫ catScalar b := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun r ↦ curveMap_scalar a b f h r
  apply IsPushout.of_isColimit' ⟨hw⟩
  refine PushoutCocone.IsColimit.mk hw (fun s ↦ CommRingCat.ofHom (R := CurveRing b)
    (curveLift b s.inr.hom (s.inl.hom (cx a)) (s.inl.hom (cy a)) ?_)) ?_ ?_ ?_
  · rw [← map_mul, curve_relation, ← h]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) a
  · intro s
    apply CommRingCat.hom_ext
    apply curve_hom_ext
    · intro r
      simpa [top] using DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition.symm) r
    · simp [top]
    · simp [top]
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    simp
  · intro s m h₁ h₂
    apply CommRingCat.hom_ext
    apply curve_hom_ext
    · intro r
      simpa using DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h₂) r
    · simpa [top] using DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h₁) (cx a)
    · simpa [top] using DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h₁) (cy a)

theorem cut_unit (t : R) :
    IsUnit ((algebraMap (CurveRing (0 : R)) (Punctured t)) (cut t)) :=
  IsLocalization.Away.algebraMap_isUnit (S := Punctured t) (cut t)

theorem node_units_same_value {K : Type} [Field K]
    (f g : CurveRing (0 : K) →+* K)
    (hf : ∀ k, f (scalar (0 : K) k) = k) (hg : ∀ k, g (scalar (0 : K) k) = k)
    (u : CurveRing (0 : K)) (hu : IsUnit u) : f u = g u := by
  let origin : CurveRing (0 : K) →+* K := curveLift 0 (RingHom.id _) 0 0 (by simp)
  have hpoint (e : CurveRing (0 : K) →+* K) (he : ∀ k, e (scalar (0 : K) k) = k) :
      e u = origin u := by
    have hexy : e (cx 0) * e (cy 0) = 0 := by rw [← map_mul, curve_relation, he]
    rcases mul_eq_zero.mp hexy with hx | hy
    · let p : CurveRing (0 : K) →+* K[X] :=
        curveLift 0 Polynomial.C 0 Polynomial.X (by simp)
      have h₁ : (Polynomial.evalRingHom (e (cy 0))).comp p = e := by
        apply curve_hom_ext
        · intro r; simp [p, he]
        · simp [p, hx]
        · simp [p]
      have h₂ : (Polynomial.evalRingHom 0).comp p = origin := by
        apply curve_hom_ext <;> simp [p, origin]
      obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp (hu.map p)
      rw [← h₁, ← h₂]
      simp [← hr]
    · let p : CurveRing (0 : K) →+* K[X] :=
        curveLift 0 Polynomial.C Polynomial.X 0 (by simp)
      have h₁ : (Polynomial.evalRingHom (e (cx 0))).comp p = e := by
        apply curve_hom_ext
        · intro r; simp [p, he]
        · simp [p]
        · simp [p, hy]
      have h₂ : (Polynomial.evalRingHom 0).comp p = origin := by
        apply curve_hom_ext <;> simp [p, origin]
      obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp (hu.map p)
      rw [← h₁, ← h₂]
      simp [← hr]
  exact (hpoint f hf).trans (hpoint g hg).symm

private theorem curve_x_unit {K : Type} [Field K] {a : K} (ha : a ≠ 0) :
    IsUnit (cx a) :=
  isUnit_of_mul_isUnit_left <| by
    rw [curve_relation]
    exact (isUnit_iff_ne_zero.mpr ha).map (scalar a)

theorem curve_no_zero_divisors {K : Type} [Field K] {a : K} (ha : a ≠ 0) :
    NoZeroDivisors (CurveRing a) := by
  let L := Localization.Away (Polynomial.X : K[X])
  let j : K[X] →+* L := algebraMap _ _
  let jx : L := j Polynomial.X
  have hu : IsUnit jx :=
    IsLocalization.Away.algebraMap_isUnit (S := L) (Polynomial.X : K[X])
  let i : K →+* L := j.comp Polynomial.C
  let v : L := i a * (↑hu.unit⁻¹ : L)
  have hv : jx * v = i a := by
    change jx * (i a * (↑hu.unit⁻¹ : L)) = _
    have hcancel : jx * (↑hu.unit⁻¹ : L) = 1 := by
      simpa only [hu.unit_spec] using Units.mul_inv hu.unit
    rw [mul_left_comm, hcancel, mul_one]
  let f : CurveRing a →+* L := curveLift a i jx v hv
  let g : L →+* CurveRing a :=
    Localization.awayLift (Polynomial.eval₂RingHom (scalar a) (cx a)) Polynomial.X
      (by simpa using curve_x_unit ha)
  have gx : g jx = cx a := by
    change g (algebraMap K[X] L Polynomial.X) = _
    simp [g, Localization.awayLift]
  have gi (k : K) : g (i k) = scalar a k := by
    change g (algebraMap K[X] L (Polynomial.C k)) = _
    simp [g, Localization.awayLift]
  have hf : g.comp f = RingHom.id _ := by
    apply curve_hom_ext
    · intro r
      simp [f, gi]
    · simp [f, gx]
    · change g (f (cy a)) = cy a
      rw [curveLift_cy]
      have hinv : IsUnit (cx a) := curve_x_unit ha
      apply hinv.mul_right_inj.mp
      rw [← gx, ← map_mul, hv, gi, gx, curve_relation]
  have hf_inj : Function.Injective f := by
    have hleft : Function.LeftInverse g f := fun x ↦ DFunLike.congr_fun hf x
    exact hleft.injective
  let : IsDomain L := IsLocalization.isDomain_of_le_nonZeroDivisors L
    (show Submonoid.powers (Polynomial.X : K[X]) ≤ nonZeroDivisors K[X] from
      Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero))
  exact Function.Injective.noZeroDivisors f hf_inj (map_zero _) (map_mul _)

def punctEval {K : Type} [Field K] (t x y : K)
    (hxy : x * y = 0) (hx : 1 - t * x ≠ 0) : Punctured t →+* K :=
  Localization.awayLift (curveLift 0 (RingHom.id K) x y hxy) (cut t)
    (isUnit_iff_ne_zero.mpr (by simpa [cut] using hx))

theorem punctEval_scalar {K : Type} [Field K] (t x y : K)
    (hxy : x * y = 0) (hx : 1 - t * x ≠ 0) (k : K) :
    punctEval t x y hxy hx (punctScalar t k) = k := by
  change punctEval t x y hxy hx (algebraMap (CurveRing (0 : K)) _ (scalar (0 : K) k)) = _
  simp [punctEval, Localization.awayLift]

theorem punctured_not_curve {K : Type} [Field K] [CharZero K] {c : K} (hc : c ≠ 0)
    (a : K) (e : CurveRing a ≃+* Punctured c)
    (he : ∀ k, e (scalar a k) = punctScalar c k) : False := by
  by_cases ha : a = 0
  · subst a
    let u : Punctured c := algebraMap (CurveRing (0 : K)) (Punctured c) (cut c)
    have h2 : 1 - c * (2 / c) = (-1 : K) := by field_simp; ring
    let p := punctEval c 0 0 (by simp) (by simp)
    let q := punctEval c (2 / c) 0 (by simp) (by rw [h2]; simp)
    have hu : IsUnit (e.symm u) := (cut_unit c).map e.symm
    have h := node_units_same_value (p.comp e.toRingHom) (q.comp e.toRingHom)
      (fun k ↦ by change p (e (scalar 0 k)) = k; rw [he]; exact punctEval_scalar ..)
      (fun k ↦ by change q (e (scalar 0 k)) = k; rw [he]; exact punctEval_scalar ..)
      (e.symm u) hu
    change p (e (e.symm u)) = q (e (e.symm u)) at h
    rw [e.apply_symm_apply] at h
    have hp : p u = 1 := by
      dsimp only [p, u, punctEval, Localization.awayLift]
      rw [IsLocalization.Away.lift_eq]
      simp [cut]
    have hq : q u = -1 := by
      dsimp only [q, u, punctEval, Localization.awayLift]
      rw [IsLocalization.Away.lift_eq]
      simpa [cut] using h2
    rw [hp, hq] at h
    norm_num at h
  · let j : CurveRing (0 : K) →+* Punctured c :=
      algebraMap (CurveRing (0 : K)) (Punctured c)
    have h : j (cx 0) * j (cy 0) = 0 := by rw [← map_mul, curve_relation, map_zero, map_zero]
    let := curve_no_zero_divisors ha
    have h' : e.symm (j (cx 0)) * e.symm (j (cy 0)) = 0 := by
      rw [← map_mul, h, map_zero]
    have hxy : j (cx 0) = 0 ∨ j (cy 0) = 0 := by
      simpa using (mul_eq_zero.mp h' : _)
    rcases hxy with h0 | h0
    · have h2 : 1 - c * (2 / c) = (-1 : K) := by field_simp; ring
      let q := punctEval c (2 / c) 0 (by simp) (by rw [h2]; simp)
      have hq : q (j (cx 0)) ≠ 0 := by
        change punctEval c (2 / c) 0 _ _ (algebraMap (CurveRing (0 : K)) _
          (cx 0)) ≠ 0
        simp [punctEval, Localization.awayLift, hc]
      exact hq (by rw [h0, map_zero])
    · let q := punctEval c 0 1 (by simp) (by simp)
      have hq : q (j (cy 0)) ≠ 0 := by
        change punctEval c 0 1 _ _ (algebraMap (CurveRing (0 : K)) _ (cy 0)) ≠ 0
        simp [punctEval, Localization.awayLift]
      exact hq (by rw [h0, map_zero])

abbrev punctIn (t : R) : CurveRing (0 : R) →+* Punctured t := algebraMap _ _

abbrev nodeMap (f : R →+* S) : CurveRing (0 : R) →+* CurveRing (0 : S) :=
  curveMap (0 : R) (0 : S) f (map_zero f)

theorem nodeMap_cut (t : R) (f : R →+* S) :
    nodeMap f (cut t) = cut (f t) := by
  simp [cut, nodeMap]

def punctMap (t : R) (f : R →+* S) : Punctured t →+* Punctured (f t) :=
  Localization.awayLift ((punctIn (f t)).comp (nodeMap f)) (cut t)
    (by rw [RingHom.comp_apply, nodeMap_cut]; exact cut_unit (f t))

theorem punct_pushout (t : R) (f : R →+* S) :
    IsPushout (catPunctScalar t) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (R := Punctured t) (S := Punctured (f t)) (punctMap t f))
      (catPunctScalar (f t)) := by
  let : IsLocalization ((Submonoid.powers (cut t)).map (nodeMap f)) (Punctured (f t)) := by
    rw [Submonoid.map_powers, nodeMap_cut]
    infer_instance
  have hloc :=
    CommRingCat.isPushout_of_isLocalization (nodeMap f) (punctMap t f)
      (by
        unfold punctMap Localization.awayLift
        rw [IsLocalization.Away.lift_comp]) (Submonoid.powers (cut t))
  exact (curve_pushout (0 : R) (0 : S) f (map_zero f)).paste_horiz hloc.flip

theorem example_flat : Flat exampleFamily := by
  have ht : Flat (Spec.map (catScalar (0 : BaseRing))) := by
    have hpb := isPullback_SpecMap_of_isPushout _ _ _ _
      (curve_pushout (0 : ℂ) (0 : BaseRing) (Polynomial.C : ℂ →+* BaseRing) (map_zero _))
    have h0 : Flat (Spec.map (catScalar (0 : ℂ))) :=
      Flat.SpecMap_iff.mpr (RingHom.Flat.of_isField (Field.toIsField ℂ) _)
    exact MorphismProperty.of_isPullback hpb h0
  have hu : Flat (Spec.map (CommRingCat.ofHom (punctIn parameter))) :=
    Flat.SpecMap_iff.mpr (RingHom.Flat.holdsForLocalizationAway (Punctured parameter) (cut parameter))
  have hcomp : catPunctScalar parameter =
      catScalar (0 : BaseRing) ≫ CommRingCat.ofHom (punctIn parameter) := rfl
  rw [exampleFamily, hcomp, Spec.map_comp]
  exact MorphismProperty.comp_mem @Flat _ _ hu ht

def splitExample : Punctured parameter →+* BaseRing :=
  Localization.awayLift (curveLift 0 (RingHom.id BaseRing) 0 0 (by simp)) (cut parameter)
    (by simp [cut])

theorem example_section :
    Spec.map (CommRingCat.ofHom splitExample) ≫ exampleFamily = 𝟙 Line := by
  rw [exampleFamily, ← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change splitExample (punctIn parameter (scalar (0 : BaseRing) r)) = r
  simp [splitExample, punctIn, Localization.awayLift]

theorem example_surjective : Surjective exampleFamily := by
  constructor
  intro y
  refine ⟨Spec.map (CommRingCat.ofHom splitExample) y, ?_⟩
  exact congrArg (fun f : Line ⟶ Line ↦ f y) example_section

theorem example_pullback {K : Type} [Field K] (f : BaseRing →+* K) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (R := Punctured parameter) (S := Punctured (f parameter))
        (punctMap parameter f)))
      (Spec.map (catPunctScalar (f parameter))) exampleFamily
      (Spec.map (CommRingCat.ofHom f)) := by
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (punct_pushout parameter f)

theorem standard_pullback {K : Type} [Field K] (f : BaseRing →+* K) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (R := CurveRing parameter) (S := CurveRing (f parameter))
        (curveMap parameter (f parameter) f rfl)))
      (Spec.map (catScalar (f parameter))) standardFamily
      (Spec.map (CommRingCat.ofHom f)) := by
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (curve_pushout parameter (f parameter) f rfl)

theorem example_origin :
    Nonempty (pullback exampleFamily originMap ≅ zeroNode) := by
  let f : BaseRing →+* ℂ := Polynomial.evalRingHom 0
  have h := (example_pullback f).isoPullback.symm
  have hparam : f parameter = 0 := Polynomial.eval_X
  have h0 : cut (f parameter) = 1 := by simp [cut, hparam]
  let e : CurveRing (0 : ℂ) ≃ₐ[CurveRing (0 : ℂ)] Punctured (f parameter) :=
    IsLocalization.atUnit _ _ (cut (f parameter)) (by rw [h0]; exact isUnit_one)
  exact ⟨h ≪≫ Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op⟩

abbrev GenericField := FractionRing BaseRing
def genericMap : Spec (CommRingCat.of GenericField) ⟶ Line :=
  Spec.map (CommRingCat.ofHom (algebraMap BaseRing GenericField))

def genericPrime : Line := ⟨⊥, Ideal.isPrime_bot⟩

private theorem genericMap_apply (x : Spec (CommRingCat.of GenericField)) :
    genericMap x = genericPrime := by
  apply PrimeSpectrum.ext
  change x.asIdeal.comap (algebraMap BaseRing GenericField) = ⊥
  rw [(x.asIdeal.eq_bot_or_top).resolve_right x.isPrime.ne_top, ← RingHom.ker]
  rw [RingHom.ker_eq_bot_iff_eq_zero]
  intro r hr
  exact IsFractionRing.injective BaseRing GenericField (hr.trans (map_zero _).symm)

private theorem generic_mem (U : Line.Opens) {p : Line} (hp : p ∈ U) :
    genericPrime ∈ U := by
  obtain ⟨_, ⟨f, rfl⟩, hpf, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp U.isOpen p hp
  apply hsub
  change f ∉ (⊥ : Ideal BaseRing)
  intro hf
  have hf0 : f = 0 := Ideal.mem_bot.mp hf
  exact hpf (by simp [hf0])

private theorem generic_range (U : Line.Opens) {p : Line} (hp : p ∈ U) :
    Set.range genericMap ⊆ Set.range U.ι := by
  rintro _ ⟨x, rfl⟩
  rw [genericMap_apply]
  exact ⟨⟨genericPrime, generic_mem U hp⟩, rfl⟩

private theorem punctured_spec_not_curve {K : Type} [Field K] [CharZero K] {c : K}
    (hc : c ≠ 0) (a : K)
    (e : Spec (CommRingCat.of (Punctured c)) ≅ Spec (CommRingCat.of (CurveRing a)))
    (he : e.hom ≫ Spec.map (catScalar a) = Spec.map (catPunctScalar c)) : False := by
  let r : CommRingCat.of (CurveRing a) ≅ CommRingCat.of (Punctured c) :=
    { hom := Spec.preimage e.hom
      inv := Spec.preimage e.inv
      hom_inv_id := Spec.map_injective (by simp [Spec.map_comp])
      inv_hom_id := Spec.map_injective (by simp [Spec.map_comp]) }
  have h : catScalar a ≫ r.hom = catPunctScalar c := by
    apply Spec.map_injective
    simpa [Spec.map_comp, r] using he
  exact punctured_not_curve hc a r.commRingCatIsoToRingEquiv (fun k ↦
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) k)

theorem no_zariski_pullback (U : Line.Opens) {p : Line} (hp : p ∈ U)
    (f : U.toScheme ⟶ Line)
    (h : pullback exampleFamily U.ι ⟶ Spec (CommRingCat.of (CurveRing parameter))) :
    ¬ IsPullback h (pullback.snd exampleFamily U.ι) standardFamily f := by
  intro H
  let ψ := IsOpenImmersion.lift U.ι genericMap (generic_range U hp)
  let cf := algebraMap BaseRing GenericField
  let af := (Spec.preimage (ψ ≫ f)).hom
  have hψ : ψ ≫ U.ι = Spec.map (CommRingCat.ofHom cf) :=
    IsOpenImmersion.lift_fac _ _ _
  have hφ : ψ ≫ f = Spec.map (CommRingCat.ofHom af) := by
    simp [af]
  have h0 := IsPullback.of_hasPullback (pullback.snd exampleFamily U.ι) ψ
  have hex := h0.paste_horiz (IsPullback.of_hasPullback exampleFamily U.ι)
  rw [hψ] at hex
  have hstd := h0.paste_horiz H
  rw [hφ] at hstd
  let e1 := (example_pullback cf).isoIsPullback _ _ hex
  let e2 := hstd.isoIsPullback _ _ (standard_pullback af)
  let e := e1 ≪≫ e2
  have he : e.hom ≫ Spec.map (catScalar (af parameter)) =
      Spec.map (catPunctScalar (cf parameter)) := by
    simp [e, e1, e2]
  have hc : cf parameter ≠ 0 :=
    fun hzero ↦ Polynomial.X_ne_zero ((IsFractionRing.injective BaseRing GenericField)
      (hzero.trans cf.map_zero.symm))
  exact punctured_spec_not_curve hc (af parameter) e he

end

end OMA.S_mo_37521

open OMA.S_mo_37521 in
theorem OMA.solution : type_of% @OMA.S_mo_37521.main := by
  refine ⟨example_flat, example_surjective, example_origin, ?_⟩
  intro U hU f h
  obtain ⟨p, hp⟩ := hU
  exact no_zariski_pullback U hp f h
