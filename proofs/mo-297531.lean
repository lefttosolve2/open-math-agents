import OMAStatements.S_mo_297531

namespace MO297531

theorem d_ne_zero : d ≠ 0 := by
  intro h
  have him := congrArg (fun z : Quad => z.im) h
  simpa [d] using him

theorem d_sq : d ^ 2 = algebraMap ℚ Quad 2 := by
  simpa [d, pow_two] using
    (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (R := ℚ) (a := 2) (b := 0))

def sigma : Quad ≃+* Quad where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_mul' x y := (star_mul x y).trans (mul_comm _ _)
  map_add' := star_add

@[simp] theorem sigma_d : sigma d = -d := by
  change star d = -d
  apply QuadraticAlgebra.ext <;> simp [d]

@[simp] theorem sigma_sigma (x : Quad) : sigma (sigma x) = x :=
  star_star x

@[simp] theorem sigma_algebraMap (r : ℚ) :
    sigma (algebraMap ℚ Quad r) = algebraMap ℚ Quad r := by
  change star (algebraMap ℚ Quad r) = algebraMap ℚ Quad r
  apply QuadraticAlgebra.ext <;> simp

theorem sigma_d_ne_d : sigma d ≠ d := by
  rw [sigma_d]
  intro h
  have him := congrArg (fun z : Quad => z.im) h
  norm_num [d] at him

private theorem sqrt_two_relation :
    Real.sqrt 2 * Real.sqrt 2 = (2 : ℚ) • (1 : ℝ) + (0 : ℚ) • Real.sqrt 2 := by
  simpa [Algebra.smul_def, pow_two] using
    (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))

noncomputable def realEmbedding : Quad →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨Real.sqrt 2, sqrt_two_relation⟩

@[simp] theorem realEmbedding_d : realEmbedding d = Real.sqrt 2 := by
  change (0 : ℚ) • (1 : ℝ) + (1 : ℚ) • Real.sqrt 2 = Real.sqrt 2
  simp

theorem realEmbedding_d_pos : 0 < realEmbedding d := by
  rw [realEmbedding_d]
  exact Real.sqrt_pos.2 (by norm_num)

end MO297531

open Polynomial Set

namespace ProjectiveInvariant

variable {K : Type*} [Field K] [Algebra K ℝ]

abbrev PolyAway (f : Polynomial K) := Localization.Away f

noncomputable def coord (f : Polynomial K) : PolyAway f :=
  algebraMap (Polynomial K) (PolyAway f) X

noncomputable def realEval (f : Polynomial K) (r : ℝ) (hr : aeval r f ≠ 0) : PolyAway f →ₐ[K] ℝ :=
  IsLocalization.Away.liftAlgHom f (isUnit_iff_ne_zero.mpr hr : IsUnit (aeval r f))

@[simp] theorem realEval_polynomial (f p : Polynomial K) (r : ℝ) (hr : aeval r f ≠ 0) :
    realEval f r hr (algebraMap (Polynomial K) (PolyAway f) p) = aeval r p := by
  simp [realEval]

@[simp] theorem realEval_coord (f : Polynomial K) (r : ℝ) (hr : aeval r f ≠ 0) :
    realEval f r hr (coord f) = r := by simp [coord]

theorem restriction_eq_aeval (f : Polynomial K) (g : PolyAway f →ₐ[K] ℝ) (p : Polynomial K) :
    g (algebraMap (Polynomial K) (PolyAway f) p) = aeval (g (coord f)) p := by
  let h := g.comp (IsScalarTower.toAlgHom K (Polynomial K) (PolyAway f))
  have heq : h = aeval (g (coord f)) := Polynomial.algHom_ext (by simp [h, coord])
  exact DFunLike.congr_fun heq p

theorem realEval_unique (f : Polynomial K) (g : PolyAway f →ₐ[K] ℝ)
    (h : aeval (g (coord f)) f ≠ 0) : realEval f (g (coord f)) h = g := by
  apply AlgHom.coe_ringHom_injective
  exact IsLocalization.lift_unique _ (fun p => restriction_eq_aeval f g p)

theorem realEval_parameter_continuous (f : Polynomial K) (h : ∀ r : ℝ, aeval r f ≠ 0)
    (p : PolyAway f) : Continuous (fun r => realEval f r (h r) p) := by
  obtain ⟨n, q, hq⟩ := IsLocalization.Away.surj f p
  have heq (r : ℝ) : realEval f r (h r) p = aeval r q / (aeval r f) ^ n := by
    rw [eq_div_iff (pow_ne_zero n (h r))]
    have := congrArg (realEval f r (h r)) hq
    simpa only [map_mul, map_pow, realEval_polynomial] using this
  simp_rw [heq]
  exact q.continuous_aeval.div (f.continuous_aeval.pow n) (fun r => pow_ne_zero n (h r))

/-- Localization away from `X²-d` and away from `X²+d` yields different
`K`-algebras whenever a fixed real embedding sends `d` to a positive number. -/
theorem localization_not_algEquiv (d : K) (hd : 0 < algebraMap K ℝ d) :
    IsEmpty (PolyAway (X ^ 2 - C d) ≃ₐ[K] PolyAway (X ^ 2 + C d)) := by
  let minus : Polynomial K := X ^ 2 - C d
  let plus : Polynomial K := X ^ 2 + C d
  let a : ℝ := algebraMap K ℝ d
  let root := Real.sqrt a
  have hs : root ^ 2 = a := Real.sq_sqrt hd.le
  have hp : 0 < root := Real.sqrt_pos.2 hd
  have hplus : ∀ r : ℝ, aeval r plus ≠ 0 := by
    intro r
    change aeval r (X ^ 2 + C d) ≠ 0
    simp only [map_add, map_pow, aeval_X, aeval_C]
    linarith [sq_nonneg r]
  constructor
  intro e
  let e' : PolyAway minus ≃ₐ[K] PolyAway plus := e
  let F : ℝ → ℝ := fun r => realEval plus r (hplus r) (e' (coord minus))
  have hF : Continuous F := realEval_parameter_continuous plus hplus _
  have hAvoid (r : ℝ) : F r ^ 2 ≠ a := by
    let g : PolyAway minus →ₐ[K] ℝ := (realEval plus r (hplus r)).comp e'.toAlgHom
    have hu := (IsLocalization.Away.algebraMap_isUnit (S := PolyAway minus) minus).map g
    rw [restriction_eq_aeval minus g minus] at hu
    have hn := hu.ne_zero
    change aeval (F r) (X ^ 2 - C d) ≠ 0 at hn
    simpa only [map_sub, map_pow, aeval_X, aeval_C, sub_ne_zero] using hn
  have hHit (s : ℝ) (h : s ^ 2 ≠ a) : ∃ r, F r = s := by
    have hn : aeval s minus ≠ 0 := by
      change aeval s (X ^ 2 - C d) ≠ 0
      simpa only [map_sub, map_pow, aeval_X, aeval_C, sub_ne_zero] using h
    let g := (realEval minus s hn).comp e'.symm.toAlgHom
    refine ⟨g (coord plus), ?_⟩
    have hge := realEval_unique plus g (hplus (g (coord plus)))
    change realEval plus _ _ (e' (coord minus)) = s
    rw [hge]
    simp [g]
  obtain ⟨r₀, hr₀⟩ := hHit 0 (by change (0 : ℝ) ^ 2 ≠ a; norm_num; linarith)
  obtain ⟨r₁, hr₁⟩ := hHit (root + 1) (by intro he; nlinarith)
  have hi : root ∈ uIcc (F r₀) (F r₁) := by
    rw [hr₀, hr₁]
    exact mem_uIcc_of_le hp.le (by linarith)
  obtain ⟨r, _, hr⟩ := intermediate_value_uIcc hF.continuousOn hi
  exact hAvoid r (by rw [hr, hs])

end ProjectiveInvariant

open CategoryTheory

namespace ProjectiveInvariant

universe v u

variable {C : Type u} [Category.{v} C]

private def changeSource {P Q X : C} (i : P ≅ Q) : (Q ⟶ X) ≃ (P ⟶ X) where
  toFun f := i.hom ≫ f
  invFun f := i.inv ≫ f
  left_inv _ := by simp
  right_inv _ := by simp

private def changeTarget {P Q X : C} (i : P ≅ Q) : (X ⟶ P) ≃ (X ⟶ Q) where
  toFun f := f ≫ i.hom
  invFun f := f ≫ i.inv
  left_inv _ := by simp
  right_inv _ := by simp

/-- Transport of the source-automorphism orbit sets under an equivalence. -/
def mapsFromEquiv (E : C ≌ C) {P Q X : C} (i : Q ≅ E.functor.obj P) :
    mapsFrom P X ≃ mapsFrom Q (E.functor.obj X) := by
  let FF := E.fullyFaithfulFunctor
  refine Quotient.congr (FF.homEquiv.trans (changeSource i)) (fun f g => ?_)
  change (∃ a : P ≅ P, a.hom ≫ f = g) ↔
    ∃ b : Q ≅ Q, b.hom ≫ i.hom ≫ E.functor.map f = i.hom ≫ E.functor.map g
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(i.trans (E.functor.mapIso a)).trans i.symm, ?_⟩
    simp [Category.assoc, ← E.functor.map_comp, ha]
  · rintro ⟨b, hb⟩
    let a := FF.preimageIso ((i.symm.trans b).trans i)
    refine ⟨a, FF.map_injective ?_⟩
    rw [E.functor.map_comp]
    have ha : E.functor.map a.hom = i.inv ≫ b.hom ≫ i.hom := by
      simp [a, Category.assoc]
    rw [ha]
    simpa [Category.assoc] using congrArg (fun h => i.inv ≫ h) hb

/-- Transport of the target-automorphism orbit sets under an equivalence. -/
def mapsToEquiv (E : C ≌ C) {P Q X : C} (i : Q ≅ E.functor.obj P) :
    mapsTo X P ≃ mapsTo (E.functor.obj X) Q := by
  let FF := E.fullyFaithfulFunctor
  refine Quotient.congr (FF.homEquiv.trans (changeTarget i.symm)) (fun f g => ?_)
  change (∃ a : P ≅ P, f ≫ a.hom = g) ↔
    ∃ b : Q ≅ Q, (E.functor.map f ≫ i.inv) ≫ b.hom = E.functor.map g ≫ i.inv
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(i.trans (E.functor.mapIso a)).trans i.symm, ?_⟩
    have ht := congrArg (fun h => E.functor.map h ≫ i.inv) ha
    simpa [E.functor.map_comp, Category.assoc] using ht
  · rintro ⟨b, hb⟩
    let a := FF.preimageIso ((i.symm.trans b).trans i)
    refine ⟨a, FF.map_injective ?_⟩
    rw [E.functor.map_comp]
    have ha : E.functor.map a.hom = i.inv ≫ b.hom ≫ i.hom := by
      simp [a, Category.assoc]
    rw [ha]
    simpa [Category.assoc] using congrArg (fun h => h ≫ i.hom) hb

def mapsFromTargetIso {P X Y : C} (i : X ≅ Y) : mapsFrom P X ≃ mapsFrom P Y := by
  refine Quotient.congr (changeTarget i) (fun f g => ?_)
  change (∃ a : P ≅ P, a.hom ≫ f = g) ↔
    ∃ a : P ≅ P, a.hom ≫ (f ≫ i.hom) = g ≫ i.hom
  constructor
  · rintro ⟨a, h⟩
    exact ⟨a, by rw [← Category.assoc, h]⟩
  · rintro ⟨a, h⟩
    exact ⟨a, (cancel_mono i.hom).1 (by simpa [Category.assoc] using h)⟩

def mapsToSourceIso {P X Y : C} (i : Y ≅ X) : mapsTo X P ≃ mapsTo Y P := by
  refine Quotient.congr (changeSource i) (fun f g => ?_)
  change (∃ a : P ≅ P, f ≫ a.hom = g) ↔
    ∃ a : P ≅ P, (i.hom ≫ f) ≫ a.hom = i.hom ≫ g
  constructor
  · rintro ⟨a, h⟩
    exact ⟨a, by rw [Category.assoc, h]⟩
  · rintro ⟨a, h⟩
    exact ⟨a, (cancel_epi i.hom).1 (by simpa [Category.assoc] using h)⟩

end ProjectiveInvariant

open CategoryTheory AlgebraicGeometry

namespace ProjectiveInvariant

variable (k : Type u) [Field k]

noncomputable section

local instance (n : ℕ) : GradedAlgebra (grading k n) := MvPolynomial.gradedAlgebra

variable {k}

private theorem symm_comp (σ : k ≃+* k) :
    σ.symm.toRingHom.comp σ.toRingHom = RingHom.id k :=
  RingHom.ext σ.symm_apply_apply

private theorem comp_symm (σ : k ≃+* k) :
    σ.toRingHom.comp σ.symm.toRingHom = RingHom.id k :=
  RingHom.ext σ.apply_symm_apply

/-- The isomorphism of the base scheme induced contravariantly by a field automorphism. -/
def baseIso (σ : k ≃+* k) : Spec (CommRingCat.of k) ≅ Spec (CommRingCat.of k) where
  hom := Spec.map (CommRingCat.ofHom σ.toRingHom)
  inv := Spec.map (CommRingCat.ofHom σ.symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, comp_symm σ]
    exact Spec.map_id _
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, symm_comp σ]
    exact Spec.map_id _

private def semilinear (σ : k ≃+* k) (n : ℕ) : grading k n →+*ᵍ grading k n where
  __ := MvPolynomial.map σ.toRingHom
  map_mem {i} {p} hp := ((MvPolynomial.mem_homogeneousSubmodule i p).mp hp).map _

private theorem semilinear_cancel (σ : k ≃+* k) (n : ℕ)
    (p : MvPolynomial (Fin (n + 1)) k) :
    semilinear σ.symm n (semilinear σ n p) = p := by
  change MvPolynomial.map σ.symm.toRingHom (MvPolynomial.map σ.toRingHom p) = p
  rw [MvPolynomial.map_map, symm_comp, MvPolynomial.map_id]

private theorem semilinear_comp (σ : k ≃+* k) (n : ℕ) :
    (semilinear σ.symm n).comp (semilinear σ n) = GradedRingHom.id (grading k n) :=
  GradedRingHom.ext (semilinear_cancel σ n)

private theorem semilinear_cancel_symm (σ : k ≃+* k) (n : ℕ)
    (p : MvPolynomial (Fin (n + 1)) k) :
    semilinear σ n (semilinear σ.symm n p) = p := by
  change MvPolynomial.map σ.toRingHom (MvPolynomial.map σ.symm.toRingHom p) = p
  rw [MvPolynomial.map_map, comp_symm, MvPolynomial.map_id]

private theorem semilinear_comp_symm (σ : k ≃+* k) (n : ℕ) :
    (semilinear σ n).comp (semilinear σ.symm n) = GradedRingHom.id (grading k n) :=
  GradedRingHom.ext (semilinear_cancel_symm σ n)

private theorem semilinear_irrelevant (σ : k ≃+* k) (n : ℕ) :
    HomogeneousIdeal.irrelevant (grading k n) ≤
      (HomogeneousIdeal.irrelevant (grading k n)).map (semilinear σ n) := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro i hi p hp
  let I := (HomogeneousIdeal.irrelevant (grading k n)).toIdeal
  change p ∈ I.map (semilinear σ n)
  have hmem : semilinear σ.symm n p ∈ I :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ hi ((semilinear σ.symm n).2 hp)
  simpa only [semilinear_cancel_symm] using (Ideal.mem_map_of_mem (semilinear σ n) hmem)

private theorem proj_map_id_of_eq (n : ℕ) {f : grading k n →+*ᵍ grading k n}
    (hf : HomogeneousIdeal.irrelevant (grading k n) ≤
      (HomogeneousIdeal.irrelevant (grading k n)).map f)
    (h : f = GradedRingHom.id (grading k n)) :
    Proj.map f hf = 𝟙 _ := by
  subst f
  exact Proj.map_id

private def projIso (σ : k ≃+* k) (n : ℕ) :
    (projectiveObject k n).left ≅ (projectiveObject k n).left where
  hom := Proj.map (semilinear σ n) (semilinear_irrelevant σ n)
  inv := Proj.map (semilinear σ.symm n) (semilinear_irrelevant σ.symm n)
  hom_inv_id := by
    change Proj.map (semilinear σ n) _ ≫ Proj.map (semilinear σ.symm n) _ = 𝟙 _
    rw [← Proj.map_comp]
    exact proj_map_id_of_eq n _ (semilinear_comp_symm σ n)
  inv_hom_id := by
    change Proj.map (semilinear σ.symm n) _ ≫ Proj.map (semilinear σ n) _ = 𝟙 _
    rw [← Proj.map_comp]
    exact proj_map_id_of_eq n _ (semilinear_comp σ n)

open HomogeneousLocalization

private theorem chart_constants (σ : k ≃+* k) (n : ℕ)
    (p : MvPolynomial (Fin (n + 1)) k) :
    (Away.map (semilinear σ n) p).comp
        ((fromZeroRingHom (grading k n) _).comp (constants k n)) =
      (fromZeroRingHom (grading k n) _).comp ((constants k n).comp σ.toRingHom) := by
  apply RingHom.ext
  intro a
  change (Away.map (semilinear σ n) p)
      (HomogeneousLocalization.mk ⟨0, constants k n a, 1, one_mem _⟩) =
    HomogeneousLocalization.mk ⟨0, constants k n (σ a), 1, one_mem _⟩
  rw [Away.map, HomogeneousLocalization.map_mk]
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mk]
  change Localization.mk (MvPolynomial.map σ.toRingHom (MvPolynomial.C a))
      ⟨MvPolynomial.map σ.toRingHom 1, _⟩ =
    Localization.mk (MvPolynomial.C (σ a)) ⟨1, _⟩
  exact congrArg₂ Localization.mk (MvPolynomial.map_C _ _) (Subtype.ext (map_one _))

private theorem projective_structure (σ : k ≃+* k) (n : ℕ) :
    (projIso σ n).hom ≫ (projectiveObject k n).hom =
      (projectiveObject k n).hom ≫ (baseIso σ).hom := by
  let f := semilinear σ n
  let hf := semilinear_irrelevant σ n
  let z := Proj.toSpecZero (grading k n)
  let c := Spec.map (CommRingCat.ofHom (constants k n))
  let b := Spec.map (CommRingCat.ofHom σ.toRingHom)
  change Proj.map f hf ≫ (z ≫ c) = (z ≫ c) ≫ b
  refine (Proj.mapAffineOpenCover f hf).openCover.hom_ext _ _ fun s ↦ ?_
  let d : ℕ := s.1
  let q : MvPolynomial (Fin (n + 1)) k := s.2
  have hq : q ∈ grading k n d := s.2.2
  have hd : 0 < d := s.1.2
  let j : Spec (CommRingCat.of (Away (grading k n) (f q))) ⟶ Proj (grading k n) :=
    Proj.awayι (grading k n) (f q) (f.2 hq) hd
  let j' : Spec (CommRingCat.of (Away (grading k n) q)) ⟶ Proj (grading k n) :=
    Proj.awayι (grading k n) q hq hd
  let m := Spec.map (CommRingCat.ofHom (Away.map f q))
  let l := Spec.map (CommRingCat.ofHom (fromZeroRingHom (grading k n) (Submonoid.powers q)))
  let r := Spec.map (CommRingCat.ofHom (fromZeroRingHom (grading k n) (Submonoid.powers (f q))))
  have hmap : j ≫ Proj.map f hf = m ≫ j' := Proj.awayι_comp_map f hf hd q hq
  have hj' : j' ≫ z = l := Proj.awayι_toSpecZero (grading k n) q hq hd
  have hj : j ≫ z = r := Proj.awayι_toSpecZero (grading k n) (f q) (f.2 hq) hd
  change j ≫ (Proj.map f hf ≫ (z ≫ c)) = j ≫ ((z ≫ c) ≫ b)
  calc
    _ = (j ≫ Proj.map f hf) ≫ (z ≫ c) := by rw [Category.assoc]
    _ = (m ≫ j') ≫ (z ≫ c) := congrArg (fun g ↦ g ≫ (z ≫ c)) hmap
    _ = m ≫ ((j' ≫ z) ≫ c) := by simp only [Category.assoc]
    _ = m ≫ (l ≫ c) := congrArg (fun g ↦ m ≫ (g ≫ c)) hj'
    _ = r ≫ (c ≫ b) := by
      dsimp only [m, l, r, c, b]
      simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) (chart_constants σ n q)
    _ = (j ≫ z) ≫ (c ≫ b) := congrArg (fun g ↦ g ≫ (c ≫ b)) hj.symm
    _ = _ := by simp only [Category.assoc]

/-- Changing the base by a field automorphism preserves every standard projective space. -/
def projective_fixed (σ : k ≃+* k) (n : ℕ) :
    ((Over.mapIso (baseIso σ)).functor.obj (projectiveObject k n)) ≅
      projectiveObject k n :=
  Over.isoMk (projIso σ n) (projective_structure σ n)

end

end ProjectiveInvariant

open AlgebraicGeometry CategoryTheory Polynomial MO297531
open scoped TensorProduct

namespace ProjectiveInvariant

theorem affineOpen_isOpenImmersion (f : Polynomial Quad) : IsOpenImmersion (affineOpen f) :=
  IsOpenImmersion.of_isLocalization f

theorem affineOpen_over (f : Polynomial Quad) :
    affineOpen f ≫ Spec.map (CommRingCat.ofHom (algebraMap Quad (Polynomial Quad))) =
      (affineOver f).hom := by
  change Spec.map (CommRingCat.ofHom (algebraMap (Polynomial Quad) (affineRing f))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Quad (Polynomial Quad))) =
    Spec.map (CommRingCat.ofHom (algebraMap Quad (affineRing f)))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

theorem affineOver_locallyOfFiniteType (f : Polynomial Quad) :
    LocallyOfFiniteType (affineOver f).hom := by
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap Quad (affineRing f))))
  apply HasRingHomProperty.Spec_iff.mpr
  change (algebraMap Quad (affineRing f)).FiniteType
  rw [RingHom.finiteType_algebraMap]
  exact Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType Quad (Polynomial Quad))
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers f) (affineRing f))

noncomputable def twistedPlus : Over (Spec (.of Quad)) :=
  Over.mk (affinePlus.hom ≫ Spec.map (CommRingCat.ofHom sigma.toRingHom))

noncomputable def polynomialSigma : Polynomial Quad ≃+* Polynomial Quad where
  __ := Polynomial.mapRingHom sigma.toRingHom
  invFun := Polynomial.map sigma.toRingHom
  left_inv p := by
    change (p.map sigma.toRingHom).map sigma.toRingHom = p
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    exact sigma_sigma _
  right_inv p := by
    change (p.map sigma.toRingHom).map sigma.toRingHom = p
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    exact sigma_sigma _

@[simp] theorem polynomialSigma_C (r : Quad) : polynomialSigma (C r) = C (sigma r) :=
  Polynomial.map_C _

@[simp] theorem polynomialSigma_X : polynomialSigma X = X :=
  Polynomial.map_X _

theorem polynomialSigma_minus : polynomialSigma removalMinus = removalPlus := by
  simp [removalMinus, removalPlus, sub_eq_add_neg]

private theorem polynomialSigma_powers :
    (Submonoid.powers removalMinus).map polynomialSigma.toMonoidHom =
      Submonoid.powers removalPlus := by
  rw [Submonoid.map_powers]
  change Submonoid.powers (polynomialSigma removalMinus) = Submonoid.powers removalPlus
  rw [polynomialSigma_minus]

noncomputable def localizationSigma : affineRing removalMinus ≃+* affineRing removalPlus :=
  IsLocalization.ringEquivOfRingEquiv _ _ polynomialSigma polynomialSigma_powers

theorem localizationSigma_algebraMap (r : Quad) :
    localizationSigma (algebraMap Quad (affineRing removalMinus) r) =
      algebraMap Quad (affineRing removalPlus) (sigma r) := by
  rw [IsScalarTower.algebraMap_apply Quad (Polynomial Quad) (affineRing removalMinus),
    IsScalarTower.algebraMap_apply Quad (Polynomial Quad) (affineRing removalPlus),
    Polynomial.algebraMap_eq, localizationSigma, IsLocalization.ringEquivOfRingEquiv_eq]
  simp

/-- The coefficient automorphism identifies the two affine schemes over the base twist. -/
noncomputable def affineTwistIso : twistedPlus ≅ affineMinus := by
  let e := Scheme.Spec.mapIso localizationSigma.toCommRingCatIso.op
  refine Over.isoMk e ?_
  change Spec.map (CommRingCat.ofHom localizationSigma.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Quad (affineRing removalMinus))) =
    Spec.map (CommRingCat.ofHom (algebraMap Quad (affineRing removalPlus))) ≫
      Spec.map (CommRingCat.ofHom sigma.toRingHom)
  simp only [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact localizationSigma_algebraMap r

/-- A base-preserving scheme isomorphism would induce the prohibited algebra isomorphism. -/
theorem affineNotIso : IsEmpty (affinePlus ≅ affineMinus) := by
  letI : Algebra Quad ℝ := realEmbedding.toRingHom.toAlgebra
  have hd : 0 < algebraMap Quad ℝ d := realEmbedding_d_pos
  constructor
  intro e
  let es : affinePlus.left ≅ affineMinus.left := (Over.forget _).mapIso e
  let er : CommRingCat.of (affineRing removalMinus) ≅ CommRingCat.of (affineRing removalPlus) :=
    (Scheme.Spec.preimageIso es).unop
  have hmap : Spec.map er.hom = e.hom.left := by
    exact Spec.map_preimage es.hom
  have heq :
      CommRingCat.ofHom (algebraMap Quad (affineRing removalMinus)) ≫ er.hom =
        CommRingCat.ofHom (algebraMap Quad (affineRing removalPlus)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hmap]
    exact Over.w e.hom
  let ea : affineRing removalMinus ≃ₐ[Quad] affineRing removalPlus :=
    { er.commRingCatIsoToRingEquiv with
      commutes' := fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom heq) r }
  exact (localization_not_algEquiv d hd).false ea

private theorem affineOver_geometricallyIntegral (f : Polynomial Quad)
    (hf : ∀ (K : Type) [Field K] [Algebra Quad K], aeval (0 : K) f ≠ 0) :
    GeometricallyIntegral (affineOver f).hom := by
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing]
  intro K _ _ Z fst snd hPullback
  let B := K ⊗[Quad] Polynomial Quad
  let t : B := (1 : K) ⊗ₜ[Quad] f
  let eBase : Polynomial K ≃+* B := (polyEquivTensor Quad K).toRingEquiv
  letI : IsDomain B := eBase.symm.toMulEquiv.isDomain _
  have ht : t ≠ 0 := by
    let ev : B →ₐ[Quad] K :=
      Algebra.TensorProduct.productMap (AlgHom.id Quad K) (aeval (0 : K))
    intro h
    have hEval : ev ((1 : K) ⊗ₜ[Quad] f) = ev 0 := congrArg ev h
    change Algebra.TensorProduct.productMap (AlgHom.id Quad K) (aeval (0 : K))
      ((1 : K) ⊗ₜ[Quad] f) = ev 0 at hEval
    rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, one_mul, map_zero] at hEval
    exact hf K hEval
  letI : IsDomain (Localization.Away t) := Localization.Away.isDomain ht
  let eLoc : K ⊗[Quad] affineRing f ≃ₐ[K] Localization.Away t :=
    IsLocalization.Away.tensorProductEquivTMulRight Quad K f (affineRing f)
  let eTensor : affineRing f ⊗[Quad] K ≃+* Localization.Away t :=
    (Algebra.TensorProduct.comm Quad (affineRing f) K).toRingEquiv.trans eLoc.toRingEquiv
  letI : IsDomain (affineRing f ⊗[Quad] K) := eTensor.toMulEquiv.isDomain _
  letI : IsIntegral (Spec (.of (affineRing f ⊗[Quad] K))) := inferInstance
  exact IsIntegral.of_isIso
    (((pullbackSpecIso Quad (affineRing f) K).symm ≪≫ hPullback.isoPullback.symm).hom)

theorem affineMinus_geometricallyIntegral : GeometricallyIntegral affineMinus.hom := by
  apply affineOver_geometricallyIntegral
  intro K _ _
  simpa [removalMinus] using (algebraMap Quad K).injective.ne d_ne_zero

theorem affinePlus_geometricallyIntegral : GeometricallyIntegral affinePlus.hom := by
  apply affineOver_geometricallyIntegral
  intro K _ _
  simpa [removalPlus] using (algebraMap Quad K).injective.ne d_ne_zero

end ProjectiveInvariant

open AlgebraicGeometry CategoryTheory MO297531

namespace ProjectiveInvariant

theorem regularOrbitCounterexample :
    GeometricallyIntegral affinePlus.hom ∧ GeometricallyIntegral affineMinus.hom ∧
      LocallyOfFiniteType affinePlus.hom ∧ LocallyOfFiniteType affineMinus.hom ∧
      IsEmpty (affinePlus ≅ affineMinus) ∧
      ∀ n : ℕ,
        Nonempty (mapsFrom (projectiveObject Quad n) affinePlus ≃
          mapsFrom (projectiveObject Quad n) affineMinus) ∧
        Nonempty (mapsTo affinePlus (projectiveObject Quad n) ≃
          mapsTo affineMinus (projectiveObject Quad n)) := by
  refine ⟨affinePlus_geometricallyIntegral, affineMinus_geometricallyIntegral,
    affineOver_locallyOfFiniteType removalPlus, affineOver_locallyOfFiniteType removalMinus,
    affineNotIso, fun n => ?_⟩
  let E := Over.mapIso (baseIso sigma)
  let i : projectiveObject Quad n ≅ E.functor.obj (projectiveObject Quad n) :=
    (projective_fixed sigma n).symm
  let j : E.functor.obj affinePlus ≅ affineMinus := affineTwistIso
  exact ⟨⟨(mapsFromEquiv E i).trans (mapsFromTargetIso j)⟩,
    ⟨(mapsToEquiv E i).trans (mapsToSourceIso j.symm)⟩⟩

end ProjectiveInvariant

theorem OMA.solution : type_of% @OMA.S_mo_297531.main :=
  ProjectiveInvariant.regularOrbitCounterexample
