import OMAStatements.S_mo_426588


open Polynomial TrivSqZeroExt
open scoped DualNumber

namespace MO426588

variable (A : Type*) [CommRing A]

/-- The dual-number base change of the automorphism sending ε to −ε. -/
def changeSign : A[ε] →ₐ[A] A[ε] :=
  TrivSqZeroExt.map (-(LinearMap.id : A →ₗ[A] A))

@[simp] theorem changeSign_fst (x : A[ε]) : (changeSign A x).fst = x.fst := by
  simp [changeSign]

@[simp] theorem changeSign_snd (x : A[ε]) : (changeSign A x).snd = -x.snd := by
  simp [changeSign]

theorem changeSign_involutive : Function.Involutive (changeSign A) := by
  intro x
  ext <;> simp

variable {A}

theorem changeSign_natural {B : Type*} [CommRing B] (f : A →+* B) (x : A[ε]) :
    let y : B[ε] := inl (f x.fst) + inr (f x.snd)
    f (changeSign A x).fst = (changeSign B y).fst ∧
    f (changeSign A x).snd = (changeSign B y).snd := by
  simp

variable (k : Type*) [Field k]

def reduction : k[ε] →+* k := (TrivSqZeroExt.fstHom k k k).toRingHom

@[simp] theorem reduction_apply (x : k[ε]) : reduction k x = x.fst := rfl

theorem reduction_surjective : Function.Surjective (reduction k) := by
  intro a
  exact ⟨inl a, rfl⟩

theorem reduction_ker : RingHom.ker (reduction k) = IsLocalRing.maximalIdeal k[ε] := by
  rw [DualNumber.maximalIdeal_eq_span_singleton_eps]
  ext x
  rw [RingHom.mem_ker, reduction_apply, Ideal.mem_span_singleton]
  exact DualNumber.fst_eq_zero_iff_eps_dvd

noncomputable def residueEquiv : IsLocalRing.ResidueField k[ε] ≃+* k :=
  (Ideal.quotEquivOfEq (reduction_ker k).symm).trans
    ((reduction k).quotientKerEquivOfSurjective (reduction_surjective k))

theorem isArtinian_dual : IsArtinianRing k[ε] := by
  let coords : k[ε] →ₗ[k] k × k :=
    (TrivSqZeroExt.fstHom k k k).toLinearMap.prod (TrivSqZeroExt.sndHom k k)
  have hcoords : Function.Injective coords := by
    intro x y h
    exact TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  let : Module.Finite k k[ε] := Module.Finite.of_injective coords hcoords
  exact IsArtinianRing.of_finite k k[ε]

theorem changeSign_nontrivial (hchar : (-1 : k) ≠ 1) :
    (changeSign k : k[ε] → k[ε]) ≠ id := by
  intro h
  have he := congrFun h (ε : k[ε])
  exact hchar (by simpa using congrArg (fun x : k[ε] => x.snd) he)

/-- No polynomial over the dual numbers evaluates as the connecting map on points. -/
theorem not_polynomial [Infinite k] (hchar : (-1 : k) ≠ 1) :
    ¬ ∃ f : (k[ε])[X], ∀ x : k[ε], f.eval x = changeSign k x := by
  rintro ⟨f, hf⟩
  have hr : f.map (reduction k) = X := by
    apply Polynomial.funext
    intro a
    have he := hf (TrivSqZeroExt.inl a)
    have hmap := Polynomial.eval_map_apply (p := f) (f := reduction k) (inl a)
    rw [show reduction k (inl a) = a from rfl] at hmap
    rw [hmap, eval_X]
    simpa using congrArg (fun x : k[ε] => x.fst) he
  have hcoeff : (f.coeff 1).fst = 1 := by
    have hc := congrArg (fun p : k[X] => p.coeff 1) hr
    simpa using hc
  have hz : f.eval 0 = 0 := by simpa using hf 0
  have he := f.eval_add_of_sq_eq_zero 0 (ε : k[ε]) (by simp [pow_two])
  rw [zero_add, hz, zero_add, hf] at he
  have hs := congrArg (fun x : k[ε] => x.snd) he
  have hone : (-1 : k) = 1 := by
    simpa [← Polynomial.coeff_zero_eq_eval_zero (derivative f),
      Polynomial.coeff_derivative, hcoeff] using hs
  exact hchar hone

end MO426588


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MO426588

universe u

abbrev LineIndex : Type u := PUnit

noncomputable abbrev Line (R : Type u) [CommRing R] : Scheme.{u} :=
  AffineSpace LineIndex.{u} (Spec (CommRingCat.of R))

noncomputable abbrev lineIso (R : Type u) [CommRing R] :=
  AffineSpace.SpecIso LineIndex.{u} (CommRingCat.of R)

/-- The canonical point with coordinate `x` on the affine line over `R`. -/
noncomputable def linePoint {R : Type u} [CommRing R] (x : R) :
    Spec (CommRingCat.of R) ⟶ Line R :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : LineIndex.{u} => x))) ≫ (lineIso R).inv

@[simp]
theorem linePoint_over {R : Type u} [CommRing R] (x : R) :
    linePoint x ≫ (Line R ↘ Spec (CommRingCat.of R)) = 𝟙 _ := by
  rw [linePoint, Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp,
    Spec.map_eq_id]
  apply CommRingCat.hom_ext
  ext r
  exact MvPolynomial.eval_C r

@[simp]
theorem linePoint_coordinate {R : Type u} [CommRing R] (x : R) (i : LineIndex.{u}) :
    (linePoint x).appTop (AffineSpace.coord (Spec (CommRingCat.of R)) i) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv x := by
  rw [linePoint, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  simp

theorem exists_linePoint_of_section {R : Type u} [CommRing R]
    (f : Spec (CommRingCat.of R) ⟶ Line R)
    (hf : f ≫ (Line R ↘ Spec (CommRingCat.of R)) = 𝟙 _) : ∃ x, linePoint x = f := by
  let c := AffineSpace.coord (Spec (CommRingCat.of R)) (PUnit.unit : LineIndex.{u})
  let x := (Scheme.ΓSpecIso (CommRingCat.of R)).hom (f.appTop c)
  refine ⟨x, AffineSpace.hom_ext ?_ ?_⟩
  · rw [linePoint_over, hf]
  · intro i
    have hi : i = (PUnit.unit : LineIndex.{u}) := Subsingleton.elim _ _
    subst i
    rw [linePoint_coordinate]
    simp [x, c]

/-- A morphism of affine lines acting on canonical points acts by a polynomial. -/
theorem exists_polynomial_of_line_action {R : Type u} [CommRing R] (g : R → R)
    (f : Line R ⟶ Line R) (h : ∀ x, linePoint x ≫ f = linePoint (g x)) :
    ∃ p : Polynomial R, ∀ x, p.eval x = g x := by
  let e := lineIso R
  let q := Spec.preimage (e.inv ≫ f ≫ e.hom)
  let variablePoly : MvPolynomial LineIndex.{u} R := MvPolynomial.X PUnit.unit
  let fPoly := q.hom variablePoly
  refine ⟨MvPolynomial.uniqueAlgEquiv R LineIndex.{u} fPoly, fun x => ?_⟩
  have heval (z : R) : linePoint z ≫ e.hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : LineIndex.{u} => z))) := by
    simp [linePoint, e]
  have hcoord :
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : LineIndex.{u} => x))) ≫
          (e.inv ≫ f ≫ e.hom) =
        Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : LineIndex.{u} => g x))) := by
    rw [← heval (g x), ← h x]
    simp [linePoint, e]
  rw [← Spec.map_preimage (e.inv ≫ f ≫ e.hom), ← Spec.map_comp] at hcoord
  have h' := congrArg (fun m => (Spec.preimage m).hom variablePoly) hcoord
  simp only [Spec.preimage_map] at h'
  rw [Polynomial.eval, MvPolynomial.eval₂_const_uniqueAlgEquiv]
  change (MvPolynomial.eval (fun _ : LineIndex.{u} => x)) fPoly = g x
  change (MvPolynomial.eval (fun _ : LineIndex.{u} => x)) fPoly =
    (MvPolynomial.eval (fun _ : LineIndex.{u} => g x)) variablePoly at h'
  simpa only [variablePoly, MvPolynomial.eval_X] using h'

/-- The coordinate-preserving identification of the actual pullback along `φ`
    with the affine line over its new base. -/
noncomputable def lineBaseChange {R : Type u} {S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) : Line S ≅
      pullback (Line R ↘ Spec (CommRingCat.of R))
        (Spec.map (CommRingCat.ofHom φ)) :=
  (AffineSpace.isPullback_map (n := LineIndex.{u}) (Spec.map (CommRingCat.ofHom φ))).isoPullback

theorem lineBaseChange_fst {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    (lineBaseChange φ).hom ≫ pullback.fst _ _ =
      AffineSpace.map LineIndex.{u} (Spec.map (CommRingCat.ofHom φ)) :=
  (AffineSpace.isPullback_map (n := LineIndex.{u}) (Spec.map (CommRingCat.ofHom φ))).isoPullback_hom_fst

theorem lineBaseChange_snd {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    (lineBaseChange φ).hom ≫ pullback.snd _ _ = (Line S ↘ Spec (CommRingCat.of S)) :=
  (AffineSpace.isPullback_map (n := LineIndex.{u}) (Spec.map (CommRingCat.ofHom φ))).isoPullback_hom_snd

theorem lineBaseChange_coordinate {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    ((lineBaseChange φ).hom ≫ pullback.fst _ _).appTop
        (AffineSpace.coord (Spec (CommRingCat.of R)) (PUnit.unit : LineIndex.{u})) =
      AffineSpace.coord (Spec (CommRingCat.of S)) (PUnit.unit : LineIndex.{u}) := by
  rw [lineBaseChange_fst, AffineSpace.map_appTop_coord]

/-- The point obtained by pulling `x` back along `φ`, expressed in the
    coordinate of the new affine line. -/
theorem lineBaseChange_point {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : R) :
    pullback.lift (Spec.map (CommRingCat.ofHom φ) ≫ linePoint x) (𝟙 _)
      (show (Spec.map (CommRingCat.ofHom φ) ≫ linePoint x) ≫
          (Line R ↘ Spec (CommRingCat.of R)) = 𝟙 _ ≫ Spec.map (CommRingCat.ofHom φ) by
        simp [Category.assoc]) = linePoint (φ x) ≫ (lineBaseChange φ).hom := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, lineBaseChange_fst]
    apply AffineSpace.hom_ext
    · simp only [Category.assoc, linePoint_over, Category.comp_id, AffineSpace.map_over]
      rw [← Category.assoc, linePoint_over, Category.id_comp]
    · intro i
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, linePoint_coordinate,
        AffineSpace.map_appTop_coord]
      rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
        CommRingCat.comp_apply] <;> rfl
  · rw [pullback.lift_snd, Category.assoc, lineBaseChange_snd, linePoint_over]

end MO426588


open scoped TensorProduct DualNumber

namespace MO426588.DualBaseChange

open TrivSqZeroExt

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- The scalar extension of a dual number along the given algebra map. -/
def scalarDual : k[ε] →ₐ[k] A[ε] :=
  DualNumber.lift ⟨(Algebra.ofId k A[ε], ε), DualNumber.eps_mul_eps,
    fun a => Commute.all (ε : A[ε]) (Algebra.ofId k A[ε] a)⟩

def forward : A ⊗[k] k[ε] →ₐ[k] A[ε] :=
  Algebra.TensorProduct.lift (inlAlgHom k A A) (scalarDual k A)
    (fun a b => Commute.all (inlAlgHom k A A a) (scalarDual k A b))

def inverse : A[ε] →ₐ[k] A ⊗[k] k[ε] :=
  let right : k[ε] →ₐ[k] A ⊗[k] k[ε] := Algebra.TensorProduct.includeRight
  let left : A →ₐ[k] A ⊗[k] k[ε] := Algebra.TensorProduct.includeLeft
  DualNumber.lift ⟨(left, right ε),
    by rw [← map_mul, DualNumber.eps_mul_eps, map_zero], fun a => Commute.all (right ε) (left a)⟩

theorem forward_left (a : A) :
    forward k A (a ⊗ₜ[k] (1 : k[ε])) = inl a := by
  rw [forward, Algebra.TensorProduct.lift_tmul, map_one, mul_one] <;> rfl

theorem forward_right (b : k[ε]) :
    forward k A ((1 : A) ⊗ₜ[k] b) = scalarDual k A b := by
  rw [forward, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

theorem forward_eps : forward k A ((1 : A) ⊗ₜ[k] (ε : k[ε])) = (ε : A[ε]) := by
  simp [forward_right, scalarDual]

theorem inverse_inl (a : A) :
    inverse k A (inl a) = a ⊗ₜ[k] (1 : k[ε]) := by
  simp [inverse]

theorem inverse_eps : inverse k A (ε : A[ε]) = (1 : A) ⊗ₜ[k] (ε : k[ε]) := by
  simp [inverse]

/-- The equal-characteristic Greenberg coefficient algebra for the dual numbers. -/
def dualBaseChange : (A ⊗[k] k[ε]) ≃ₐ[k] A[ε] := by
  refine AlgEquiv.ofAlgHom (forward k A) (inverse k A) ?_ ?_
  · have h : ((forward k A).comp (inverse k A)).toRingHom = (AlgHom.id k A[ε]).toRingHom := by
      apply DualNumber.ringHom_ext
      · apply RingHom.ext
        intro a
        change forward k A (inverse k A (inl a)) = inl a
        rw [inverse_inl, forward_left]
      · change forward k A (inverse k A (ε : A[ε])) = (ε : A[ε])
        rw [inverse_eps, forward_eps]
    apply AlgHom.ext
    intro a
    change (((forward k A).comp (inverse k A)).toRingHom : A[ε] →+* A[ε]) a =
      (AlgHom.id k A[ε]).toRingHom a
    rw [h]
  · apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro a
      change inverse k A (forward k A (a ⊗ₜ[k] (1 : k[ε]))) = a ⊗ₜ[k] (1 : k[ε])
      rw [forward_left, inverse_inl]
    · apply DualNumber.algHom_ext
      change inverse k A (forward k A ((1 : A) ⊗ₜ[k] (ε : k[ε]))) = (1 : A) ⊗ₜ[k] (ε : k[ε])
      rw [forward_eps, inverse_eps]

theorem dualBaseChange_left (a : A) :
    dualBaseChange k A (a ⊗ₜ[k] (1 : k[ε])) = inl a := forward_left k A a

theorem dualBaseChange_right (b : k[ε]) :
    dualBaseChange k A ((1 : A) ⊗ₜ[k] b) = scalarDual k A b := forward_right k A b

theorem dualBaseChange_eps :
    dualBaseChange k A ((1 : A) ⊗ₜ[k] (ε : k[ε])) = (ε : A[ε]) := forward_eps k A

@[simp] theorem scalarDual_fst (b : k[ε]) :
    (scalarDual k A b).fst = algebraMap k A b.fst := by
  rw [scalarDual, DualNumber.lift_apply_apply]
  simp [Algebra.ofId_apply, algebraMap_eq_inl']

@[simp] theorem scalarDual_snd (b : k[ε]) :
    (scalarDual k A b).snd = algebraMap k A b.snd := by
  rw [scalarDual, DualNumber.lift_apply_apply]
  simp [Algebra.ofId_apply, algebraMap_eq_inl']

/-- Under the base change equivalence, tensoring the sign automorphism on
`k[ε]` gives the sign automorphism on `A[ε]`. -/
theorem dualBaseChange_sign :
    (forward k A).comp (Algebra.TensorProduct.map (AlgHom.id k A)
      (TrivSqZeroExt.map (-(LinearMap.id : k →ₗ[k] k)))) =
    ((TrivSqZeroExt.map (-(LinearMap.id : A →ₗ[A] A))).restrictScalars k).comp
      (forward k A) := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro a
    change forward k A (Algebra.TensorProduct.map (AlgHom.id k A)
      (TrivSqZeroExt.map (-(LinearMap.id : k →ₗ[k] k))) (a ⊗ₜ[k] (1 : k[ε]))) =
      TrivSqZeroExt.map (-(LinearMap.id : A →ₗ[A] A))
        (forward k A (a ⊗ₜ[k] (1 : k[ε])))
    simp [forward_left]
  · apply AlgHom.ext
    intro b
    change forward k A (Algebra.TensorProduct.map (AlgHom.id k A)
      (TrivSqZeroExt.map (-(LinearMap.id : k →ₗ[k] k))) ((1 : A) ⊗ₜ[k] b)) =
      TrivSqZeroExt.map (-(LinearMap.id : A →ₗ[A] A))
        (forward k A ((1 : A) ⊗ₜ[k] b))
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, forward_right]
    apply TrivSqZeroExt.ext <;> simp

end MO426588.DualBaseChange

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped DualNumber

open OMA.S_mo_426588 in
theorem OMA.solution : type_of% @OMA.S_mo_426588.main := by
  have : Fact (2 < 3) := ⟨by decide⟩
  have hchar : (-1 : K) ≠ 1 := CharP.neg_one_ne_one (R := K) 3
  refine ⟨MO426588.isArtinian_dual K, inferInstanceAs (LocallyOfFiniteType projection),
    ⟨MO426588.residueEquiv K⟩, MO426588.changeSign_fst K,
    MO426588.changeSign_involutive K, MO426588.changeSign_nontrivial K hchar, ?_⟩
  rintro ⟨f, _, hpoints⟩
  let e := MO426588.lineBaseChange signChange
  let g := f ≫ e.inv
  have hg (x : R) : MO426588.linePoint x ≫ g = MO426588.linePoint (signChange x) := by
    change linePoint x ≫ f ≫ e.inv = linePoint (signChange x)
    rw [← Category.assoc, hpoints]
    have hc : connectingPoint x = linePoint (signChange x) ≫ e.hom :=
      MO426588.lineBaseChange_point signChange x
    rw [hc, Category.assoc, e.hom_inv_id, Category.comp_id]
  exact MO426588.not_polynomial K hchar
    (MO426588.exists_polynomial_of_line_action signChange g hg)
