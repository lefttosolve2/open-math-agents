import OMAStatements.S_mo_452255

namespace OMA.S_mo_452255

open CategoryTheory
open scoped MonoidalCategory

namespace Crossed

theorem hom_ext {X Y : Crossed} {f g : Hom X Y} (h : ∀ x, f x = g x) : f = g := by
  cases f with
  | mk f hf hfg =>
    cases g with
    | mk g hg hgg =>
      have he : f = g := funext h
      subst g
      rfl



/-- The action of the group element encoded by `b`. -/
def act (X : Crossed) (b : Bool) (x : X) : X :=
  if b then X.flip x else x

theorem flip_act (X : Crossed) (b : Bool) (x : X) :
    X.flip (X.act b x) = X.act b (X.flip x) := by
  cases b <;> rfl

theorem grade_act (X : Crossed) (b : Bool) (x : X) :
    X.grade (X.act b x) = X.grade x := by
  cases b
  · rfl
  · exact X.grade_flip x

theorem act_xor (X : Crossed) (b c : Bool) (x : X) :
    X.act (b.xor c) x = X.act b (X.act c x) := by
  cases b <;> cases c <;> first | rfl | exact (X.flip_flip x).symm

theorem Hom.map_act {X Y : Crossed} (f : Hom X Y) (b : Bool) (x : X) :
    f (X.act b x) = Y.act b (f x) := by
  cases b
  · rfl
  · exact f.map_flip x

/-- An equivariant, weight-preserving equivalence of carriers supplies a categorical isomorphism. -/
def isoOfEquiv {X Y : Crossed} (e : X ≃ Y)
    (hflip : ∀ x, e (X.flip x) = Y.flip (e x))
    (hgrade : ∀ x, Y.grade (e x) = X.grade x) : X ≅ Y where
  hom := ⟨e, hflip, hgrade⟩
  inv := ⟨e.symm, fun y => e.injective (by
    rw [e.apply_symm_apply, hflip, e.apply_symm_apply]),
    fun y => (hgrade (e.symm y)).symm.trans (congrArg Y.grade (e.apply_symm_apply y))⟩
  hom_inv_id := hom_ext (fun x => e.symm_apply_apply x)
  inv_hom_id := hom_ext (fun y => e.apply_symm_apply y)



def tensorHom {X Y U V : Crossed} (f : X ⟶ U) (g : Y ⟶ V) :
    tensorObj X Y ⟶ tensorObj U V :=
  ⟨fun p => (f.toFun p.1, g.toFun p.2),
    fun p => Prod.ext (f.map_flip p.1) (g.map_flip p.2),
    fun p => congrArg₂ Bool.xor (f.map_grade p.1) (g.map_grade p.2)⟩

def tensorUnit : Crossed where
  carrier := Unit
  finite := inferInstance
  flip := Equiv.refl Unit
  flip_flip _ := rfl
  grade _ := false
  grade_flip _ := rfl

def associator (X Y Z : Crossed) : tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  isoOfEquiv (Equiv.prodAssoc X Y Z) (fun _ => rfl) (fun p =>
    (Bool.xor_assoc (X.grade p.1.1) (Y.grade p.1.2) (Z.grade p.2)).symm)

def leftUnitor (X : Crossed) : tensorObj tensorUnit X ≅ X :=
  isoOfEquiv
    { toFun := Prod.snd
      invFun := fun x => ((), x)
      left_inv := fun p => Prod.ext (@Subsingleton.elim Unit _ _ _) rfl
      right_inv := fun _ => rfl }
    (fun _ => rfl) (fun p => by change X.grade p.2 = false.xor (X.grade p.2); simp)

def rightUnitor (X : Crossed) : tensorObj X tensorUnit ≅ X :=
  isoOfEquiv
    { toFun := Prod.fst
      invFun := fun x => (x, ())
      left_inv := fun p => Prod.ext rfl (@Subsingleton.elim Unit _ _ _)
      right_inv := fun _ => rfl }
    (fun _ => rfl) (fun p => by change X.grade p.1 = (X.grade p.1).xor false; simp)

instance : MonoidalCategory Crossed where
  tensorObj := tensorObj
  whiskerLeft X {_ _} f := tensorHom (𝟙 X) f
  whiskerRight {_ _} f Y := tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := tensorUnit
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor
  tensorHom_def _ _ := hom_ext (fun _ => rfl)
  id_tensorHom_id _ _ := hom_ext (fun _ => rfl)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (fun _ => rfl)
  whiskerLeft_id _ _ := hom_ext (fun _ => rfl)
  id_whiskerRight _ _ := hom_ext (fun _ => rfl)
  associator_naturality _ _ _ := hom_ext (fun _ => rfl)
  leftUnitor_naturality _ := hom_ext (fun _ => rfl)
  rightUnitor_naturality _ := hom_ext (fun _ => rfl)
  pentagon _ _ _ _ := hom_ext (fun _ => rfl)
  triangle _ _ := hom_ext (fun _ => rfl)

theorem act_tensor (X Y : Crossed) (b : Bool) (p : X × Y) :
    (tensorObj X Y).act b p = (X.act b p.1, Y.act b p.2) := by
  cases b <;> rfl

def braidEquiv (X Y : Crossed) : (X × Y) ≃ (Y × X) where
  toFun p := (Y.act (X.grade p.1) p.2, p.1)
  invFun p := (p.2, Y.act (X.grade p.2) p.1)
  left_inv p := Prod.ext rfl (by
    change Y.act (X.grade p.1) (Y.act (X.grade p.1) p.2) = p.2
    rw [← Y.act_xor]
    cases X.grade p.1 <;> rfl)
  right_inv p := Prod.ext (by
    change Y.act (X.grade p.2) (Y.act (X.grade p.2) p.1) = p.1
    rw [← Y.act_xor]
    cases X.grade p.2 <;> rfl) rfl

def braidIso (X Y : Crossed) : tensorObj X Y ≅ tensorObj Y X :=
  isoOfEquiv (braidEquiv X Y)
    (fun p => Prod.ext (by
      change Y.act (X.grade (X.flip p.1)) (Y.flip p.2) =
        Y.flip (Y.act (X.grade p.1) p.2)
      rw [X.grade_flip, Y.flip_act]) rfl)
    (fun p => by
      change (Y.grade (Y.act (X.grade p.1) p.2)).xor (X.grade p.1) =
        (X.grade p.1).xor (Y.grade p.2)
      rw [Y.grade_act, Bool.xor_comm])

instance : BraidedCategory Crossed where
  braiding := braidIso
  braiding_naturality_right X {_ _} f := hom_ext (fun p => Prod.ext
    (Hom.map_act f (X.grade p.1) p.2).symm rfl)
  braiding_naturality_left {X Y} f Z := hom_ext (fun p => Prod.ext (by
    change Z.act (Y.grade (f.toFun p.1)) p.2 = Z.act (X.grade p.1) p.2
    exact congrArg (fun b => Z.act b p.2) (f.map_grade p.1)) rfl)
  hexagon_forward X Y Z := hom_ext (fun p => by
    apply Prod.ext
    · change ((tensorObj Y Z).act (X.grade p.1.1) (p.1.2, p.2)).1 =
        Y.act (X.grade p.1.1) p.1.2
      rw [act_tensor]
    · apply Prod.ext
      · change ((tensorObj Y Z).act (X.grade p.1.1) (p.1.2, p.2)).2 =
          Z.act (X.grade p.1.1) p.2
        rw [act_tensor]
      · rfl)
  hexagon_reverse X Y Z := hom_ext (fun p => by
    apply Prod.ext
    · apply Prod.ext
      · change Z.act ((X.grade p.1).xor (Y.grade p.2.1)) p.2.2 =
          Z.act (X.grade p.1) (Z.act (Y.grade p.2.1) p.2.2)
        exact Z.act_xor _ _ _
      · rfl
    · rfl)

def charged : Crossed where
  carrier := Bool
  finite := inferInstance
  flip := Equiv.refl Bool
  flip_flip _ := rfl
  grade _ := true
  grade_flip _ := rfl

def moving : Crossed where
  carrier := Bool
  finite := inferInstance
  flip :=
    { toFun := Bool.not
      invFun := Bool.not
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun b => by cases b <;> rfl }
  flip_flip := fun b => by cases b <;> rfl
  grade _ := false
  grade_flip _ := rfl

theorem braiding_ne : (β_ charged moving).hom ≫ (β_ moving charged).hom ≠ 𝟙 (charged ⊗ moving) := by
  intro h
  have h' := congrArg (fun f : Hom (tensorObj charged moving) (tensorObj charged moving) =>
    (f (false, false)).2) h
  change true = false at h'
  cases h'

theorem exists_nontrivial_braiding_ne :
    ∃ X Y : Crossed, Nontrivial X ∧ Nontrivial Y ∧
      (β_ X Y).hom ≫ (β_ Y X).hom ≠ 𝟙 (X ⊗ Y) :=
  ⟨charged, moving, (inferInstance : Nontrivial Bool), (inferInstance : Nontrivial Bool),
    braiding_ne⟩

end Crossed
end OMA.S_mo_452255

namespace OMA.S_mo_452255

open scoped BigOperators

universe u v w

/-- Pullback of complex-valued functions along the given map of spaces. -/
def functionPullback {X : Type u} {Y : Type v} (f : X → Y) :
    (Y → ℂ) →⋆ₐ[ℂ] (X → ℂ) where
  toFun a := a ∘ f
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

@[simp]
theorem functionPullback_apply {X : Type u} {Y : Type v}
    (f : X → Y) (a : Y → ℂ) (x : X) : functionPullback f a x = a (f x) := rfl

@[simp]
theorem functionPullback_id (X : Type u) :
    functionPullback (id : X → X) = StarAlgHom.id ℂ (X → ℂ) := rfl

theorem functionPullback_comp {X : Type u} {Y : Type v} {Z : Type w}
    (f : X → Y) (g : Y → Z) :
    functionPullback (g ∘ f) = (functionPullback f).comp (functionPullback g) := rfl

/-- The unital character given by evaluation at a point. -/
def functionEvaluation {X : Type u} (x : X) : (X → ℂ) →⋆ₐ[ℂ] ℂ :=
  Pi.evalStarAlgHom ℂ (fun _ : X => ℂ) x

@[simp]
theorem functionEvaluation_apply {X : Type u} (x : X) (a : X → ℂ) :
    functionEvaluation x a = a x := rfl

theorem functionEvaluation_comp_pullback {X : Type u} {Y : Type v}
    (f : X → Y) (x : X) :
    (functionEvaluation x).comp (functionPullback f) = functionEvaluation (f x) := rfl

private noncomputable def pointIndicator {X : Type u} (x : X) : X → ℂ := by
  classical
  exact fun y => if y = x then 1 else 0

private theorem pointIndicator_mul {X : Type u} (x : X) (a : X → ℂ) :
    pointIndicator x * a = algebraMap ℂ (X → ℂ) (a x) * pointIndicator x := by
  classical
  funext y
  change (if y = x then (1 : ℂ) else 0) * a y =
    a x * (if y = x then (1 : ℂ) else 0)
  by_cases hy : y = x
  · subst y
    simp
  · simp [hy]

private theorem sum_pointIndicator (X : Type u) [Fintype X] :
    (∑ x : X, pointIndicator x) = (1 : X → ℂ) := by
  classical
  funext x
  change (functionEvaluation x) (∑ y : X, pointIndicator y) = 1
  rw [map_sum]
  simp [pointIndicator]

theorem functionEvaluation_injective (X : Type u) :
    Function.Injective (fun x : X => functionEvaluation x) := by
  classical
  intro x y h
  have hxy := DFunLike.congr_fun h (pointIndicator x)
  by_contra hne
  have hzero : (1 : ℂ) = 0 := by
    simpa [pointIndicator, Ne.symm hne] using hxy
  exact one_ne_zero hzero

theorem functionEvaluation_surjective (X : Type u) [Finite X] :
    Function.Surjective (fun x : X => functionEvaluation x) := by
  classical
  letI := Fintype.ofFinite X
  intro χ
  have hsome : ∃ x, χ (pointIndicator x) ≠ 0 := by
    by_contra hnot
    have hzero (x : X) : χ (pointIndicator x) = 0 :=
      not_not.mp (fun h => hnot ⟨x, h⟩)
    have heq := congrArg (fun a : X → ℂ => χ a) (sum_pointIndicator X)
    have h : (0 : ℂ) = 1 := by
      simpa only [map_sum, hzero, Finset.sum_const_zero, map_one] using heq
    exact zero_ne_one h
  obtain ⟨x, hx⟩ := hsome
  have hmulself : pointIndicator x * pointIndicator x = pointIndicator x := by
    funext y
    change (if y = x then (1 : ℂ) else 0) * (if y = x then 1 else 0) =
      (if y = x then 1 else 0)
    by_cases hy : y = x <;> simp [hy]
  have hxOne : χ (pointIndicator x) = 1 := by
    apply mul_right_cancel₀ hx
    rw [one_mul, ← map_mul, hmulself]
  refine ⟨x, StarAlgHom.ext (fun a => ?_)⟩
  have heq := congrArg (fun g : X → ℂ => χ g) (pointIndicator_mul x a)
  rw [map_mul, map_mul, hxOne, one_mul, mul_one] at heq
  have hscalar : χ (algebraMap ℂ (X → ℂ) (a x)) = a x :=
    χ.toAlgHom.commutes (a x)
  exact (heq.trans hscalar).symm

/-- Finite complex function algebras have exactly their point evaluations as characters. -/
noncomputable def functionCharacterEquiv (X : Type u) [Finite X] :
    X ≃ ((X → ℂ) →⋆ₐ[ℂ] ℂ) :=
  Equiv.ofBijective functionEvaluation
    ⟨functionEvaluation_injective X, functionEvaluation_surjective X⟩

@[simp]
theorem functionCharacterEquiv_apply (X : Type u) [Finite X] (x : X) :
    functionCharacterEquiv X x = functionEvaluation x := rfl

theorem functionPullback_injective (X : Type u) (Y : Type v) :
    Function.Injective (fun f : X → Y => functionPullback f) := by
  intro f g h
  funext x
  apply functionEvaluation_injective Y
  exact congrArg (fun ψ : (Y → ℂ) →⋆ₐ[ℂ] (X → ℂ) => (functionEvaluation x).comp ψ) h

theorem functionPullback_surjective (X : Type u) (Y : Type v) [Finite Y] :
    Function.Surjective (fun f : X → Y => functionPullback f) := by
  intro χ
  let f (x : X) := (functionCharacterEquiv Y).symm ((functionEvaluation x).comp χ)
  refine ⟨f, StarAlgHom.ext (fun a => funext (fun x => ?_))⟩
  have h : functionEvaluation (f x) = (functionEvaluation x).comp χ :=
    (functionCharacterEquiv Y).apply_symm_apply _
  exact DFunLike.congr_fun h a

/-- A unital ⋆-homomorphism into a finite function algebra is recovered from its point map.
Only the space of characters of the source needs to be finite. -/
noncomputable def functionPullbackEquiv (X : Type u) (Y : Type v) [Finite Y] :
    (X → Y) ≃ ((Y → ℂ) →⋆ₐ[ℂ] (X → ℂ)) :=
  Equiv.ofBijective functionPullback
    ⟨functionPullback_injective X Y, functionPullback_surjective X Y⟩

@[simp]
theorem functionPullbackEquiv_apply (X : Type u) (Y : Type v) [Finite Y] (f : X → Y) :
    functionPullbackEquiv X Y f = functionPullback f := rfl

@[simp]
theorem functionPullbackEquiv_symm_apply (X : Type u) (Y : Type v) [Finite Y]
    (χ : (Y → ℂ) →⋆ₐ[ℂ] (X → ℂ)) (x : X) :
    functionEvaluation ((functionPullbackEquiv X Y).symm χ x) =
      (functionEvaluation x).comp χ := by
  rw [← functionEvaluation_comp_pullback,
    ← functionPullbackEquiv_apply X Y, Equiv.apply_symm_apply]

end OMA.S_mo_452255

namespace OMA.S_mo_452255

open scoped TensorProduct

/-- A finite space has the ordinary algebra of complex functions with its supremum norm. -/
noncomputable def finiteFunctionCStar (X : Type*) [Fintype X] : CommCStarAlgebra (X → ℂ) :=
  inferInstance

private def uncurryFunctionAlgebra (X Y : Type*) :
    (Y → X → ℂ) ≃ₐ[ℂ] (X × Y → ℂ) where
  toFun f p := f p.2 p.1
  invFun f y x := f (x, y)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The canonical algebraic tensor is already the algebra of functions on the product. -/
noncomputable def finiteFunctionTensor (X Y : Type*) [Finite Y] :
    ((X → ℂ) ⊗[ℂ] (Y → ℂ)) ≃ₐ[ℂ] (X × Y → ℂ) := by
  classical
  letI : Fintype Y := Fintype.ofFinite Y
  exact (Algebra.TensorProduct.piScalarRight ℂ ℂ (X → ℂ) Y).trans (uncurryFunctionAlgebra X Y)

@[simp]
theorem finiteFunctionTensor_tmul {X Y : Type*} [Finite Y]
    (f : X → ℂ) (g : Y → ℂ) (p : X × Y) :
    finiteFunctionTensor X Y (f ⊗ₜ[ℂ] g) p = f p.1 * g p.2 := by
  classical
  letI : Fintype Y := Fintype.ofFinite Y
  change (Algebra.TensorProduct.piScalarRight ℂ ℂ (X → ℂ) Y (f ⊗ₜ[ℂ] g)) p.2 p.1 =
    f p.1 * g p.2
  rw [Algebra.TensorProduct.piScalarRight_tmul_apply]
  change g p.2 * f p.1 = f p.1 * g p.2
  exact mul_comm _ _

theorem finiteFunctionTensor_star {X Y : Type*} [Finite Y]
    (z : (X → ℂ) ⊗[ℂ] (Y → ℂ)) :
    finiteFunctionTensor X Y (star z) = star (finiteFunctionTensor X Y z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    funext p
    simp only [TensorProduct.star_tmul, finiteFunctionTensor_tmul, Pi.star_apply, star_mul']
  | add x y hx hy => simp only [star_add, map_add, hx, hy]

/-- The canonical identification preserves the complex involution. -/
noncomputable def finiteFunctionStarTensor (X Y : Type*) [Finite Y] :
    ((X → ℂ) ⊗[ℂ] (Y → ℂ)) ≃⋆ₐ[ℂ] (X × Y → ℂ) :=
  StarAlgEquiv.ofAlgEquiv (finiteFunctionTensor X Y) finiteFunctionTensor_star

@[simp]
theorem finiteFunctionStarTensor_tmul {X Y : Type*} [Finite Y]
    (f : X → ℂ) (g : Y → ℂ) (p : X × Y) :
    finiteFunctionStarTensor X Y (f ⊗ₜ[ℂ] g) p = f p.1 * g p.2 :=
  finiteFunctionTensor_tmul f g p

/-- A function acts by its diagonal matrix on the Hilbert space with point basis. -/
noncomputable def finiteFunctionOperator (X : Type*) [Fintype X] :
    (X → ℂ) →⋆ₐ[ℂ] (EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X) := by
  classical
  let diagonal : (X → ℂ) →⋆ₐ[ℂ] Matrix X X ℂ :=
    { Matrix.diagonalAlgHom ℂ with
      map_star' := by
        intro f
        change Matrix.diagonal (star f) = star (Matrix.diagonal f)
        rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose] }
  exact Matrix.toEuclideanCLM.toStarAlgHom.comp diagonal

theorem finiteFunctionOperator_apply {X : Type*} [Fintype X]
    (f : X → ℂ) (z : EuclideanSpace ℂ X) (x : X) :
    (finiteFunctionOperator X f z).ofLp x = f x * z.ofLp x := by
  classical
  change (Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ) (Matrix.diagonal f) z).ofLp x = _
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

theorem finiteFunctionOperator_injective (X : Type*) [Fintype X] :
    Function.Injective (finiteFunctionOperator X) := by
  classical
  intro f g h
  change Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ) (Matrix.diagonal f) =
    Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ) (Matrix.diagonal g) at h
  exact Matrix.diagonal_injective ((Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ)).injective h)

theorem finiteFunctionOperator_isometry (X : Type*) [Fintype X] :
    Isometry (finiteFunctionOperator X) :=
  NonUnitalStarAlgHom.isometry (finiteFunctionOperator X).toNonUnitalStarAlgHom
    (finiteFunctionOperator_injective X)

end OMA.S_mo_452255

namespace OMA.S_mo_452255

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory

noncomputable section

namespace Decorated

theorem hom_ext {A B : Decorated} {f g : A ⟶ B} (h : f.alg = g.alg) : f = g := by
  change Hom A B at f g
  cases f
  cases g
  cases h
  rfl

theorem projection_selfAdjoint (A : Decorated) : star A.projection = A.projection := by
  ext x
  change star (if A.spectrum.grade x then (1 : ℂ) else 0) =
    (if A.spectrum.grade x then 1 else 0)
  cases A.spectrum.grade x <;> simp

theorem projection_idempotent (A : Decorated) : A.projection * A.projection = A.projection := by
  ext x
  change (if A.spectrum.grade x then (1 : ℂ) else 0) *
    (if A.spectrum.grade x then 1 else 0) = (if A.spectrum.grade x then 1 else 0)
  cases A.spectrum.grade x <;> simp

theorem projection_invariant (A : Decorated) : A.involution A.projection = A.projection := by
  ext x
  change (if A.spectrum.grade (A.spectrum.flip x) then (1 : ℂ) else 0) =
    (if A.spectrum.grade x then 1 else 0)
  rw [A.spectrum.grade_flip]

/-- The involution is implemented by a star-algebra automorphism. -/
def action (A : Decorated) : A.Algebra ≃⋆ₐ[ℂ] A.Algebra where
  __ := functionPullback A.spectrum.flip
  invFun := A.involution
  left_inv f := funext fun x => congrArg f (A.spectrum.flip_flip x)
  right_inv f := funext fun x => congrArg f (A.spectrum.flip_flip x)
  map_smul' _ _ := rfl

def pull {A B : Decorated} (q : B.spectrum ⟶ A.spectrum) : A ⟶ B :=
  ⟨functionPullback q.toFun, fun k => funext fun x => congrArg k (q.map_flip x).symm,
    funext fun x => by
      change (if A.spectrum.grade (q.toFun x) then (1 : ℂ) else 0) =
        (if B.spectrum.grade x then 1 else 0)
      rw [q.map_grade]⟩

def pointMap {A B : Decorated} (f : A ⟶ B) : B.spectrum → A.spectrum :=
  (functionPullbackEquiv B.spectrum A.spectrum).symm f.alg

theorem pointMap_eq {A B : Decorated} (f : A ⟶ B) :
    functionPullback (pointMap f) = f.alg :=
  (functionPullbackEquiv B.spectrum A.spectrum).apply_symm_apply f.alg

theorem pointMap_apply {A B : Decorated} (f : A ⟶ B) (k : A.Algebra) (x : B.spectrum) :
    f.alg k x = k (pointMap f x) := by
  have h := congrArg (fun ψ : A.Algebra →⋆ₐ[ℂ] B.Algebra => ψ k x) (pointMap_eq f)
  exact h.symm

theorem pointPull {A B : Decorated} (q : B.spectrum ⟶ A.spectrum) :
    pointMap (pull q) = q.toFun :=
  (functionPullbackEquiv B.spectrum A.spectrum).symm_apply_apply q.toFun

def pointHom {A B : Decorated} (f : A ⟶ B) : B.spectrum ⟶ A.spectrum where
  toFun := pointMap f
  map_flip x := by
    apply (functionCharacterEquiv A.spectrum).injective
    ext k
    change k (pointMap f (B.spectrum.flip x)) = k (A.spectrum.flip (pointMap f x))
    have h := congrFun (f.map_involution k) x
    change f.alg (A.involution k) x = f.alg k (B.spectrum.flip x) at h
    simpa only [pointMap_apply, involution] using h.symm
  map_grade x := by
    have h := congrFun f.map_projection x
    rw [pointMap_apply] at h
    change (if A.spectrum.grade (pointMap f x) then (1 : ℂ) else 0) =
      (if B.spectrum.grade x then 1 else 0) at h
    cases ha : A.spectrum.grade (pointMap f x) <;> cases hb : B.spectrum.grade x <;>
      simp_all [ha, hb]

theorem pull_pointHom {A B : Decorated} (f : A ⟶ B) : pull (pointHom f) = f :=
  hom_ext (by
    change functionPullback (pointMap f) = f.alg
    exact pointMap_eq f)

theorem pointHom_pull {A B : Decorated} (q : B.spectrum ⟶ A.spectrum) :
    pointHom (pull q) = q := by
  apply Crossed.hom_ext
  exact fun x => congrFun (pointPull q) x

def pullEquiv (A B : Decorated) : (B.spectrum ⟶ A.spectrum) ≃ (A ⟶ B) where
  toFun := pull
  invFun := pointHom
  left_inv := pointHom_pull
  right_inv := pull_pointHom

def spectralDual : Crossedᵒᵖ ⥤ Decorated where
  obj X := ⟨X.unop⟩
  map {X Y} f := pull (A := ⟨X.unop⟩) (B := ⟨Y.unop⟩) f.unop
  map_id := by
    intro X
    apply hom_ext
    rw [CategoryTheory.unop_id]
    rfl
  map_comp := by
    intro X Y Z f g
    apply hom_ext
    rw [CategoryTheory.unop_comp]
    rfl

def algebraDual : Decorated ⥤ Crossedᵒᵖ where
  obj A := Opposite.op A.spectrum
  map f := (pointHom f).op
  map_id A := by
    apply Quiver.Hom.unop_inj
    apply (pullEquiv A A).injective
    change pull (pointHom (𝟙 A)) = pull (𝟙 A.spectrum)
    rw [pull_pointHom]
    rfl
  map_comp {A B C} f g := by
    apply Quiver.Hom.unop_inj
    apply (pullEquiv A C).injective
    change pull (pointHom (f ≫ g)) = pull (pointHom g ≫ pointHom f)
    rw [pull_pointHom]
    apply hom_ext
    ext k x
    change g.alg (f.alg k) x = k (pointMap f (pointMap g x))
    rw [pointMap_apply g, pointMap_apply f]

/-- Spectral duality including the involution and the distinguished projection. -/
def spectralEquivalence : Crossedᵒᵖ ≌ Decorated :=
  CategoryTheory.Equivalence.mk spectralDual algebraDual
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun {X Y} f => by
      simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      apply Quiver.Hom.unop_inj
      change f.unop = pointHom (pull (A := ⟨X.unop⟩) (B := ⟨Y.unop⟩) f.unop)
      exact (pointHom_pull (A := ⟨X.unop⟩) (B := ⟨Y.unop⟩) f.unop).symm))
    (NatIso.ofComponents (fun A => Iso.refl A) (fun f => by
      simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      exact pull_pointHom f))

abbrev BraidedAlgebras := CategoryTheory.Monoidal.Transported spectralEquivalence

end Decorated
end

end OMA.S_mo_452255

open OMA.S_mo_452255 CategoryTheory
open scoped MonoidalCategory

noncomputable section

namespace OMA.S_mo_452255.Decorated

def actualMonoidal : MonoidalCategory Decorated :=
  inferInstanceAs (MonoidalCategory BraidedAlgebras)

def actualBraided : @BraidedCategory Decorated _ actualMonoidal :=
  inferInstanceAs (BraidedCategory BraidedAlgebras)

theorem nonSymmetricOnAlgebras :
    letI : MonoidalCategory Decorated := actualMonoidal
    letI : BraidedCategory Decorated := actualBraided
    ∃ A B : Decorated, Nontrivial A.spectrum ∧ Nontrivial B.spectrum ∧
      (β_ A B).hom ≫ (β_ B A).hom ≠ 𝟙 (A ⊗ B) := by
  letI : MonoidalCategory Decorated := actualMonoidal
  letI : BraidedCategory Decorated := actualBraided
  obtain ⟨X, Y, hX, hY, hne⟩ := Crossed.exists_nontrivial_braiding_ne
  let X' : Crossedᵒᵖ := Opposite.op X
  let Y' : Crossedᵒᵖ := Opposite.op Y
  refine ⟨spectralDual.obj X', spectralDual.obj Y', hX, hY, ?_⟩
  intro h
  have h' : (β_ X' Y').hom ≫ (β_ Y' X').hom = 𝟙 (X' ⊗ Y') := by
    apply spectralEquivalence.functor.map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    exact h
  apply hne
  simpa only [X', Y', Opposite.unop_op, CategoryTheory.unop_tensorObj,
    CategoryTheory.unop_comp, unop_hom_braiding, CategoryTheory.unop_id] using
    congrArg Quiver.Hom.unop h'

end OMA.S_mo_452255.Decorated

theorem OMA.solution : type_of% @OMA.S_mo_452255.main := by
  refine ⟨?_, ?_, ?_, ?_, Decorated.actualMonoidal, Decorated.actualBraided, ?_,
    ?_, Decorated.nonSymmetricOnAlgebras⟩
  · intro A
    letI := Fintype.ofFinite A.spectrum
    exact ⟨finiteFunctionCStar A.spectrum⟩
  · intro A
    letI := Fintype.ofFinite A.spectrum
    exact ⟨finiteFunctionOperator A.spectrum, finiteFunctionOperator_injective A.spectrum,
      finiteFunctionOperator_isometry A.spectrum, fun a z x => finiteFunctionOperator_apply a z x⟩
  · intro A
    refine ⟨A.action, fun _ => rfl, ?_, A.projection_selfAdjoint, A.projection_idempotent,
      A.projection_invariant⟩
    intro a
    funext x
    exact congrArg a (A.spectrum.flip_flip x)
  · intro A B f
    refine ⟨Decorated.pointHom f, Decorated.pointMap_apply f, ?_⟩
    intro q hq
    apply (Decorated.pullEquiv A B).injective
    change Decorated.pull q = Decorated.pull (Decorated.pointHom f)
    rw [Decorated.pull_pointHom]
    apply Decorated.hom_ext
    ext a x
    exact (hq a x).symm
  · intro A B
    rfl
  · intro A B
    exact ⟨finiteFunctionStarTensor A.spectrum B.spectrum,
      fun a b x y => finiteFunctionStarTensor_tmul a b (x, y)⟩

end

