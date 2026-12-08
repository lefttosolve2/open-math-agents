import OMAStatements.S_mo_176517
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import Mathlib.CategoryTheory.Types.Monomorphisms

/-
Crux for the finite skeletal proof. For all simplicial sets X and Y, all
monomorphisms i : X ⟶ Y, all topological spaces T, all continuous maps
f : |Y| → T and all continuous maps H : I × |X| → T satisfying
H(0,x) = f(|i|(x)) for every x : |X|, there exists a continuous map
G : I × |Y| → T with G(0,y) = f(y) for every y : |Y| and
G(t,|i|(x)) = H(t,x) for every t : I and x : |X|.

-/

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open OMA.S_mo_176517

universe u

noncomputable section

namespace OMA.Mo176517

private def includeElements (K : SSet.{u}) (n : ℕ) :
    (restricted K n).Elements ⥤ K.Elements where
  obj x := ⟨op (shape x), x.2⟩
  map f := ⟨(backward f).op, f.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev Fiber {K : SSet.{u}} (n : ℕ) (x : K.Elements) :=
  CostructuredArrow (includeElements K n) x

section Fiber

variable {K : SSet.{u}} {n : ℕ} {x : K.Elements}

private abbrev base (a : Fiber n x) : x.1.unop ⟶ shape a.left :=
  a.hom.val.unop

private lemma base_property (a : Fiber n x) : K.map (base a).op a.left.2 = x.2 :=
  a.hom.property

private lemma base_naturality {a b : Fiber n x} (f : a ⟶ b) :
    base b ≫ backward f.left = base a :=
  congrArg (fun h => Quiver.Hom.unop (Subtype.val h)) (CostructuredArrow.w f)

private def fiberObj {d : SimplexCategory} (hd : d.len ≤ n)
    (y : K.obj (op d)) (q : x.1.unop ⟶ d) (hq : K.map q.op y = x.2) : Fiber n x := by
  let a : (restricted K n).Elements := ⟨op ⟨d, hd⟩, y⟩
  exact CostructuredArrow.mk (Y := a) (show (includeElements K n).obj a ⟶ x from
    ⟨q.op, hq⟩)

private def fiberHom {a b : Fiber n x} (h : shape b.left ⟶ shape a.left)
    (hs : K.map h.op a.left.2 = b.left.2) (hq : base b ≫ h = base a) : a ⟶ b :=
  CostructuredArrow.homMk ⟨(show b.left.1.unop ⟶ a.left.1.unop from ⟨h⟩).op, hs⟩
    (Subtype.ext (Quiver.Hom.unop_inj hq))

private lemma fiberHom_ext {a b : Fiber n x} (f g : a ⟶ b)
    (h : backward f.left = backward g.left) : f = g :=
  CostructuredArrow.hom_ext _ _ (Subtype.ext (Quiver.Hom.unop_inj
    (ObjectProperty.hom_ext _ h)))

private lemma fiberHom_eq {a b : Fiber n x} (f g : a ⟶ b) [Epi (base b)] : f = g := by
  apply fiberHom_ext
  rw [← cancel_epi (base b), base_naturality f, base_naturality g]

private noncomputable def reduceObj (a : Fiber n x) : Fiber n x :=
  fiberObj ((SimplexCategory.len_le_of_mono (image.ι (base a))).trans a.left.1.unop.property)
    (K.map (image.ι (base a)).op a.left.2)
    (factorThruImage (base a)) (by
      rw [← K.map_comp_apply, ← op_comp, image.fac, base_property])

private instance (a : Fiber n x) : Epi (base (reduceObj a)) :=
  inferInstanceAs (Epi (factorThruImage (base a)))

private noncomputable def toReduce (a : Fiber n x) : a ⟶ reduceObj a :=
  fiberHom (image.ι (base a)) rfl (image.fac _)

private lemma reduceSquare {a b : Fiber n x} (f : a ⟶ b) :
    CommSq (factorThruImage (base a)) (factorThruImage (base b))
      (image.ι (base a)) (image.ι (base b) ≫ backward f.left) := by
  constructor
  rw [image.fac, ← Category.assoc, image.fac, base_naturality f]

private noncomputable def reduceHom {a b : Fiber n x} (f : a ⟶ b) :
    reduceObj a ⟶ reduceObj b := by
  let sq := reduceSquare f
  refine fiberHom sq.lift ?_ sq.fac_left
  change K.map sq.lift.op (K.map (image.ι (base a)).op a.left.2) =
    K.map (image.ι (base b)).op b.left.2
  rw [← K.map_comp_apply, ← op_comp, sq.fac_right, op_comp, K.map_comp_apply]
  rw [show K.map (backward f.left).op a.left.2 = b.left.2 from f.left.property]

private noncomputable def reduce : Fiber n x ⥤ Fiber n x where
  obj := reduceObj
  map := reduceHom
  map_id _ := fiberHom_eq _ _
  map_comp _ _ := fiberHom_eq _ _

private noncomputable def toReduction : 𝟭 (Fiber n x) ⟶ reduce where
  app := toReduce
  naturality a b f := by
    letI : Epi (base (reduce.obj b)) := inferInstanceAs (Epi (base (reduceObj b)))
    exact fiberHom_eq _ _

private lemma exists_from_core {m k : ℕ} {x₀ : K _⦋m⦌}
    (p : ⦋m⦌ ⟶ ⦋k⦌) [Epi p] (z : K.nonDegenerate k)
    (hp : x₀ = K.map p.op z) {d : SimplexCategory}
    (q : ⦋m⦌ ⟶ d) [Epi q] (y : K.obj (op d)) (hy : K.map q.op y = x₀) :
    ∃ s : d ⟶ ⦋k⦌, K.map s.op z = y ∧ q ≫ s = p := by
  induction d using SimplexCategory.rec with
  | _ d =>
    obtain ⟨l, s, hs, w, hw⟩ := K.exists_nonDegenerate y
    have hqs : x₀ = K.map (q ≫ s).op w := by
      rw [op_comp, K.map_comp_apply, ← hw, hy]
    have e := K.unique_nonDegenerate_dim x₀ p z hp (q ≫ s) w hqs
    subst l
    have hzw := K.unique_nonDegenerate_simplex x₀ p z hp (q ≫ s) w hqs
    have hps := K.unique_nonDegenerate_map x₀ p z hp (q ≫ s) w hqs
    exact ⟨s, by rw [hzw, ← hw], hps.symm⟩

private theorem fiber_contraction (K : SSet.{u}) (n : ℕ) [K.HasDimensionLE n]
    (x : K.Elements) :
    ∃ (c : Fiber n x) (R : Fiber n x ⥤ Fiber n x),
      Nonempty (𝟭 (Fiber n x) ⟶ R) ∧
      Nonempty ((Functor.const (Fiber n x)).obj c ⟶ R) := by
  obtain ⟨⟨d⟩, x₀⟩ := x
  induction d using SimplexCategory.rec with
  | _ m =>
      obtain ⟨k, p, hp, z, hz⟩ := K.exists_nonDegenerate x₀
      let x : K.Elements := ⟨op ⦋m⦌, x₀⟩
      let c : Fiber n x := fiberObj (K.dim_le_of_nonDegenerate z n) z p hz.symm
      let R : Fiber n x ⥤ Fiber n x := reduce
      refine ⟨c, R, ⟨toReduction⟩, ⟨?_⟩⟩
      have h (a : Fiber n x) : Nonempty (c ⟶ R.obj a) := by
        letI : Epi (base (R.obj a)) := inferInstanceAs (Epi (base (reduceObj a)))
        obtain ⟨s, hs, hq⟩ := exists_from_core p z hz (base (R.obj a))
          (R.obj a).left.2 (base_property (R.obj a))
        exact ⟨fiberHom s hs hq⟩
      change (Functor.const (Fiber n x)).obj c ⟶ R
      refine ⟨fun a => Classical.choice (h a), ?_⟩
      intro a b f
      letI : Epi (base (R.obj b)) := inferInstanceAs (Epi (base (reduceObj b)))
      exact fiberHom_eq _ _

end Fiber

section Bar

private abbrev shapeFunctor (K : SSet.{u}) (n : ℕ) :
    (restricted K n).Elements ⥤ SimplexCategoryᵒᵖ :=
  includeElements K n ⋙ CategoryOfElements.π K

private abbrev BarCat (K : SSet.{u}) (n : ℕ) (a : SimplexCategoryᵒᵖ) :=
  CostructuredArrow (shapeFunctor K n) a

private def value {K : SSet.{u}} {n : ℕ} {a : SimplexCategoryᵒᵖ}
    (z : BarCat K n a) : K.obj a := K.map z.hom z.left.2

private lemma value_map {K : SSet.{u}} {n : ℕ} {a b : SimplexCategoryᵒᵖ}
    (f : a ⟶ b) (z : BarCat K n a) :
    value ((CostructuredArrow.map f).obj z) = K.map f (value z) :=
  K.map_comp_apply z.hom f z.left.2

private lemma value_hom {K : SSet.{u}} {n : ℕ} {a : SimplexCategoryᵒᵖ}
    {z w : BarCat K n a} (f : z ⟶ w) : value z = value w := by
  have h := CostructuredArrow.w f
  change (backward f.left).op ≫ w.hom = z.hom at h
  change K.map z.hom z.left.2 = K.map w.hom w.left.2
  calc
    _ = K.map ((backward f.left).op ≫ w.hom) z.left.2 :=
      congrArg (fun g => K.map g z.left.2) h.symm
    _ = K.map w.hom (K.map (backward f.left).op z.left.2) :=
      K.map_comp_apply _ _ _
    _ = _ := congrArg (fun y => K.map w.hom y) f.left.property

private def barCatFunctor (K : SSet.{u}) (n : ℕ) : SimplexCategoryᵒᵖ ⥤ Cat.{0,u} where
  obj a := Cat.of (BarCat K n a)
  map f := (CostructuredArrow.map f).toCatHom
  map_id a := by
    apply Cat.Hom.ext
    change CostructuredArrow.map (S := shapeFunctor K n) (𝟙 a) = 𝟭 _
    apply CategoryTheory.Functor.ext (fun z => CostructuredArrow.map_id (f := z))
  map_comp f g := by
    apply Cat.Hom.ext
    change CostructuredArrow.map (S := shapeFunctor K n) (f ≫ g) =
      CostructuredArrow.map f ⋙ CostructuredArrow.map g
    apply CategoryTheory.Functor.ext (fun z => CostructuredArrow.map_comp (h := z))

private abbrev diagonal (B : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : SSet.{u} :=
  CategoryTheory.Functor.diag _ ⋙ (CategoryTheory.Functor.uncurry.obj B)

private abbrev bar (K : SSet.{u}) (n : ℕ) : SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  barCatFunctor K n ⋙ nerveFunctor

private def barForget (K : SSet.{u}) (n : ℕ) :
    bar K n ⟶ (Functor.const _).obj (homotopyColimit K n) where
  app a := nerveMap (CostructuredArrow.proj (shapeFunctor K n) a)
  naturality a b f := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro c
    change _ = _
    rfl

private def discreteRows (K : SSet.{u}) : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj a := (Functor.const _).obj (K.obj a)
  map f := (Functor.const _).map (K.map f)
  map_id a := by rw [K.map_id]; rfl
  map_comp f g := by simp only [Functor.map_comp]

private def barAugment (K : SSet.{u}) (n : ℕ) : bar K n ⟶ discreteRows K where
  app a :=
    { app b := ↾fun c => value (K := K) (n := n) (c.obj 0)
      naturality a b f := by
        apply ConcreteCategory.hom_ext
        intro c
        exact value_hom (c.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0)))) |>.symm }
  naturality a b f := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro c
    exact value_map f (c.obj 0)

private def diagonalMap {B D : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (f : B ⟶ D) :
    diagonal B ⟶ diagonal D :=
  CategoryTheory.Functor.whiskerLeft (CategoryTheory.Functor.diag _) ((CategoryTheory.Functor.uncurry).map f)

private def diagonalConstIso (X : SSet.{u}) : diagonal ((Functor.const _).obj X) ≅ X :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro a b f; simp [diagonal])

private def diagonalDiscreteIso (K : SSet.{u}) : diagonal (discreteRows K) ≅ K :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro a b f; simp [diagonal]; rfl)

private def pr (K : SSet.{u}) (n : ℕ) : diagonal (bar K n) ⟶ homotopyColimit K n :=
  diagonalMap (barForget K n) ≫ (diagonalConstIso _).hom

private def aug (K : SSet.{u}) (n : ℕ) : diagonal (bar K n) ⟶ K :=
  diagonalMap (barAugment K n) ≫ (diagonalDiscreteIso _).hom

open MonoidalCategory

private abbrev barChain {K : SSet.{u}} {n : ℕ} {a : SimplexCategoryᵒᵖ}
    (c : (diagonal (bar K n)).obj a) := 
  show ComposableArrows (BarCat K n a) a.unop.len from c

private abbrev projectChain {K : SSet.{u}} {n : ℕ} {a : SimplexCategoryᵒᵖ}
    (c : ComposableArrows (BarCat K n a) a.unop.len) :=
  c ⋙ CostructuredArrow.proj (shapeFunctor K n) a

private abbrev switchVertex {d : SimplexCategory} (s : Fin 2) (i j : Fin (d.len + 1)) :=
  if s = 0 then i else j

private lemma switchVertex_map {d d' : SimplexCategory}
    (g : Fin (d.len + 1) → Fin (d'.len + 1)) (s : Fin 2)
    (i j : Fin (d.len + 1)) (i' j' : Fin (d'.len + 1))
    (hi : g i = i') (hj : g j = j') :
    g (switchVertex (d := d) s i j) = switchVertex (d := d') s i' j' := by
  unfold switchVertex
  split <;> assumption

private lemma switchVertex_le {d : SimplexCategory} {s t : Fin 2}
    (hst : s ≤ t) {i j i' j' : Fin (d.len + 1)}
    (hi : i ≤ i') (hj : j ≤ j') (hij : i ≤ j) :
    switchVertex (d := d) s i j ≤ switchVertex (d := d) t i' j' := by
  unfold switchVertex
  split <;> split
  · exact hi
  · exact hij.trans hj
  · rename_i hs ht
    rw [ht] at hst
    exact (hs (le_antisymm hst (Fin.zero_le _))).elim
  · exact hj

private lemma first_le_barVertex {K : SSet.{u}} {n : ℕ} {a : SimplexCategoryᵒᵖ}
    (c : ComposableArrows (BarCat K n a) a.unop.len) (i : Fin (a.unop.len + 1)) :
    (firstVertexMap (projectChain c)).toOrderHom i ≤ (c.obj 0).hom.unop.toOrderHom i := by
  let e := (c.map (homOfLE (Fin.zero_le i))).left
  have h : (c.obj 0).hom.unop = (c.obj i).hom.unop ≫ backward e :=
    (congrArg Quiver.Hom.unop (CostructuredArrow.w (c.map (homOfLE (Fin.zero_le i))))).symm
  rw [h]
  exact (backward e).toOrderHom.monotone (Fin.zero_le _)

private def switchMap {K : SSet.{u}} {n : ℕ} {a : SimplexCategoryᵒᵖ}
    (c : ComposableArrows (BarCat K n a) a.unop.len) (s : a.unop ⟶ ⦋1⦌) :
    a.unop ⟶ shape (c.obj 0).left :=
  SimplexCategory.Hom.mk
    { toFun := fun i => switchVertex (d := shape (c.obj 0).left) (s.toOrderHom i)
        ((firstVertexMap (projectChain c)).toOrderHom i) ((c.obj 0).hom.unop.toOrderHom i)
      monotone' := fun _ _ hij => switchVertex_le (s.toOrderHom.monotone hij)
        ((firstVertexMap (projectChain c)).toOrderHom.monotone hij)
        ((c.obj 0).hom.unop.toOrderHom.monotone hij) (first_le_barVertex c _) }

private def switchHom (K : SSet.{u}) (n : ℕ) :
    diagonal (bar K n) ⊗ Δ[1] ⟶ K where
  app a := ↾fun p =>
    K.map (switchMap (barChain (K := K) (n := n) p.1) (SSet.stdSimplex.objEquiv p.2)).op
      ((barChain (K := K) (n := n) p.1).obj 0).left.2
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    intro p
    let c : ComposableArrows (BarCat K n a) a.unop.len := p.1
    let s : a.unop ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv p.2
    let d := (c.whiskerLeft (SimplexCategory.toCat.map f.unop).toFunctor) ⋙
      CostructuredArrow.map (S := shapeFunctor K n) f
    let e := (c.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0)))).left
    change K.map (switchMap d (f.unop ≫ s)).op (d.obj 0).left.2 =
      K.map f (K.map (switchMap c s).op (c.obj 0).left.2)
    have he : K.map (backward e).op (c.obj 0).left.2 = (d.obj 0).left.2 := e.property
    suffices h : (backward e).op ≫ (switchMap d (f.unop ≫ s)).op =
        (switchMap c s).op ≫ f by
      rw [← he]
      calc
        _ = K.map ((backward e).op ≫ (switchMap d (f.unop ≫ s)).op) (c.obj 0).left.2 :=
          (K.map_comp_apply _ _ _).symm
        _ = K.map ((switchMap c s).op ≫ f) (c.obj 0).left.2 :=
          congrArg (fun g => K.map g (c.obj 0).left.2) h
        _ = _ := K.map_comp_apply _ _ _
    apply Quiver.Hom.unop_inj
    apply SimplexCategory.Hom.ext
    apply DFunLike.ext
    intro i
    change Fin (b.unop.len + 1) at i
    change (backward e).toOrderHom
      (switchVertex (d := shape (d.obj 0).left) (s.toOrderHom (f.unop.toOrderHom i))
        ((firstVertexMap (projectChain d)).toOrderHom i)
        ((d.obj 0).hom.unop.toOrderHom i)) =
      switchVertex (d := shape (c.obj 0).left) (s.toOrderHom (f.unop.toOrderHom i))
        ((firstVertexMap (projectChain c)).toOrderHom (f.unop.toOrderHom i))
        ((c.obj 0).hom.unop.toOrderHom (f.unop.toOrderHom i))
    apply switchVertex_map
    ·
      change (backward e).toOrderHom
        ((backward (c.map (homOfLE (f.unop.toOrderHom.monotone (Fin.zero_le i)))).left).toOrderHom 0) =
        (backward (c.map (homOfLE (Fin.zero_le (f.unop.toOrderHom i)))).left).toOrderHom 0
      rw [← homOfLE_comp (Fin.zero_le (f.unop.toOrderHom 0))
        (f.unop.toOrderHom.monotone (Fin.zero_le i)), c.map_comp]
      rfl
    ·
      have h := congrArg Quiver.Hom.unop
        (CostructuredArrow.w (c.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0)))))
      change (c.obj (f.unop.toOrderHom 0)).hom.unop ≫ backward e = (c.obj 0).hom.unop at h
      change ((c.obj (f.unop.toOrderHom 0)).hom.unop ≫ backward e).toOrderHom
        (f.unop.toOrderHom i) = _
      rw [h]
      rfl

private noncomputable def compareBarHomotopy (K : SSet.{u}) (n : ℕ) :
    SSet.Homotopy (pr K n ≫ comparison K n) (aug K n) where
  h := switchHom K n
  h₀ := by
    apply NatTrans.ext
    funext a
    apply ConcreteCategory.hom_ext
    intro c
    let d : ComposableArrows (BarCat K n a) a.unop.len := c
    change K.map
      (switchMap d (SSet.stdSimplex.objEquiv ((SSet.ι₀.app a c).2))).op (d.obj 0).left.2 =
      K.map (firstVertexMap (projectChain d)).op (d.obj 0).left.2
    apply congrArg (fun g => K.map g (d.obj 0).left.2)
    apply Quiver.Hom.unop_inj
    apply SimplexCategory.Hom.ext
    apply DFunLike.ext
    intro i
    rfl
  h₁ := by
    apply NatTrans.ext
    funext a
    apply ConcreteCategory.hom_ext
    intro c
    let d : ComposableArrows (BarCat K n a) a.unop.len := c
    change K.map
      (switchMap d (SSet.stdSimplex.objEquiv ((SSet.ι₁.app a c).2))).op (d.obj 0).left.2 =
      K.map (d.obj 0).hom (d.obj 0).left.2
    apply congrArg (fun g => K.map g (d.obj 0).left.2)
    apply Quiver.Hom.unop_inj
    apply SimplexCategory.Hom.ext
    apply DFunLike.ext
    intro i
    rfl
  rel := by
    apply NatTrans.ext
    funext a
    apply ConcreteCategory.hom_ext
    intro p
    exact (show False from p.1.2).elim

section Columns

variable {K : SSet.{u}} {n : ℕ} {a b : SimplexCategoryᵒᵖ}

private abbrev horizontalRow (K : SSet.{u}) (n : ℕ) (b : SimplexCategoryᵒᵖ) :=
  (bar K n).flip.obj b

private abbrev columnChain (K : SSet.{u}) (n : ℕ) (b : SimplexCategoryᵒᵖ) :=
  ComposableArrows (restricted K n).Elements b.unop.len

private abbrev lastShape (c : columnChain K n b) :=
  shape (c.obj (Fin.last b.unop.len))

private abbrev lastObject (c : columnChain K n b) :=
  (shapeFunctor K n).obj (c.obj (Fin.last b.unop.len))

private def liftChain (c : columnChain K n b) (q : lastObject c ⟶ a) :
    ComposableArrows (BarCat K n a) b.unop.len where
  obj i := CostructuredArrow.mk
    ((shapeFunctor K n).map (c.map (homOfLE (Fin.le_last i))) ≫ q)
  map {i j} f := CostructuredArrow.homMk (c.map f) (by
    change (shapeFunctor K n).map (c.map f) ≫
      ((shapeFunctor K n).map (c.map (homOfLE (Fin.le_last j))) ≫ q) =
        (shapeFunctor K n).map (c.map (homOfLE (Fin.le_last i))) ≫ q
    rw [← Category.assoc, ← Functor.map_comp, ← c.map_comp]
    rfl)
  map_id i := CostructuredArrow.hom_ext _ _ (c.map_id i)
  map_comp f g := CostructuredArrow.hom_ext _ _ (c.map_comp f g)

private lemma pr_app_surjective (K : SSet.{u}) (n : ℕ) (a : SimplexCategoryᵒᵖ) :
    Function.Surjective ((pr K n).app a) := by
  intro c
  let d : columnChain K n a := c
  refine ⟨liftChain d (SimplexCategory.const a.unop (lastShape d) 0).op, ?_⟩
  change liftChain d (SimplexCategory.const a.unop (lastShape d) 0).op ⋙
    CostructuredArrow.proj (shapeFunctor K n) a = d
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j f
  change d.map f = 𝟙 _ ≫ d.map f ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

private lemma commaLeft_eqToHom {P Q : Type*} [Category* P] [Category* Q]
    {F : P ⥤ Q} {q : Q} {x y : CostructuredArrow F q} (h : x = y) :
    (eqToHom h : x ⟶ y).left = eqToHom (congrArg CostructuredArrow.left h) := by
  subst y
  rfl

private lemma liftChain_natural (c : columnChain K n b) (q : lastObject c ⟶ a)
    {a' : SimplexCategoryᵒᵖ} (f : a ⟶ a') :
    (horizontalRow K n b).map f (liftChain c q) = liftChain c (q ≫ f) := by
  change liftChain c q ⋙ CostructuredArrow.map (S := shapeFunctor K n) f = _
  fapply CategoryTheory.Functor.ext
  · intro i
    change CostructuredArrow.mk
      (((shapeFunctor K n).map (c.map (homOfLE (Fin.le_last i))) ≫ q) ≫ f) =
      CostructuredArrow.mk
        ((shapeFunctor K n).map (c.map (homOfLE (Fin.le_last i))) ≫ (q ≫ f))
    rw [Category.assoc]
  · intro i j g
    apply CostructuredArrow.hom_ext
    simp only [CostructuredArrow.proj_map, CategoryTheory.Functor.comp_map,
      CostructuredArrow.homMk_left, CostructuredArrow.map_map_left,
      CostructuredArrow.comp_left, commaLeft_eqToHom, eqToHom_refl, Category.id_comp,
      Category.comp_id]
    change c.map g =
      eqToHom (rfl : c.obj i = c.obj i) ≫ c.map g ≫ eqToHom (rfl : c.obj j = c.obj j)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private def columnSection (K : SSet.{u}) (n : ℕ) (b : SimplexCategoryᵒᵖ) :
    (Functor.const _).obj (columnChain K n b) ⟶ horizontalRow K n b where
  app a := ↾fun c => liftChain c (SimplexCategory.const a.unop (lastShape c) 0).op
  naturality a a' f := by
    apply ConcreteCategory.hom_ext
    intro c
    change liftChain c (SimplexCategory.const a'.unop (lastShape c) 0).op =
      (horizontalRow K n b).map f (liftChain c (SimplexCategory.const a.unop (lastShape c) 0).op)
    let q : lastObject c ⟶ a := (SimplexCategory.const a.unop (lastShape c) 0).op
    have he : (SimplexCategory.const a'.unop (lastShape c) 0).op = q ≫ f := by
      apply Quiver.Hom.unop_inj
      apply SimplexCategory.Hom.ext
      apply DFunLike.ext
      intro i
      rfl
    exact (congrArg (liftChain c) he).trans
      (liftChain_natural (K := K) (n := n) (b := b) c q f).symm

private abbrev unliftChain (c : ComposableArrows (BarCat K n a) b.unop.len) :
    columnChain K n b :=
  c ⋙ CostructuredArrow.proj (shapeFunctor K n) a

private lemma liftChain_unliftChain (c : ComposableArrows (BarCat K n a) b.unop.len) :
    liftChain (unliftChain c) (c.obj (Fin.last b.unop.len)).hom = c := by
  fapply CategoryTheory.Functor.ext
  · intro i
    have h := CostructuredArrow.w (c.map (homOfLE (Fin.le_last i)))
    change CostructuredArrow.mk
      ((shapeFunctor K n).map (c.map (homOfLE (Fin.le_last i))).left ≫
        (c.obj (Fin.last b.unop.len)).hom) = c.obj i
    rw [h]
    exact (CostructuredArrow.eq_mk _).symm
  · intro i j g
    apply CostructuredArrow.hom_ext
    simp only [CostructuredArrow.homMk_left, CostructuredArrow.comp_left,
      commaLeft_eqToHom, eqToHom_refl, Category.id_comp, Category.comp_id,
      CategoryTheory.Functor.comp_map, CostructuredArrow.proj_map]
    change (c.map g).left =
      eqToHom (rfl : (c.obj i).left = (c.obj i).left) ≫ (c.map g).left ≫
        eqToHom (rfl : (c.obj j).left = (c.obj j).left)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma unliftChain_liftChain (c : columnChain K n b) (q : lastObject c ⟶ a) :
    unliftChain (liftChain c q) = c := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j f
  change c.map f = 𝟙 _ ≫ c.map f ≫ 𝟙 _
  simp

private def columnSwitch {q : SimplexCategory} (f : a.unop ⟶ q)
    (t : a.unop ⟶ ⦋1⦌) : a.unop ⟶ q :=
  SimplexCategory.Hom.mk
    { toFun := fun i => switchVertex (d := q) (t.toOrderHom i) 0 (f.toOrderHom i)
      monotone' := fun _ _ hij => switchVertex_le (t.toOrderHom.monotone hij)
        le_rfl (f.toOrderHom.monotone hij) (Fin.zero_le _) }

private def columnHom (K : SSet.{u}) (n : ℕ) (b : SimplexCategoryᵒᵖ) :
    horizontalRow K n b ⊗ Δ[1] ⟶ horizontalRow K n b where
  app a := ↾fun p =>
    let c : ComposableArrows (BarCat K n a) b.unop.len := p.1
    liftChain (unliftChain c) (columnSwitch (c.obj (Fin.last b.unop.len)).hom.unop
      (SSet.stdSimplex.objEquiv p.2)).op
  naturality a a' f := by
    apply ConcreteCategory.hom_ext
    intro p
    let c : ComposableArrows (BarCat K n a) b.unop.len := p.1
    let t : a.unop ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv p.2
    let d := c ⋙ CostructuredArrow.map (S := shapeFunctor K n) f
    let q := (c.obj (Fin.last b.unop.len)).hom
    change liftChain (unliftChain d) (columnSwitch (q ≫ f).unop (f.unop ≫ t)).op =
      (horizontalRow K n b).map f (liftChain (unliftChain c) (columnSwitch q.unop t).op)
    exact (liftChain_natural (K := K) (n := n) (b := b)
      (unliftChain c) (columnSwitch q.unop t).op f).symm

private noncomputable def columnContraction (K : SSet.{u}) (n : ℕ) (b : SimplexCategoryᵒᵖ) :
    SSet.Homotopy ((barForget K n).flipApp b ≫ columnSection K n b)
      (𝟙 (horizontalRow K n b)) where
  h := columnHom K n b
  h₀ := by
    apply NatTrans.ext
    funext a
    apply ConcreteCategory.hom_ext
    intro c
    rfl
  h₁ := by
    apply NatTrans.ext
    funext a
    apply ConcreteCategory.hom_ext
    intro c
    exact liftChain_unliftChain c
  rel := by
    apply NatTrans.ext
    funext a
    apply ConcreteCategory.hom_ext
    intro p
    exact (show False from p.1.2).elim

private lemma columnSection_comp (K : SSet.{u}) (n : ℕ) (b : SimplexCategoryᵒᵖ) :
    columnSection K n b ≫ (barForget K n).flipApp b = 𝟙 _ := by
  apply NatTrans.ext
  funext a
  apply ConcreteCategory.hom_ext
  intro c
  exact unliftChain_liftChain (K := K) (n := n) (b := b) c
    (SimplexCategory.const a.unop (lastShape c) 0).op

end Columns

section

universe v

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {F G : C ⥤ D}

private def nerveHom (α : F ⟶ G) : nerve C ⊗ Δ[1] ⟶ nerve D where
  app a := ↾fun p =>
    let c : ComposableArrows C a.unop.len := p.1
    let t : a.unop ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv p.2
    ((SimplexCategory.toCat.map t).toFunctor.prod' c) ⋙
      CategoryTheory.Functor.uncurry.obj (ComposableArrows.mk₁ α)
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    intro p
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro i j g
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

private noncomputable def homotopyOfNatTrans (α : F ⟶ G) :
    SSet.Homotopy (nerveMap F) (nerveMap G) where
  h := nerveHom α
  h₀ := by
    apply NatTrans.ext
    funext a
    apply ConcreteCategory.hom_ext
    intro c
    let d : ComposableArrows C a.unop.len := c
    change ((SimplexCategory.toCat.map (SimplexCategory.const a.unop ⦋1⦌ 0)).toFunctor.prod' d) ⋙
      CategoryTheory.Functor.uncurry.obj (ComposableArrows.mk₁ α) = d ⋙ F
    fapply CategoryTheory.Functor.ext
    · intro i
      rfl
    · intro i j g
      change Fin (a.unop.len + 1) at i j
      change (i ⟶ j) at g
      change ((ComposableArrows.mk₁ α).map (𝟙 (0 : Fin 2))).app (d.obj i) ≫
        F.map (d.map g) = eqToHom _ ≫ F.map (d.map g) ≫ eqToHom _
      have h : ((ComposableArrows.mk₁ α).map (𝟙 (0 : Fin 2))).app (d.obj i) =
          𝟙 (F.obj (d.obj i)) :=
        congrArg (fun t => t.app (d.obj i)) ((ComposableArrows.mk₁ α).map_id (0 : Fin 2))
      exact (congrArg (fun l => l ≫ F.map (d.map g)) h).trans
        (congrArg (fun r => 𝟙 _ ≫ r) (Category.comp_id (F.map (d.map g))).symm)
  h₁ := by
    apply NatTrans.ext
    funext a
    apply ConcreteCategory.hom_ext
    intro c
    let d : ComposableArrows C a.unop.len := c
    change ((SimplexCategory.toCat.map (SimplexCategory.const a.unop ⦋1⦌ 1)).toFunctor.prod' d) ⋙
      CategoryTheory.Functor.uncurry.obj (ComposableArrows.mk₁ α) = d ⋙ G
    fapply CategoryTheory.Functor.ext
    · intro i
      rfl
    · intro i j g
      change Fin (a.unop.len + 1) at i j
      change (i ⟶ j) at g
      change ((ComposableArrows.mk₁ α).map (𝟙 (1 : Fin 2))).app (d.obj i) ≫
        G.map (d.map g) = eqToHom _ ≫ G.map (d.map g) ≫ eqToHom _
      have h : ((ComposableArrows.mk₁ α).map (𝟙 (1 : Fin 2))).app (d.obj i) =
          𝟙 (G.obj (d.obj i)) :=
        congrArg (fun t => t.app (d.obj i)) ((ComposableArrows.mk₁ α).map_id (1 : Fin 2))
      exact (congrArg (fun l => l ≫ G.map (d.map g)) h).trans
        (congrArg (fun r => 𝟙 _ ≫ r) (Category.comp_id (G.map (d.map g))).symm)
  rel := by
    apply NatTrans.ext
    funext a
    apply ConcreteCategory.hom_ext
    intro p
    exact (show False from p.1.2).elim

end

section CleanRows

variable {K : SSet.{u}} {n : ℕ} {a : SimplexCategoryᵒᵖ}

private abbrev rowElement (s : K.obj a) : K.Elements := ⟨a, s⟩

private def overValue (z : BarCat K n a) : Fiber n (rowElement (value z)) :=
  fiberObj z.left.1.unop.property z.left.2 z.hom.unop rfl

private def forgetValue {s : K.obj a} (z : Fiber n (rowElement s)) : BarCat K n a :=
  CostructuredArrow.mk (Y := z.left) z.hom.val

private lemma forgetValue_property {s : K.obj a} (z : Fiber n (rowElement s)) :
    value (forgetValue z) = s :=
  z.hom.property

private abbrev barBase (z : BarCat K n a) : a.unop ⟶ shape z.left :=
  z.hom.unop

private lemma barHom_square {z w : BarCat K n a} (f : z ⟶ w) :
    (barBase w) ≫ backward f.left = (barBase z) :=
  congrArg Quiver.Hom.unop (CostructuredArrow.w f)

private def barHom {z w : BarCat K n a} (h : shape w.left ⟶ shape z.left)
    (hs : K.map h.op z.left.2 = w.left.2) (hq : (barBase w) ≫ h = (barBase z)) : z ⟶ w :=
  CostructuredArrow.homMk ⟨(show w.left.1.unop ⟶ z.left.1.unop from ⟨h⟩).op, hs⟩
    (Quiver.Hom.unop_inj hq)

private lemma barHom_eq {z w : BarCat K n a} (f g : z ⟶ w) [Epi (barBase w)] : f = g := by
  apply CostructuredArrow.hom_ext
  apply Subtype.ext
  apply Quiver.Hom.unop_inj
  apply ObjectProperty.hom_ext
  change backward f.left = backward g.left
  exact (cancel_epi (barBase w)).mp ((barHom_square f).trans (barHom_square g).symm)

private def rowReduceObj (z : BarCat K n a) : BarCat K n a :=
  forgetValue (reduceObj (overValue z))

private instance rowReduce_epi (z : BarCat K n a) : Epi (barBase (rowReduceObj z)) :=
  inferInstanceAs (Epi (factorThruImage (barBase z)))

private def rowReduceMap {z w : BarCat K n a} (f : z ⟶ w) :
    rowReduceObj z ⟶ rowReduceObj w := by
  have sq : CommSq (factorThruImage (barBase z)) (factorThruImage (barBase w))
      (image.ι (barBase z)) (image.ι (barBase w) ≫ backward f.left) := by
    constructor
    rw [image.fac, ← Category.assoc, image.fac, barHom_square f]
  refine barHom sq.lift ?_ sq.fac_left
  change K.map sq.lift.op (K.map (image.ι (barBase z)).op z.left.2) =
    K.map (image.ι (barBase w)).op w.left.2
  rw [← K.map_comp_apply, ← op_comp, sq.fac_right, op_comp, K.map_comp_apply]
  rw [show K.map (backward f.left).op z.left.2 = w.left.2 from f.left.property]

private def rowReduction : BarCat K n a ⥤ BarCat K n a where
  obj := rowReduceObj
  map := rowReduceMap
  map_id z := by
    letI : Epi (barBase (rowReduceObj z)) := rowReduce_epi _
    exact barHom_eq _ _
  map_comp {z w v} f g := by
    letI : Epi (barBase (rowReduceObj v)) := rowReduce_epi _
    exact barHom_eq _ _

private def rowIdToReduction : 𝟭 (BarCat K n a) ⟶ rowReduction where
  app z := by
    exact barHom (z := z) (w := rowReduceObj z)
      (image.ι (barBase z)) rfl (image.fac (barBase z))
  naturality z w f := by
    letI : Epi (barBase ((rowReduction (K := K) (n := n) (a := a)).obj w)) := rowReduce_epi w
    exact barHom_eq _ _

private lemma rowCenterExists [K.HasDimensionLE n] (s : K.obj a) :
    ∃ c : Fiber n (rowElement s),
      ∀ z : Fiber n (rowElement s), Nonempty (c ⟶ reduceObj z) := by
  obtain ⟨d⟩ := a
  induction d using SimplexCategory.rec with
  | _ m =>
    obtain ⟨k, p, hp, y, hy⟩ := K.exists_nonDegenerate s
    refine ⟨fiberObj (K.dim_le_of_nonDegenerate y n) y p hy.symm, ?_⟩
    intro z
    let w := reduceObj z
    letI : Epi (base w) := inferInstanceAs (Epi (base (reduceObj z)))
    obtain ⟨h, hh, he⟩ := exists_from_core p y hy (base w) w.left.2 (base_property w)
    exact ⟨fiberHom h hh he⟩

private def rowCenter [K.HasDimensionLE n] (s : K.obj a) :
    Fiber n (rowElement s) := (rowCenterExists (n := n) s).choose

private def rowCenterBar [K.HasDimensionLE n] (s : K.obj a) : BarCat K n a :=
  forgetValue (rowCenter (K := K) (n := n) s)

private def rowCenterFun [K.HasDimensionLE n] : BarCat K n a ⥤ BarCat K n a where
  obj z := rowCenterBar (value z)
  map f := eqToHom (congrArg rowCenterBar (value_hom f))
  map_id _ := eqToHom_refl _ _
  map_comp _ _ := (eqToHom_trans _ _).symm

private def rowCenterToReduction [K.HasDimensionLE n] :
    rowCenterFun ⟶ (rowReduction : BarCat K n a ⥤ BarCat K n a) where
  app z := by
    let f := ((rowCenterExists (n := n) (value z)).choose_spec (overValue z)).some
    exact barHom (backward f.left) f.left.property (base_naturality f)
  naturality z w f := by
    letI : Epi (barBase ((rowReduction (K := K) (n := n) (a := a)).obj w)) := rowReduce_epi w
    exact barHom_eq _ _

private def cleanRowSection (K : SSet.{u}) (n : ℕ) [K.HasDimensionLE n] (a : SimplexCategoryᵒᵖ) :
    (discreteRows K).obj a ⟶ (bar K n).obj a where
  app b := ↾fun (s : K.obj a) =>
    (Functor.const (Fin (b.unop.len + 1))).obj (rowCenterBar (K := K) (n := n) s)
  naturality b d f := by
    apply ConcreteCategory.hom_ext
    intro s
    change K.obj a at s
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro i j g
    change 𝟙 (rowCenterBar (K := K) (n := n) s) =
      eqToHom (rfl : rowCenterBar (K := K) (n := n) s = rowCenterBar (K := K) (n := n) s) ≫
        𝟙 _ ≫ eqToHom (rfl : rowCenterBar (K := K) (n := n) s = rowCenterBar (K := K) (n := n) s)
    simp

private lemma cleanRowSection_comp (K : SSet.{u}) (n : ℕ) [K.HasDimensionLE n]
    (a : SimplexCategoryᵒᵖ) :
    cleanRowSection K n a ≫ (barAugment K n).app a = 𝟙 _ := by
  apply NatTrans.ext
  funext b
  apply ConcreteCategory.hom_ext
  intro s
  change K.obj a at s
  exact forgetValue_property (rowCenter (K := K) (n := n) s)

private lemma cleanRowSection_nerve (K : SSet.{u}) (n : ℕ) [K.HasDimensionLE n]
    (a : SimplexCategoryᵒᵖ) :
    (barAugment K n).app a ≫ cleanRowSection K n a =
      nerveMap (rowCenterFun : BarCat K n a ⥤ BarCat K n a) := by
  apply NatTrans.ext
  funext b
  apply ConcreteCategory.hom_ext
  intro p
  let d : ComposableArrows (BarCat K n a) b.unop.len := p
  change (Functor.const (Fin (b.unop.len + 1))).obj (rowCenterBar (K := K) (n := n) (value (d.obj 0))) =
     d ⋙ rowCenterFun
  let h (i : Fin (b.unop.len + 1)) :
      rowCenterBar (K := K) (n := n) (value (d.obj 0)) = rowCenterBar (K := K) (n := n) (value (d.obj i)) :=
    congrArg (rowCenterBar (K := K) (n := n) (a := a)) (value_hom (d.map (homOfLE (Fin.zero_le i))))
  refine CategoryTheory.Functor.ext h ?_
  intro i j g
  change 𝟙 _ = eqToHom (h i) ≫
    eqToHom (congrArg (rowCenterBar (K := K) (n := n) (a := a)) (value_hom (d.map g))) ≫ eqToHom (h j).symm
  rw [eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl]

private lemma nerveMap_id (C : Type u) [Category C] : nerveMap (𝟭 C) = 𝟙 (nerve C) := by
  apply NatTrans.ext
  funext a
  apply ConcreteCategory.hom_ext
  intro c
  let d : ComposableArrows C a.unop.len := c
  change d ⋙ 𝟭 C = d
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j g
  change d.map g = 𝟙 _ ≫ d.map g ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

private noncomputable def cleanRowIdHomotopy (K : SSet.{u}) (n : ℕ) (a : SimplexCategoryᵒᵖ) :
    SSet.Homotopy (𝟙 (bar K n).obj a) (nerveMap (rowReduction (K := K) (n := n) (a := a))) := by
  change SSet.Homotopy (𝟙 (nerve (BarCat K n a))) (nerveMap
    (rowReduction (K := K) (n := n) (a := a)))
  rw [← nerveMap_id (BarCat K n a)]
  exact homotopyOfNatTrans (rowIdToReduction (K := K) (n := n) (a := a))

private noncomputable def cleanRowSectionHomotopy (K : SSet.{u}) (n : ℕ)
    [K.HasDimensionLE n] (a : SimplexCategoryᵒᵖ) :
    SSet.Homotopy ((barAugment K n).app a ≫ cleanRowSection K n a)
      (nerveMap (rowReduction (K := K) (n := n) (a := a))) := by
  rw [cleanRowSection_nerve]
  exact homotopyOfNatTrans (rowCenterToReduction (K := K) (n := n) (a := a))

end CleanRows

end Bar

private abbrev vertexAt {X : SSet.{u}} {a : SimplexCategory}
    (s : X.obj (op a)) (i : Fin (a.len + 1)) : X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ a i).op s

private lemma vertex_component {X : SSet.{u}} {a : SimplexCategory}
    (s : X.obj (op a)) (i : Fin (a.len + 1)) :
    SSet.π₀.mk (vertexAt s 0) = SSet.π₀.mk (vertexAt s i) := by
  let f := SimplexCategory.mkOfLe 0 i (Fin.zero_le _)
  refine SSet.π₀.sound (SSet.Edge.mk (X.map f.op s) ?_ ?_)
  · change X.map (SimplexCategory.δ (1 : Fin 2)).op (X.map f.op s) = vertexAt s 0
    rw [← X.map_comp_apply, ← op_comp, SimplexCategory.δ_one_eq_const,
      SimplexCategory.const_comp]
    rfl
  · change X.map (SimplexCategory.δ (0 : Fin 2)).op (X.map f.op s) = vertexAt s i
    rw [← X.map_comp_apply, ← op_comp, SimplexCategory.δ_zero_eq_const,
      SimplexCategory.const_comp]
    rfl

private def componentColor (X : SSet.{u}) : X ⟶ (Functor.const _).obj (X.π₀) where
  app a := ↾fun s => SSet.π₀.mk (vertexAt (a := a.unop) s 0)
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    intro s
    change SSet.π₀.mk (vertexAt (a := b.unop) (X.map f s) 0) =
      SSet.π₀.mk (vertexAt (a := a.unop) s 0)
    unfold vertexAt
    rw [← X.map_comp_apply]
    change SSet.π₀.mk (X.map ((SimplexCategory.const ⦋0⦌ b.unop 0 ≫ f.unop).op) s) = _
    rw [SimplexCategory.const_comp]
    exact (vertex_component s _).symm

private abbrev vertexReal {X : SSet.{u}} (x : X _⦋0⦌) : |X| :=
  TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app X).app _ x)


private def vertexComponent (X : SSet.{u}) : X.π₀ → ZerothHomotopy |X| :=
  TopCat.zerothHomotopyEquiv.symm ∘ SSet.mapπ₀ (sSetTopAdj.unit.app X)

private lemma vertexComponent_mk {X : SSet.{u}} (x : X _⦋0⦌) :
    vertexComponent X (.mk x) = ZerothHomotopy.mk (vertexReal x) :=
  TopCat.zerothHomotopyEquiv_symm_mk _

private lemma realizeVertex_hom {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    vertexReal (f.app _ x) = SSet.toTop.map f (vertexReal x) := by
  have h := NatTrans.congr_app (sSetTopAdj.unit.naturality f) (op ⦋0⦌)
  have hx := ConcreteCategory.congr_hom h x
  change (sSetTopAdj.unit.app Y).app _ (f.app _ x) =
    (TopCat.toSSet.map (SSet.toTop.map f)).app _ ((sSetTopAdj.unit.app X).app _ x) at hx
  unfold vertexReal
  rw [hx]
  rfl

private lemma vertexComponent_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (p : X.π₀) :
    vertexComponent Y (SSet.mapπ₀ f p) =
      pathComponentsMap (SSet.toTop.map f).hom (vertexComponent X p) := by
  induction p with
  | mk x =>
    rw [SSet.mapπ₀_mk, vertexComponent_mk, vertexComponent_mk, realizeVertex_hom]
    rfl

private lemma componentColor_vertex {X : SSet.{u}} (x : X _⦋0⦌) :
    (componentColor X).app _ x = SSet.π₀.mk x := by
  change SSet.π₀.mk (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x) = _
  simp [SimplexCategory.const_eq_id]

private lemma vertexComponent_injective (X : SSet.{u}) :
    Function.Injective (vertexComponent X) := by
  letI : TopologicalSpace X.π₀ := ⊥
  letI : DiscreteTopology X.π₀ := ⟨rfl⟩
  let T : TopCat.{u} := TopCat.of X.π₀
  let e := TopCat.toSSetIsoConst T
  let f : |X| ⟶ T := (sSetTopAdj.homEquiv X T).symm (componentColor X ≫ e.inv)
  have hf (x : X _⦋0⦌) : f (vertexReal x) = SSet.π₀.mk x := by
    have h := ConcreteCategory.congr_hom
      (congrArg (fun a : X ⟶ TopCat.toSSet.obj T => a.app (op ⦋0⦌))
        ((sSetTopAdj.homEquiv X T).apply_symm_apply (componentColor X ≫ e.inv))) x
    rw [sSetTopAdj.homEquiv_unit] at h
    change (TopCat.toSSet.map f).app _ ((sSetTopAdj.unit.app X).app _ x) =
      (e.inv.app _) ((componentColor X).app _ x) at h
    have he := congrArg (fun z => TopCat.toSSetObj₀Equiv (X := T) z) h
    change f (vertexReal x) = _ at he
    rw [he]
    change TopCat.toSSetObj₀Equiv ((e.inv.app _) ((componentColor X).app _ x)) = _
    rw [componentColor_vertex]
    rfl
  intro p q hpq
  induction p with
  | mk x =>
    induction q with
    | mk y =>
      rw [vertexComponent_mk, vertexComponent_mk] at hpq
      have hp : Joined (vertexReal x) (vertexReal y) := Quotient.exact hpq
      have h := hp.map f.hom.continuous
      rw [hf x, hf y] at h
      obtain ⟨p⟩ := h
      have hs := (isPreconnected_range p.continuous).subsingleton
      simpa only [p.source, p.target] using hs (Set.mem_range_self (0 : unitInterval))
        (Set.mem_range_self (1 : unitInterval))

private lemma vertexReal_eq {X : SSet.{u}} (x : X _⦋0⦌) :
    vertexReal x = SSet.toTop.map (SSet.yonedaEquiv.symm x) default := by
  unfold vertexReal TopCat.toSSetObj₀Equiv
  change ConcreteCategory.hom
    (((sSetTopAdj.unit.app X).app _ x).down : SimplexCategory.toTop.obj ⦋0⦌ ⟶ |X|) _ = _
  rw [sSetTopAdj_unit_app_app_down]
  change SSet.toTop.map (SSet.yonedaEquiv.symm x) (SSet.toTopSimplex.inv.app ⦋0⦌ _) =
    SSet.toTop.map (SSet.yonedaEquiv.symm x) default
  exact congrArg (SSet.toTop.map (SSet.yonedaEquiv.symm x)) (Subsingleton.elim _ _)

private lemma simplex_jointly_surjective (X : SSet.{u}) (p : |X|) :
    ∃ (a : SimplexCategory) (s : X.obj (op a)) (z : |SSet.stdSimplex.obj a|),
      SSet.toTop.map (SSet.yonedaEquiv.symm s) z = p := by
  obtain ⟨j, z, hz⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (SSet.toTop ⋙ forget TopCat) (Presheaf.colimitOfRepresentable X)) p
  exact ⟨j.unop.1.unop, j.unop.2, z, hz⟩

open scoped unitInterval

private abbrev geoSimplex (a : SimplexCategory) := _root_.stdSimplex ℝ (Fin (a.len + 1))

private def plot {X : SSet.{u}} {a : SimplexCategory}
    (s : X.obj (op a)) : C(geoSimplex a, |X|) :=
  (SSet.toTop.map (SSet.yonedaEquiv.symm s)).hom.comp ⟨a.toTopHomeo.symm, a.toTopHomeo.symm.continuous⟩

private lemma plot_map {X : SSet.{u}} {a b : SimplexCategory} (f : a ⟶ b)
    (s : X.obj (op b)) (z : geoSimplex a) :
    plot (X.map f.op s) z = plot s (_root_.stdSimplex.map f z) := by
  unfold plot
  rw [← SSet.yonedaEquiv_symm_naturality_left, SSet.toTop.map_comp]
  change (SSet.toTop.map (SSet.yonedaEquiv.symm s))
    (SSet.toTop.map (SSet.stdSimplex.map f) (a.toTopHomeo.symm z)) =
    (SSet.toTop.map (SSet.yonedaEquiv.symm s)) (b.toTopHomeo.symm (_root_.stdSimplex.map f z))
  rw [SimplexCategory.toTopHomeo_symm_naturality_apply]

private lemma plot_natural {X Y : SSet.{u}} (f : X ⟶ Y) {a : SimplexCategory}
    (s : X.obj (op a)) (z : geoSimplex a) :
    plot (f.app (op a) s) z = SSet.toTop.map f (plot s z) := by
  unfold plot
  rw [← SSet.yonedaEquiv_symm_comp s f, SSet.toTop.map_comp]
  rfl

private lemma plot_surj (X : SSet.{u}) (p : |X|) :
    ∃ (a : SimplexCategory) (s : X.obj (op a)) (z : geoSimplex a), plot s z = p := by
  obtain ⟨a, s, z, hz⟩ := simplex_jointly_surjective X p
  refine ⟨a, s, a.toTopHomeo z, ?_⟩
  exact ((congrArg (SSet.toTop.map (SSet.yonedaEquiv.symm s))
    (a.toTopHomeo.symm_apply_apply z)).trans hz)

section RealizedMonos

open scoped unitInterval Topology
open Finset

private lemma realizationCompact (X : SSet.{u}) [X.Finite] : CompactSpace |X| := by
  refine ⟨?_⟩
  have h : (Set.univ : Set |X|) = ⋃ s : X.N, Set.range
      (plot (X := X) (a := ⦋s.dim⦌) s.simplex) := by
    symm
    apply Set.eq_univ_iff_forall.mpr
    intro p
    obtain ⟨⟨d⟩, s, z, rfl⟩ := plot_surj X p
    obtain ⟨e, f, _, t, rfl⟩ := X.exists_nonDegenerate s
    refine Set.mem_iUnion.mpr ⟨SSet.N.mk t.val t.property, ?_⟩
    exact ⟨_root_.stdSimplex.map f z, (plot_map f t.val z).symm⟩
  rw [h]
  exact isCompact_iUnion (fun s => isCompact_range (plot (X := X) (a := ⦋s.dim⦌) s.simplex).continuous)

private abbrev weightSupport {A : Type*} [Fintype A] (w : stdSimplex ℝ A) :=
  {a : A // 0 < w.val a}

private lemma weightSupport_nonempty {A : Type*} [Fintype A] (w : stdSimplex ℝ A) :
    Nonempty (weightSupport w) := by
  by_contra! h
  have hz (a : A) : w.val a = 0 :=
    le_antisymm (le_of_not_gt (fun ha => h.false ⟨a,ha⟩)) (w.property.1 a)
  have hsum := stdSimplex.sum_eq_one w
  change ∑ a, w.val a = 1 at hsum
  simp only [hz, sum_const_zero, zero_ne_one] at hsum

private lemma supportSimplex {A : Type*} [Fintype A] [LinearOrder A]
    (w : stdSimplex ℝ A)
    :
    ∃ (d : ℕ) (g : Fin (d + 1) ≃o weightSupport w) (z : stdSimplex ℝ (Fin (d + 1))),
      (∀ i, 0 < z.val i) ∧ stdSimplex.map (Subtype.val ∘ g) z = w := by
  classical
  haveI : Nonempty (weightSupport w) := weightSupport_nonempty w
  have hd : 0 < Fintype.card (weightSupport w) := Fintype.card_pos
  obtain ⟨d, hd⟩ : ∃ d : ℕ, Fintype.card (weightSupport w) = d + 1 :=
    ⟨Fintype.card (weightSupport w) - 1, by omega⟩
  let g := Fintype.orderIsoFinOfCardEq (weightSupport w) hd
  let z : stdSimplex ℝ (Fin (d + 1)) := ⟨fun i => w.val (g i).val, by
    refine ⟨fun i => w.property.1 _, ?_⟩
    rw [Fintype.sum_equiv g.toEquiv (fun i => w.val (g i).val) (fun a => w.val a.val)
      (fun _ => rfl)]
    have he : (∑ a : weightSupport w, w.val a.val) =
        ∑ a ∈ univ.filter (fun a => 0 < w.val a), w.val a := by
      apply sum_bij (fun a _ => a.val)
      · exact fun a _ => mem_filter.mpr ⟨mem_univ _, a.property⟩
      · exact fun a _ b _ h => Subtype.ext h
      · exact fun a ha => ⟨⟨a, (mem_filter.mp ha).2⟩, mem_univ _, rfl⟩
      · exact fun _ _ => rfl
    rw [he]
    exact (sum_subset (filter_subset _ _) (fun a ha hn =>
      le_antisymm (le_of_not_gt (fun hp => hn (mem_filter.mpr ⟨ha,hp⟩))) (w.property.1 a))).trans
      (stdSimplex.sum_eq_one w)⟩
  refine ⟨d, g, z, (fun i => (g i).property), ?_⟩
  apply Subtype.ext
  funext a
  change (FunOnFinite.linearMap ℝ ℝ (Subtype.val ∘ g) z.val) a = w.val a
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases ha : 0 < w.val a
  · obtain ⟨i, hi⟩ := g.surjective (⟨a, ha⟩ : weightSupport w)
    have hi' := congrArg Subtype.val hi
    rw [sum_eq_single i]
    · exact congrArg w.val hi'
    · intro j hj hji
      exact (hji (g.injective (Subtype.ext ((mem_filter.mp hj).2.trans hi'.symm)))).elim
    · intro hni
      exact (hni (mem_filter.mpr ⟨mem_univ _, hi'⟩)).elim
  · rw [sum_eq_zero]
    · exact (le_antisymm (le_of_not_gt ha) (w.property.1 a)).symm
    · intro i hi
      exact (ha ((mem_filter.mp hi).2 ▸ (g i).property)).elim



private lemma map_coordinate {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] (f : A → B) (z : _root_.stdSimplex ℝ A) (b : B) :
    (_root_.stdSimplex.map f z).val b = ∑ a ∈ Finset.univ.filter (fun a => f a = b), z.val a := by
  classical
  exact FunOnFinite.linearMap_apply_apply (R := ℝ) (M := ℝ) f z.val b

private lemma map_coordinate_of_injective {A B : Type*} [Fintype A] [Fintype B]
    {f : A → B} (hf : Function.Injective f) (z : _root_.stdSimplex ℝ A) (a : A) :
    (_root_.stdSimplex.map f z).val (f a) = z.val a := by
  classical
  rw [map_coordinate, sum_eq_single a]
  · intro j hj hn
    exact (hn (hf (mem_filter.mp hj).2)).elim
  · simp

private lemma map_simplex_injective {A B : Type*} [Fintype A] [Fintype B]
    {f : A → B} (hf : Function.Injective f) : Function.Injective (_root_.stdSimplex.map (S := ℝ) f) := by
  intro z z' hz
  apply Subtype.ext
  funext a
  simpa only [map_coordinate_of_injective hf] using
    congrArg (fun p : _root_.stdSimplex ℝ B => p.val (f a)) hz

private lemma map_coordinate_pos {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) (z : _root_.stdSimplex ℝ A) (a : A) (ha : 0 < z.val a) :
    0 < (_root_.stdSimplex.map f z).val (f a) := by
  classical
  rw [map_coordinate]
  exact ha.trans_le (single_le_sum (fun i _ => z.property.1 i) (by simp))

private abbrev geoBoundary (a : SimplexCategory) : Set (geoSimplex a) :=
  {z | ∃ i, z.val i = 0}

private noncomputable def boundaryToSimplex (n : ℕ) :
    C(|(SSet.boundary.{u} n : SSet)|, geoSimplex ⦋n⦌) :=
  ⟨_, (SimplexCategory.toTopHomeo ⦋n⦌).continuous.comp
    (SSet.toTop.map (SSet.boundary.{u} n).ι).hom.continuous⟩

private lemma plot_stdSimplex {a b : SimplexCategory} (f : a ⟶ b) (z : geoSimplex a) :
    b.toTopHomeo (plot (SSet.stdSimplex.objEquiv.symm f) z : |SSet.stdSimplex.{u}.obj b|) =
      _root_.stdSimplex.map f z := by
  have h : SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm f :
      (SSet.stdSimplex.{u}.obj b).obj (op a)) = SSet.stdSimplex.map f := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_map]
  unfold plot
  simp only [h, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  change b.toTopHomeo (SSet.toTop.map (SSet.stdSimplex.map f) (a.toTopHomeo.symm z)) = _
  exact (SimplexCategory.toTopHomeo_naturality_apply f (a.toTopHomeo.symm z)).trans
    (congrArg (_root_.stdSimplex.map f) (a.toTopHomeo.apply_symm_apply z))

private lemma boundaryToSimplex_plot {n : ℕ} {a : SimplexCategory}
    (s : (SSet.boundary.{u} n : SSet).obj (op a)) (z : geoSimplex a) :
    boundaryToSimplex n (plot s z) = _root_.stdSimplex.map (SSet.stdSimplex.objEquiv s.val) z := by
  change (SimplexCategory.toTopHomeo ⦋n⦌)
    (SSet.toTop.map (SSet.boundary.{u} n).ι (plot s z)) = _
  rw [← plot_natural]
  exact (plot_stdSimplex (SSet.stdSimplex.objEquiv s.val) z)

private lemma boundaryToSimplex_mem {n : ℕ} (x : |(SSet.boundary.{u} n : SSet)|) :
    boundaryToSimplex n x ∈ geoBoundary ⦋n⦌ := by
  classical
  obtain ⟨a,s,z,rfl⟩ := plot_surj _ x
  rw [boundaryToSimplex_plot]
  obtain ⟨b,hb⟩ : ∃ b, ∀ j, (SSet.stdSimplex.objEquiv s.val).toOrderHom j ≠ b := by
    have hs := s.property
    change ¬ Function.Surjective (SSet.stdSimplex.objEquiv s.val).toOrderHom at hs
    simpa only [Function.Surjective, not_forall, not_exists] using hs
  refine ⟨b, ?_⟩
  rw [map_coordinate]
  exact sum_eq_zero (fun j hj => (hb j (mem_filter.mp hj).2).elim)

private def supportMap {a : SimplexCategory} {d : ℕ} {w : geoSimplex a}
    (g : Fin (d + 1) ≃o weightSupport w) : ⦋d⦌ ⟶ a :=
  SimplexCategory.Hom.mk ⟨Subtype.val ∘ g, fun _ _ h => g.monotone h⟩

private def boundaryChart {n d : ℕ} (f : ⦋d⦌ ⟶ ⦋n⦌)
    (hf : ¬ Function.Surjective f.toOrderHom) :
    (SSet.boundary.{u} n : SSet).obj (op ⦋d⦌) :=
  ⟨SSet.stdSimplex.objEquiv.symm f, by
    change ¬ Function.Surjective (SSet.stdSimplex.objEquiv.{u}
      (SSet.stdSimplex.objEquiv.{u}.symm f)).toOrderHom
    rw [Equiv.apply_symm_apply]
    exact hf⟩

private lemma boundaryPlot_canonical {n d : ℕ} {w : geoSimplex ⦋n⦌}
    (f : ⦋d⦌ ⟶ ⦋n⦌) (hf : ¬ Function.Surjective f.toOrderHom)
    (z : geoSimplex ⦋d⦌) (hz : _root_.stdSimplex.map f z = w)
    {k : ℕ} (g : Fin (k + 1) ≃o weightSupport w) (v : geoSimplex ⦋k⦌)
    (hv : _root_.stdSimplex.map (supportMap g) v = w)
    (hg : ¬ Function.Surjective (supportMap g).toOrderHom) :
    plot (boundaryChart.{u} f hf) z = plot (boundaryChart.{u} (supportMap g) hg) v := by
  obtain ⟨e, h, z', hz'pos, hz'⟩ := supportSimplex z
  change _root_.stdSimplex.map (supportMap h) z' = z at hz'
  let f' : ⦋e⦌ ⟶ ⦋n⦌ := supportMap h ≫ f
  have hf' (i : Fin (e + 1)) : 0 < w.val (f'.toOrderHom i) := by
    rw [← hz, ← hz', _root_.stdSimplex.map_comp_apply]
    exact map_coordinate_pos f'.toOrderHom z' i (hz'pos i)
  let j : ⦋e⦌ ⟶ ⦋k⦌ := SimplexCategory.Hom.mk
    ⟨fun i => g.symm ⟨f'.toOrderHom i, hf' i⟩,
      fun i i' hi => g.symm.monotone (f'.toOrderHom.monotone hi)⟩
  have hj : j ≫ supportMap g = f' := by
    apply SimplexCategory.Hom.ext
    apply DFunLike.ext
    intro i
    exact congrArg Subtype.val (g.apply_symm_apply ⟨f'.toOrderHom i, hf' i⟩)
  have hv' : _root_.stdSimplex.map j z' = v := by
    apply map_simplex_injective (f := (supportMap g).toOrderHom)
      (fun x y hxy => g.injective (Subtype.ext hxy))
    change _root_.stdSimplex.map (supportMap g) (_root_.stdSimplex.map j z') =
      _root_.stdSimplex.map (supportMap g) v
    rw [hv, _root_.stdSimplex.map_comp_apply]
    change _root_.stdSimplex.map (j ≫ supportMap g) z' = _
    rw [hj]
    change _root_.stdSimplex.map (supportMap h ≫ f) z' = _
    exact (_root_.stdSimplex.map_comp_apply (supportMap h).toOrderHom f.toOrderHom z').symm.trans
      (by
        change _root_.stdSimplex.map (supportMap h).toOrderHom z' = z at hz'
        rw [hz']
        exact hz)
  have he : (SSet.boundary.{u} n : SSet).map (supportMap h).op (boundaryChart f hf) =
      (SSet.boundary.{u} n : SSet).map j.op (boundaryChart (supportMap g) hg) := by
    apply Subtype.ext
    change SSet.stdSimplex.objEquiv.symm (supportMap h ≫ f) =
      SSet.stdSimplex.objEquiv.symm (j ≫ supportMap g)
    rw [hj]
  calc
    _ = plot ((SSet.boundary.{u} n : SSet).map (supportMap h).op (boundaryChart f hf)) z' :=
      (congrArg (plot (boundaryChart f hf)) hz'.symm).trans
        (plot_map (supportMap h) (boundaryChart f hf) z').symm
    _ = plot ((SSet.boundary.{u} n : SSet).map j.op (boundaryChart (supportMap g) hg)) z' :=
      congrArg (fun s => plot s z') he
    _ = _ := (plot_map j (boundaryChart (supportMap g) hg) z').trans (congrArg _ hv')

private def boundaryGeomMap (n : ℕ) :
    C(|(SSet.boundary.{u} n : SSet)|, geoBoundary ⦋n⦌) :=
  ⟨fun x => ⟨boundaryToSimplex n x, boundaryToSimplex_mem x⟩,
    (boundaryToSimplex n).continuous.subtype_mk _⟩

private lemma boundaryGeom_bijective (n : ℕ) : Function.Bijective (boundaryGeomMap.{u} n) := by
  have lift (w : geoBoundary ⦋n⦌) :
      ∃ x, boundaryGeomMap n x = w ∧ ∀ y, boundaryGeomMap n y = w → y = x := by
    obtain ⟨k,g,v,_,hv⟩ := supportSimplex w.val
    change _root_.stdSimplex.map (supportMap g) v = w.val at hv
    have hg : ¬ Function.Surjective (supportMap g).toOrderHom := by
      obtain ⟨i,hi⟩ := w.property
      intro h
      obtain ⟨j,hj⟩ := h i
      have hpos := (g j).property
      have h' : (g j).val = i := hj
      rw [h', hi] at hpos
      exact (lt_irrefl 0) hpos
    refine ⟨plot (boundaryChart (supportMap g) hg) v, ?_, ?_⟩
    · apply Subtype.ext
      change boundaryToSimplex n (plot (boundaryChart (supportMap g) hg) v) = _
      rw [boundaryToSimplex_plot]
      simpa only [boundaryChart, Equiv.apply_symm_apply] using hv
    · intro y hy
      obtain ⟨⟨d⟩,s,z,rfl⟩ := plot_surj _ y
      let f := SSet.stdSimplex.objEquiv s.val
      have hf : ¬ Function.Surjective f.toOrderHom := s.property
      have hz := congrArg Subtype.val hy
      change boundaryToSimplex n (plot s z) = w.val at hz
      rw [boundaryToSimplex_plot] at hz
      have hs : s = boundaryChart f hf := Subtype.ext (Equiv.symm_apply_apply _ _).symm
      rw [hs]
      exact boundaryPlot_canonical f hf z hz g v hv hg
  exact ⟨fun x y h => by
    obtain ⟨z, _, hz⟩ := lift (boundaryGeomMap n y)
    exact (hz x h).trans (hz y rfl).symm,
    fun w => let ⟨x,hx,_⟩ := lift w; ⟨x,hx⟩⟩

private def boundaryHomeo (n : ℕ) : |(SSet.boundary.{u} n : SSet)| ≃ₜ geoBoundary ⦋n⦌ := by
  letI := realizationCompact (SSet.boundary.{u} n : SSet)
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (boundaryGeomMap.{u} n) (boundaryGeom_bijective n))
    (boundaryGeomMap n).continuous

section SimplexCylinder

variable {n : ℕ}

private abbrev coeff (n : ℕ) : ℝ := (n : ℝ) + 1

private lemma coeff_pos (n : ℕ) : 0 < coeff n := by positivity

private def simplexRadius (z : geoSimplex ⦋n⦌) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => 1 - coeff n * z.val i)

private lemma continuous_simplexRadius : Continuous (simplexRadius (n := n)) := by
  apply Continuous.finset_sup'_apply
  intro i hi
  exact continuous_const.sub (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))

private lemma le_simplexRadius (z : geoSimplex ⦋n⦌) (i : Fin (n + 1)) :
    1 - coeff n * z.val i ≤ simplexRadius z :=
  Finset.le_sup' (fun j => 1 - coeff n * z.val j) (Finset.mem_univ i)

private lemma simplexRadius_le_one (z : geoSimplex ⦋n⦌) : simplexRadius z ≤ 1 := by
  apply Finset.sup'_le
  intro i hi
  exact sub_le_self _ (mul_nonneg (coeff_pos n).le (z.property.1 i))

private lemma simplexRadius_eq_one (z : geoSimplex ⦋n⦌) (hz : z ∈ geoBoundary ⦋n⦌) :
    simplexRadius z = 1 := by
  obtain ⟨i,hi⟩ := hz
  have h := le_simplexRadius z i
  rw [hi, mul_zero, sub_zero] at h
  exact le_antisymm (simplexRadius_le_one z) h

private abbrev simplexDen (p : I × geoSimplex ⦋n⦌) : ℝ :=
  max (1 - (p.1 : ℝ) / 2) (simplexRadius p.2)

private lemma continuous_simplexDen : Continuous (simplexDen (n := n)) := by
  exact Continuous.max (by fun_prop) (continuous_simplexRadius.comp continuous_snd)

private lemma simplexDen_pos (p : I × geoSimplex ⦋n⦌) : 0 < simplexDen p :=
  lt_of_lt_of_le (show 0 < 1 - (p.1 : ℝ) / 2 by linarith [p.1.2.2]) (le_max_left _ _)

private def simplexRetractTime (p : I × geoSimplex ⦋n⦌) : I :=
  ⟨2 - (2 - (p.1 : ℝ)) / simplexDen p, by
    constructor
    · apply sub_nonneg.mpr
      apply (div_le_iff₀ (simplexDen_pos p)).2
      have h : 1 - (p.1 : ℝ) / 2 ≤ simplexDen p := le_max_left _ _
      linarith
    · have hden : simplexDen p ≤ 1 :=
        max_le (by linarith [p.1.2.1]) (simplexRadius_le_one p.2)
      have h := (le_div_iff₀ (simplexDen_pos p)).2
        (show (2 - (p.1 : ℝ)) * simplexDen p ≤ 2 - (p.1 : ℝ) from by
          linarith only [mul_le_mul_of_nonneg_left hden
            (show 0 ≤ 2 - (p.1 : ℝ) by linarith [p.1.2.2])])
      linarith [p.1.2.2]⟩

private def simplexRetractPoint (p : I × geoSimplex ⦋n⦌) : geoSimplex ⦋n⦌ :=
  ⟨fun i => (p.2.val i + (simplexDen p - 1) / coeff n) / simplexDen p, by
    constructor
    · intro i
      apply div_nonneg _ (simplexDen_pos p).le
      have h := (le_simplexRadius p.2 i).trans (le_max_right (1 - (p.1 : ℝ) / 2) _)
      have h' : -p.2.val i ≤ (simplexDen p - 1) / coeff n :=
        (le_div_iff₀ (coeff_pos n)).mpr (by linarith only [h])
      linarith
    · rw [← sum_div, sum_add_distrib, show (∑ i, p.2.val i) = 1 from p.2.property.2]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      change (1 + coeff n * ((simplexDen p - 1) / coeff n)) / simplexDen p = 1
      field_simp [(coeff_pos n).ne', (simplexDen_pos p).ne']
      ring⟩

private def simplexRetract : C(I × geoSimplex ⦋n⦌, I × geoSimplex ⦋n⦌) where
  toFun p := (simplexRetractTime p, simplexRetractPoint p)
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_const.sub ((continuous_const.sub (by fun_prop)).div
        continuous_simplexDen (fun p => (simplexDen_pos p).ne'))
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      exact ((((continuous_apply i).comp continuous_subtype_val).comp continuous_snd).add
        ((continuous_simplexDen.sub continuous_const).div_const _)).div continuous_simplexDen
          (fun p => (simplexDen_pos p).ne')

private lemma simplexRetract_eq (p : I × geoSimplex ⦋n⦌) (h : simplexDen p = 1) :
    simplexRetract p = p := by
  apply Prod.ext
  · apply Subtype.ext
    change 2 - (2 - (p.1 : ℝ)) / simplexDen p = (p.1 : ℝ)
    rw [h, div_one]
    ring
  · apply Subtype.ext
    funext i
    change (p.2.val i + (simplexDen p - 1) / coeff n) / simplexDen p = p.2.val i
    rw [h, sub_self, zero_div, add_zero, div_one]

private lemma simplexRetract_zero (z : geoSimplex ⦋n⦌) : simplexRetract (0,z) = (0,z) := by
  apply simplexRetract_eq
  simpa [simplexDen] using max_eq_left (simplexRadius_le_one z)

private lemma simplexRetract_boundary (t : I) (z : geoSimplex ⦋n⦌) (hz : z ∈ geoBoundary ⦋n⦌) :
    simplexRetract (t,z) = (t,z) := by
  apply simplexRetract_eq
  rw [simplexDen, simplexRadius_eq_one z hz]
  exact max_eq_right (by linarith [t.2.1])

private lemma simplexRetract_time_zero (p : I × geoSimplex ⦋n⦌)
    (h : simplexRadius p.2 ≤ 1 - (p.1 : ℝ) / 2) : (simplexRetract p).1 = 0 := by
  apply Subtype.ext
  change 2 - (2 - (p.1 : ℝ)) / simplexDen p = 0
  rw [simplexDen, max_eq_left h]
  have hne : 1 - (p.1 : ℝ) / 2 ≠ 0 := by linarith [p.1.2.2]
  have hq : (2 - (p.1 : ℝ)) / (1 - (p.1 : ℝ) / 2) = 2 :=
    (div_eq_iff hne).2 (by ring)
  rw [hq, sub_self]

private lemma simplexRetract_point_boundary (p : I × geoSimplex ⦋n⦌)
    (h : 1 - (p.1 : ℝ) / 2 ≤ simplexRadius p.2) :
    (simplexRetract p).2 ∈ geoBoundary ⦋n⦌ := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (H := Finset.univ_nonempty)
    (fun i => 1 - coeff n * p.2.val i)
  have hd : simplexDen p = 1 - coeff n * p.2.val i := (max_eq_right h).trans hi
  refine ⟨i, ?_⟩
  change (p.2.val i + (simplexDen p - 1) / coeff n) / simplexDen p = 0
  apply div_eq_zero_iff.mpr
  left
  rw [hd]
  field_simp [(coeff_pos n).ne']
  ring

private def extendSimplexCylinder {T : Type u} [TopologicalSpace T]
    (f : C(geoSimplex ⦋n⦌, T)) (H : C(I × geoBoundary ⦋n⦌, T))
    (h₀ : ∀ z : geoBoundary ⦋n⦌, H (0,z) = f z.val) : C(I × geoSimplex ⦋n⦌, T) where
  toFun p := if h : simplexRadius p.2 ≤ 1 - (p.1 : ℝ) / 2 then
    f (simplexRetract p).2 else
    H ((simplexRetract p).1, ⟨(simplexRetract p).2, simplexRetract_point_boundary p (le_of_not_ge h)⟩)
  continuous_toFun := by
    let A : Set (I × geoSimplex ⦋n⦌) := {p | simplexRadius p.2 ≤ 1 - (p.1 : ℝ) / 2}
    let B : Set (I × geoSimplex ⦋n⦌) := {p | 1 - (p.1 : ℝ) / 2 ≤ simplexRadius p.2}
    have hA : IsClosed A := isClosed_le (continuous_simplexRadius.comp continuous_snd) (by fun_prop)
    have hB : IsClosed B := isClosed_le (by fun_prop) (continuous_simplexRadius.comp continuous_snd)
    have hAB : A ∪ B = Set.univ := Set.eq_univ_of_forall (fun p => by
      change simplexRadius p.2 ≤ 1 - (p.1 : ℝ) / 2 ∨ 1 - (p.1 : ℝ) / 2 ≤ simplexRadius p.2
      exact le_total _ _)
    rw [← continuousOn_univ, ← hAB]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · apply (f.continuous.comp (continuous_snd.comp simplexRetract.continuous)).continuousOn.congr
      intro p hp
      exact dif_pos hp
    · rw [continuousOn_iff_continuous_restrict]
      let g : B → T := fun p => H ((simplexRetract p.val).1,
        ⟨(simplexRetract p.val).2, simplexRetract_point_boundary p.val p.property⟩)
      have hg : Continuous g := H.continuous.comp
        ((continuous_fst.comp (simplexRetract.continuous.comp continuous_subtype_val)).prodMk
          ((continuous_snd.comp (simplexRetract.continuous.comp continuous_subtype_val)).subtype_mk _))
      refine hg.congr ?_
      intro p
      symm
      change (if h : simplexRadius p.val.2 ≤ 1 - (p.val.1 : ℝ) / 2 then
        f (simplexRetract p.val).2 else
          H ((simplexRetract p.val).1, ⟨(simplexRetract p.val).2, _⟩)) = g p
      split_ifs with h
      · change f (simplexRetract p.val).2 = H ((simplexRetract p.val).1, _)
        rw [simplexRetract_time_zero p.val h, h₀]
      · rfl

private lemma extendSimplexCylinder_zero {T : Type u} [TopologicalSpace T]
    (f : C(geoSimplex ⦋n⦌, T)) (H : C(I × geoBoundary ⦋n⦌, T))
    (h₀ : ∀ z : geoBoundary ⦋n⦌, H (0,z) = f z.val) (z : geoSimplex ⦋n⦌) :
    extendSimplexCylinder f H h₀ (0,z) = f z := by
  have h : simplexRadius z ≤ 1 - ((0 : I) : ℝ) / 2 := by simpa using simplexRadius_le_one z
  change (if h : simplexRadius z ≤ 1 - ((0 : I) : ℝ) / 2 then f (simplexRetract (0,z)).2 else
    H ((simplexRetract (0,z)).1, ⟨(simplexRetract (0,z)).2, _⟩)) = f z
  rw [dif_pos h, simplexRetract_zero]

private lemma extendSimplexCylinder_boundary {T : Type u} [TopologicalSpace T]
    (f : C(geoSimplex ⦋n⦌, T)) (H : C(I × geoBoundary ⦋n⦌, T))
    (h₀ : ∀ z : geoBoundary ⦋n⦌, H (0,z) = f z.val) (t : I) (z : geoBoundary ⦋n⦌) :
    extendSimplexCylinder f H h₀ (t,z.val) = H (t,z) := by
  change (if h : simplexRadius z.val ≤ 1 - (t : ℝ) / 2 then
    f (simplexRetract (t,z.val)).2 else
    H ((simplexRetract (t,z.val)).1, ⟨(simplexRetract (t,z.val)).2, _⟩)) = _
  split_ifs with h
  · rw [simplexRetract_boundary _ _ z.property]
    rw [simplexRadius_eq_one _ z.property] at h
    have ht : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith [t.2.1])
    rw [ht, h₀]
  · have hr := simplexRetract_boundary t z.val z.property
    have ht : (simplexRetract (t,z.val)).1 = t := congrArg Prod.fst hr
    have hz : (simplexRetract (t,z.val)).2 = z.val := congrArg Prod.snd hr
    exact congrArg H (Prod.ext ht (Subtype.ext hz))

end SimplexCylinder

open HomotopicalAlgebra MorphismProperty

private def evalZero (T : TopCat.{u}) : TopCat.of C(I,T) ⟶ T :=
  TopCat.ofHom ⟨fun p => p 0, continuous_eval_const 0⟩

private lemma boundary_lifting (n : ℕ) (T : TopCat.{u}) :
    HasLiftingProperty (SSet.toTop.map (SSet.boundary.{u} n).ι) (evalZero T) := by
  constructor
  intro h f sq
  let E := SimplexCategory.toTopHomeo (n := ⦋n⦌)
  let B := boundaryHomeo.{u} n
  change |(Δ[n] : SSet.{u})| ≃ₜ geoSimplex ⦋n⦌ at E
  have hB (x : |(SSet.boundary.{u} n : SSet)|) :
      (B x).val = E (SSet.toTop.map (SSet.boundary.{u} n).ι x) := rfl
  let H : C(I × geoBoundary ⦋n⦌, T) :=
    ⟨fun p => h (B.symm p.2) p.1,
      continuous_eval.comp
        ((h.hom.continuous.comp (B.symm.continuous.comp continuous_snd)).prodMk continuous_fst)⟩
  let F : C(geoSimplex ⦋n⦌, T) := f.hom.comp ⟨E.symm, E.symm.continuous⟩
  have h₀ (z : geoBoundary ⦋n⦌) : H (0,z) = F z.val := by
    have hz := congrArg Subtype.val (B.apply_symm_apply z)
    change E (SSet.toTop.map (SSet.boundary.{u} n).ι (B.symm z)) = z.val at hz
    have hsq := ConcreteCategory.congr_hom sq.w (B.symm z)
    change h (B.symm z) 0 = f (SSet.toTop.map (SSet.boundary.{u} n).ι (B.symm z)) at hsq
    change h (B.symm z) 0 = f (E.symm z.val)
    rw [hsq, ← hz, E.symm_apply_apply]
  let G := extendSimplexCylinder F H h₀
  let L : |(Δ[n] : SSet.{u})| ⟶ TopCat.of C(I,T) := TopCat.ofHom
    (ContinuousMap.curry ⟨fun p => G (p.2, E p.1),
      G.continuous.comp (continuous_snd.prodMk (E.continuous.comp continuous_fst))⟩)
  refine CommSq.HasLift.mk' ⟨L, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro x
    ext t : 1
    change G (t, E (SSet.toTop.map (SSet.boundary.{u} n).ι x)) = h x t
    rw [← hB, extendSimplexCylinder_boundary]
    change h (B.symm (B x)) t = _
    rw [B.symm_apply_apply]
  · apply ConcreteCategory.hom_ext
    intro y
    change G (0, E y) = f y
    rw [extendSimplexCylinder_zero]
    change f (E.symm (E y)) = _
    rw [E.symm_apply_apply]

private lemma realization_lifting {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] (T : TopCat.{u}) :
    HasLiftingProperty (SSet.toTop.map i) (evalZero T) := by
  let P : MorphismProperty TopCat.{u} :=
    MorphismProperty.ofHoms (fun _ : Unit => evalZero T)
  let W := P.llp
  let R := SSet.relativeCellComplexOfMono i
  let F := SSet.toTop.{u}
  have hW (d : ℕ) : W (F.map (SSet.boundary.{u} d).ι) := by
    intro U V p hp
    cases hp
    exact boundary_lifting d T
  let seq : (W.inverseImage F).TransfiniteCompositionOfShape ℕ i :=
    { toTransfiniteCompositionOfShape := R.toTransfiniteCompositionOfShape
      map_mem := fun d hd => by
        let A := R.attachCells d hd
        let F₁ := A.cofan₁
        let F₂ := A.cofan₂
        let η : (Discrete.functor (fun _ : A.ι => (∂Δ[d] : SSet.{u}))) ⟶
            (Discrete.functor (fun _ : A.ι => (Δ[d] : SSet.{u}))) :=
          Discrete.natTrans (fun _ => (SSet.boundary.{u} d).ι)
        change W (F.map _)
        apply of_isPushout (P := W) (F.map_isPushout A.isPushout)
        apply (colimitsOfShape_le (W := W) (J := Discrete A.ι))
        refine colimitsOfShape.mk' _ _ (F.mapCocone F₁) (F.mapCocone F₂)
          (isColimitOfPreserves F A.isColimit₁) (isColimitOfPreserves F A.isColimit₂)
          (Functor.whiskerRight η F) (fun j => hW d) (F.map A.m) ?_
        intro ⟨j⟩
        change F.map (F₁.inj j) ≫ F.map A.m =
          F.map (SSet.boundary.{u} d).ι ≫ F.map (F₂.inj j)
        rw [← F.map_comp, ← F.map_comp]
        exact congrArg F.map (A.hm j) }
  letI : PreservesWellOrderContinuousOfShape ℕ F := ⟨fun j _ => by
    dsimp [F]
    infer_instance⟩
  have hh : W (F.map i) :=
    transfiniteCompositionsOfShape_le (W := W) (J := ℕ) _ seq.map.mem
  exact hh (evalZero T) ⟨()⟩

private def realization_extend {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i]
    {T : Type u} [TopologicalSpace T]
    (f : C(|Y|,T)) (H : C(I × |X|,T))
    (h₀ : ∀ x, H (0,x) = f (SSet.toTop.map i x)) :
    {G : C(I × |Y|,T) // (∀ y, G (0,y) = f y) ∧
      ∀ t x, G (t, SSet.toTop.map i x) = H (t,x)} := by
  let h : |X| ⟶ TopCat.of C(I,T) := TopCat.ofHom (ContinuousMap.curry
    ⟨fun p => H (p.2,p.1), H.continuous.comp (continuous_snd.prodMk continuous_fst)⟩)
  let sq : CommSq h (SSet.toTop.map i) (evalZero (TopCat.of T)) (TopCat.ofHom f) :=
    ⟨ConcreteCategory.hom_ext _ _ h₀⟩
  letI := realization_lifting i (TopCat.of T)
  let G : C(I × |Y|,T) :=
    ⟨fun p => sq.lift p.2 p.1, continuous_eval.comp
      ((sq.lift.hom.continuous.comp continuous_snd).prodMk continuous_fst)⟩
  refine ⟨G, fun y => ?_, fun t x => ?_⟩
  · exact ConcreteCategory.congr_hom sq.fac_right y
  · exact congrArg (fun p : C(I,T) => p t) (ConcreteCategory.congr_hom sq.fac_left x)

end RealizedMonos

private def realizeCocone {X : SSet.{u}} {T : Type u} [TopologicalSpace T]
    (F : ∀ (a : SimplexCategory), X.obj (op a) → C(geoSimplex a, T))
    (hF : ∀ {a b : SimplexCategory} (f : a ⟶ b) (s : X.obj (op b)) (z : geoSimplex a),
      F a (X.map f.op s) z = F b s (_root_.stdSimplex.map f z)) :
    Cocone (Presheaf.functorToRepresentables X ⋙ SSet.toTop) where
  pt := TopCat.of T
  ι :=
    { app j := TopCat.ofHom ((F j.unop.1.unop j.unop.2).comp ⟨j.unop.1.unop.toTopHomeo, j.unop.1.unop.toTopHomeo.continuous⟩)
      naturality := by
        intro a b f
        apply ConcreteCategory.hom_ext
        intro z
        change F b.unop.1.unop b.unop.2 (b.unop.1.unop.toTopHomeo
          (SSet.toTop.map (SSet.stdSimplex.map f.unop.val.unop) z)) =
            F a.unop.1.unop a.unop.2 (a.unop.1.unop.toTopHomeo z)
        let g : a.unop.1.unop ⟶ b.unop.1.unop := f.unop.val.unop
        let w : geoSimplex a.unop.1.unop := a.unop.1.unop.toTopHomeo z
        exact (congrArg (F b.unop.1.unop b.unop.2)
          (SimplexCategory.toTopHomeo_naturality_apply g z)).trans
          ((hF g b.unop.2 w).symm.trans
            (congrArg (fun s => F a.unop.1.unop s w) f.unop.property)) }

private def realizeFamily {X : SSet.{u}} {T : Type u} [TopologicalSpace T]
    (F : ∀ (a : SimplexCategory), X.obj (op a) → C(geoSimplex a, T))
    (hF : ∀ {a b : SimplexCategory} (f : a ⟶ b) (s : X.obj (op b)) (z : geoSimplex a),
      F a (X.map f.op s) z = F b s (_root_.stdSimplex.map f z)) :
    C(|X|, T) :=
  ((isColimitOfPreserves SSet.toTop (Presheaf.colimitOfRepresentable X)).desc
    (realizeCocone F hF)).hom

private lemma realizeFamily_plot {X : SSet.{u}} {T : Type u} [TopologicalSpace T]
    (F : ∀ (a : SimplexCategory), X.obj (op a) → C(geoSimplex a, T))
    (hF : ∀ {a b : SimplexCategory} (f : a ⟶ b) (s : X.obj (op b)) (z : geoSimplex a),
      F a (X.map f.op s) z = F b s (_root_.stdSimplex.map f z))
    {a : SimplexCategory} (s : X.obj (op a)) (z : geoSimplex a) :
    realizeFamily F hF (plot s z) = F a s z := by
  let j : X.Elementsᵒᵖ := op ⟨op a, s⟩
  have h := ConcreteCategory.congr_hom ((isColimitOfPreserves SSet.toTop
    (Presheaf.colimitOfRepresentable X)).fac (realizeCocone F hF) j) (a.toTopHomeo.symm z)
  change realizeFamily F hF (plot s z) = F a s (a.toTopHomeo (a.toTopHomeo.symm z)) at h
  rw [Homeomorph.apply_symm_apply] at h
  exact h

private def simplexBlend {ι : Type*} [Fintype ι] (v w : _root_.stdSimplex ℝ ι)
    (t : I) : _root_.stdSimplex ℝ ι :=
  ⟨(1 - (t : ℝ)) • (v : ι → ℝ) + (t : ℝ) • (w : ι → ℝ),
    (convex_stdSimplex ℝ ι) v.2 w.2 (sub_nonneg.mpr t.2.2) t.2.1 (by ring)⟩

private lemma simplexBlend_zero {ι : Type*} [Fintype ι] (v w : _root_.stdSimplex ℝ ι) :
    simplexBlend v w 0 = v := by
  apply Subtype.ext
  simp [simplexBlend]
  rfl

private lemma simplexBlend_one {ι : Type*} [Fintype ι] (v w : _root_.stdSimplex ℝ ι) :
    simplexBlend v w 1 = w := by
  apply Subtype.ext
  simp [simplexBlend]
  rfl

private lemma simplexBlend_map {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ)
    (v w : _root_.stdSimplex ℝ ι) (t : I) :
    _root_.stdSimplex.map f (simplexBlend v w t) =
      simplexBlend (_root_.stdSimplex.map f v) (_root_.stdSimplex.map f w) t := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ f ((1 - (t : ℝ)) • (v : ι → ℝ) + (t : ℝ) •
    (w : ι → ℝ)) = _
  simp only [map_add, map_smul]
  rfl

private lemma continuous_simplexBlend {ι : Type*} [Fintype ι] {A : Type*}
    [TopologicalSpace A] {v w : A → _root_.stdSimplex ℝ ι} {t : A → I}
    (hv : Continuous v) (hw : Continuous w) (ht : Continuous t) :
    Continuous (fun a => simplexBlend (v a) (w a) (t a)) := by
  apply Continuous.subtype_mk
  change Continuous (fun a => (1 - (t a : ℝ)) • (v a : ι → ℝ) + (t a : ℝ) • (w a : ι → ℝ))
  fun_prop

private def barBlend {K : SSet.{u}} {n : ℕ} {a : SimplexCategory}
    (c : (diagonal (bar K n)).obj (op a)) (z : geoSimplex a) (t : I) :
    geoSimplex (shape ((barChain (K := K) (n := n) (a := op a) c).obj 0).left) :=
  let d := barChain (K := K) (n := n) (a := op a) c
  simplexBlend (_root_.stdSimplex.map (firstVertexMap (projectChain d)) z)
    (_root_.stdSimplex.map (d.obj 0).hom.unop z) t

private def barPlot {K : SSet.{u}} {n : ℕ} (a : SimplexCategory)
    (c : (diagonal (bar K n)).obj (op a)) : C(geoSimplex a, C(I, |K|)) :=
  let d := barChain (K := K) (n := n) (a := op a) c
  ContinuousMap.curry
    ⟨fun p => plot (X := K) (a := shape (d.obj 0).left) (d.obj 0).left.2 (barBlend c p.1 p.2), by
      apply (plot (X := K) (a := shape (d.obj 0).left) (d.obj 0).left.2).continuous.comp
      apply continuous_simplexBlend
      · exact (_root_.stdSimplex.continuous_map _).comp continuous_fst
      · exact (_root_.stdSimplex.continuous_map _).comp continuous_fst
      · exact continuous_snd⟩

private lemma plot_simplexBlend_natural {X : SSet.{u}} {a b c d : SimplexCategory}
    (f : a ⟶ b) (g : c ⟶ d) (p q : a ⟶ c) (r s : b ⟶ d)
    (x : X.obj (op d)) (y : X.obj (op c)) (z : geoSimplex a) (t : I)
    (hy : X.map g.op x = y) (hp : p ≫ g = f ≫ r) (hq : q ≫ g = f ≫ s) :
    plot (X := X) (a := c) y (simplexBlend (_root_.stdSimplex.map p z)
      (_root_.stdSimplex.map q z) t) = plot (X := X) (a := d) x
      (simplexBlend (_root_.stdSimplex.map r (_root_.stdSimplex.map f z))
        (_root_.stdSimplex.map s (_root_.stdSimplex.map f z)) t) := by
  subst y
  rw [plot_map (X := X), simplexBlend_map]
  have h (v : a ⟶ c) (w : b ⟶ d) (hvw : v ≫ g = f ≫ w) :
      _root_.stdSimplex.map g (_root_.stdSimplex.map v z) =
        _root_.stdSimplex.map w (_root_.stdSimplex.map f z) := by
    rw [_root_.stdSimplex.map_comp_apply, _root_.stdSimplex.map_comp_apply]
    have he : (fun i => g.toOrderHom (v.toOrderHom i)) =
        (fun i => w.toOrderHom (f.toOrderHom i)) := by
      funext i
      exact DFunLike.congr_fun (congrArg SimplexCategory.Hom.toOrderHom hvw) i
    exact congrArg (fun k => _root_.stdSimplex.map k z) he
  rw [h p r hp, h q s hq]

private lemma barPlot_natural {K : SSet.{u}} {n : ℕ} {a b : SimplexCategory}
    (f : a ⟶ b) (c : (diagonal (bar K n)).obj (op b)) (z : geoSimplex a) :
    barPlot a ((diagonal (bar K n)).map f.op c) z = barPlot b c (_root_.stdSimplex.map f z) := by
  let e : ComposableArrows (BarCat K n (op b)) b.len := c
  let d : ComposableArrows (BarCat K n (op a)) a.len :=
    (e.whiskerLeft (SimplexCategory.toCat.map f).toFunctor) ⋙
      CostructuredArrow.map (S := shapeFunctor K n) f.op
  let g := (e.map (homOfLE (Fin.zero_le (f.toOrderHom 0)))).left
  have hg : K.map (backward g).op (e.obj 0).left.2 = (d.obj 0).left.2 := g.property
  have h₀ : firstVertexMap (projectChain d) ≫ backward g = f ≫ firstVertexMap (projectChain e) := by
    apply SimplexCategory.Hom.ext
    apply DFunLike.ext
    intro i
    change (backward g).toOrderHom
      ((backward (e.map (homOfLE (f.toOrderHom.monotone (Fin.zero_le i)))).left).toOrderHom 0) =
      (backward (e.map (homOfLE (Fin.zero_le (f.toOrderHom i)))).left).toOrderHom 0
    rw [← homOfLE_comp (Fin.zero_le (f.toOrderHom 0))
      (f.toOrderHom.monotone (Fin.zero_le i)), e.map_comp]
    rfl
  have h₁ : (d.obj 0).hom.unop ≫ backward g = f ≫ (e.obj 0).hom.unop := by
    have h := congrArg Quiver.Hom.unop
      (CostructuredArrow.w (e.map (homOfLE (Fin.zero_le (f.toOrderHom 0)))))
    change (e.obj (f.toOrderHom 0)).hom.unop ≫ backward g = (e.obj 0).hom.unop at h
    change (f ≫ (e.obj (f.toOrderHom 0)).hom.unop) ≫ backward g = _
    exact (Category.assoc f (e.obj (f.toOrderHom 0)).hom.unop (backward g)).trans
      (congrArg (fun k : b ⟶ shape (e.obj 0).left => f ≫ k) h)
  ext t
  change plot (X := K) (a := shape (d.obj 0).left) (d.obj 0).left.2
    (simplexBlend (_root_.stdSimplex.map (firstVertexMap (projectChain d)) z)
      (_root_.stdSimplex.map (d.obj 0).hom.unop z) t) =
    plot (X := K) (a := shape (e.obj 0).left) (e.obj 0).left.2
      (simplexBlend (_root_.stdSimplex.map (firstVertexMap (projectChain e))
        (_root_.stdSimplex.map f z)) (_root_.stdSimplex.map (e.obj 0).hom.unop
        (_root_.stdSimplex.map f z)) t)
  exact plot_simplexBlend_natural (X := K) f (backward g)
    (firstVertexMap (projectChain d)) (d.obj 0).hom.unop
    (firstVertexMap (projectChain e)) (e.obj 0).hom.unop
    (e.obj 0).left.2 (d.obj 0).left.2 z t hg h₀ h₁

private def compareBarTopHomotopy (K : SSet.{u}) (n : ℕ) :
    (SSet.toTop.map (pr K n ≫ comparison K n)).hom.Homotopy (SSet.toTop.map (aug K n)).hom where
  toContinuousMap := (realizeFamily (barPlot (K := K) (n := n))
    (fun f c z => barPlot_natural f c z)).uncurry.comp ⟨Prod.swap, continuous_swap⟩
  map_zero_left p := by
    obtain ⟨a, c, z, rfl⟩ := plot_surj _ p
    change realizeFamily _ (fun f c z => barPlot_natural f c z) (plot c z) 0 = _
    rw [realizeFamily_plot, ← plot_natural]
    let d := barChain (K := K) (n := n) (a := op a) c
    change plot (X := K) (a := shape (d.obj 0).left) (d.obj 0).left.2
      (simplexBlend (_root_.stdSimplex.map (firstVertexMap (projectChain d)) z)
        (_root_.stdSimplex.map (d.obj 0).hom.unop z) 0) =
      plot (K.map (firstVertexMap (projectChain d)).op (d.obj 0).left.2) z
    rw [simplexBlend_zero]
    exact (plot_map (X := K) (firstVertexMap (projectChain d)) (d.obj 0).left.2 z).symm
  map_one_left p := by
    obtain ⟨a, c, z, rfl⟩ := plot_surj _ p
    change realizeFamily _ (fun f c z => barPlot_natural f c z) (plot c z) 1 = _
    rw [realizeFamily_plot, ← plot_natural]
    let d := barChain (K := K) (n := n) (a := op a) c
    change plot (X := K) (a := shape (d.obj 0).left) (d.obj 0).left.2
      (simplexBlend (_root_.stdSimplex.map (firstVertexMap (projectChain d)) z)
        (_root_.stdSimplex.map (d.obj 0).hom.unop z) 1) =
      plot (K.map (d.obj 0).hom (d.obj 0).left.2) z
    rw [simplexBlend_one]
    exact (plot_map (X := K) (d.obj 0).hom.unop (d.obj 0).left.2 z).symm


private lemma vertexComponent_surjective (X : SSet.{u}) :
    Function.Surjective (vertexComponent X) := by
  intro p
  induction p with
  | mk y =>
    obtain ⟨a, s, z, rfl⟩ := simplex_jointly_surjective X y
    let f := SimplexCategory.const ⦋0⦌ a 0
    refine ⟨.mk (vertexAt s 0), ?_⟩
    rw [vertexComponent_mk, vertexReal_eq, ← SSet.yonedaEquiv_symm_naturality_left f s,
      Functor.map_comp]
    letI : PathConnectedSpace |SSet.stdSimplex.obj a| :=
      (SimplexCategory.toTopHomeo a).symm.surjective.pathConnectedSpace
        (SimplexCategory.toTopHomeo a).symm.continuous
    apply Quotient.sound
    exact ((PathConnectedSpace.joined
      (SSet.toTop.map (SSet.stdSimplex.map f) default) z).map
      (SSet.toTop.map (SSet.yonedaEquiv.symm s)).hom.continuous)

private def vertexObj (K : SSet.{u}) (n : ℕ) (x : K _⦋0⦌) :
    (restricted K n).Elements :=
  ⟨op ⟨⦋0⦌, Nat.zero_le _⟩, x⟩

private abbrev componentOfObj {K : SSet.{u}} {n : ℕ} (a : (restricted K n).Elements) :
    (homotopyColimit K n).π₀ :=
  SSet.π₀.mk (nerveEquiv.symm a)

private lemma componentOfObj_eq {K : SSet.{u}} {n : ℕ}
    {a b : (restricted K n).Elements} (f : a ⟶ b) :
    componentOfObj a = componentOfObj b :=
  SSet.π₀.sound (nerve.edgeMk f)

private def toVertexObj {K : SSet.{u}} {n : ℕ} (a : (restricted K n).Elements)
    (i : Fin ((shape a).len + 1)) :
    a ⟶ vertexObj K n (vertexAt (a := shape a) a.2 i) :=
  ⟨(show (vertexObj K n (vertexAt (a := shape a) a.2 i)).1.unop ⟶ a.1.unop from
    ⟨SimplexCategory.const ⦋0⦌ (shape a) i⟩).op, rfl⟩

private lemma degenerate_edge_ends {K : SSet.{u}} [K.HasDimensionLE 0] (s : K _⦋1⦌) :
    vertexAt s 0 = vertexAt s 1 := by
  have hs : s ∈ K.degenerate 1 := by
    rw [K.degenerate_eq_univ_of_hasDimensionLT 1 1]
    trivial
  rw [SSet.degenerate_eq_iUnion_range_σ] at hs
  obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hs
  change Fin 1 at i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  have h0 : K.σ (0 : Fin 1) ≫ K.δ (1 : Fin 2) = 𝟙 _ :=
    SimplicialObject.δ_comp_σ_succ (X := K) (i := (0 : Fin 1))
  have h1 : K.σ (0 : Fin 1) ≫ K.δ (0 : Fin 2) = 𝟙 _ :=
    SimplicialObject.δ_comp_σ_self (X := K) (i := (0 : Fin 1))
  unfold vertexAt
  rw [← SimplexCategory.δ_one_eq_const, ← SimplexCategory.δ_zero_eq_const]
  change K.δ 1 (K.σ (0 : Fin 1) y) = K.δ 0 (K.σ (0 : Fin 1) y)
  exact ConcreteCategory.congr_hom (h0.trans h1.symm) y

private lemma componentOfVertex_edge {K : SSet.{u}} {n : ℕ} [K.HasDimensionLE n]
    {x y : K _⦋0⦌} (e : K.Edge x y) :
    componentOfObj (vertexObj K n x) = componentOfObj (vertexObj K n y) := by
  have hx : vertexAt e.edge 0 = x := by
    unfold vertexAt
    rw [← SimplexCategory.δ_one_eq_const]
    exact e.src_eq
  have hy : vertexAt e.edge 1 = y := by
    unfold vertexAt
    rw [← SimplexCategory.δ_zero_eq_const]
    exact e.tgt_eq
  by_cases hn : 1 ≤ n
  · let a : (restricted K n).Elements := ⟨op ⟨⦋1⦌, hn⟩, e.edge⟩
    calc
      _ = componentOfObj (vertexObj K n (vertexAt e.edge 0)) := congrArg (fun z => componentOfObj (vertexObj K n z)) hx.symm
      _ = componentOfObj (vertexObj K n (vertexAt e.edge 1)) :=
        (componentOfObj_eq (toVertexObj a 0)).symm.trans (componentOfObj_eq (toVertexObj a 1))
      _ = _ := congrArg (fun z => componentOfObj (vertexObj K n z)) hy
  · have h : n = 0 := by omega
    subst n
    exact congrArg (fun z => componentOfObj (vertexObj K 0 z))
      (hx.symm.trans ((degenerate_edge_ends e.edge).trans hy))

private def comparisonComponentInv (K : SSet.{u}) (n : ℕ) [K.HasDimensionLE n] :
    K.π₀ → (homotopyColimit K n).π₀ :=
  SSet.π₀.lift (fun x => componentOfObj (vertexObj K n x))
    (fun _ _ e => componentOfVertex_edge e)

private lemma comparison_on_obj {K : SSet.{u}} {n : ℕ} (a : (restricted K n).Elements) :
    (comparison K n).app (op ⦋0⦌) (nerveEquiv.symm a) = vertexAt (a := shape a) a.2 0 := by
  change K.map (firstVertexMap ((nerveEquiv (C := (restricted K n).Elements)).symm a)).op
    a.2 = _
  have h : firstVertexMap ((nerveEquiv (C := (restricted K n).Elements)).symm a) =
      SimplexCategory.const ⦋0⦌ (shape a) 0 := by
    apply SimplexCategory.Hom.ext
    apply DFunLike.ext
    intro i
    change Fin 1 at i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [h]
  rfl

private lemma comparison_simplicial_components (K : SSet.{u}) (n : ℕ) [K.HasDimensionLE n] :
    Function.Bijective (SSet.mapπ₀ (comparison K n)) := by
  refine ⟨?_, ?_⟩
  · apply Function.LeftInverse.injective (g := comparisonComponentInv K n)
    intro p
    induction p with
    | mk c =>
      obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective c
      have hc := comparison_on_obj a
      change comparisonComponentInv K n
        (SSet.π₀.mk ((comparison K n).app (op ⦋0⦌) (nerveEquiv.symm a))) = _
      rw [hc]
      exact (componentOfObj_eq (toVertexObj a 0)).symm
  · apply Function.RightInverse.surjective (g := comparisonComponentInv K n)
    intro p
    induction p with
    | mk x =>
      change SSet.π₀.mk ((comparison K n).app (op ⦋0⦌)
        (nerveEquiv.symm (vertexObj K n x))) = _
      rw [comparison_on_obj]
      change SSet.π₀.mk (K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x) = _
      simp [SimplexCategory.const_eq_id]

private lemma comparison_components (K : SSet.{u}) (n : ℕ) [K.HasDimensionLE n] :
    Function.Bijective (pathComponentsMap (SSet.toTop.map (comparison K n)).hom) := by
  let f := comparison K n
  obtain ⟨hi, hs⟩ := comparison_simplicial_components K n
  refine ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨a, rfl⟩ := vertexComponent_surjective _ a
    obtain ⟨b, rfl⟩ := vertexComponent_surjective _ b
    rw [← vertexComponent_naturality f a, ← vertexComponent_naturality f b] at hab
    exact congrArg (vertexComponent _) (hi (vertexComponent_injective _ hab))
  · intro b
    obtain ⟨b, rfl⟩ := vertexComponent_surjective _ b
    obtain ⟨a, rfl⟩ := hs b
    exact ⟨_, (vertexComponent_naturality f a).symm⟩

private lemma realization_surjective {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : ∀ a, Function.Surjective (f.app a)) :
    Function.Surjective (SSet.toTop.map f) := by
  intro y
  obtain ⟨a, s, z, rfl⟩ := simplex_jointly_surjective Y y
  obtain ⟨t, rfl⟩ := hf _ s
  refine ⟨SSet.toTop.map (SSet.yonedaEquiv.symm t) z, ?_⟩
  have h : SSet.yonedaEquiv.symm (f.app (op a) t) = SSet.yonedaEquiv.symm t ≫ f :=
    (SSet.yonedaEquiv_symm_comp t f).symm
  rw [h, Functor.map_comp]
  rfl

private lemma realization_pr_surjective (K : SSet.{u}) (n : ℕ) :
    Function.Surjective (SSet.toTop.map (pr K n)) :=
  realization_surjective _ (pr_app_surjective K n)

private lemma homotopyGroupMap_comp {X Y Z : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z))
    (m : ℕ) (x : X) :
    homotopyGroupMap (g.comp f) m x =
      homotopyGroupMap g m (f x) ∘ homotopyGroupMap f m x := by
  funext p
  refine Quotient.inductionOn p ?_
  intro p
  rfl

private lemma homotopyGroupMap_of_surj {X Y Z : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z))
    (hf : Function.Surjective f)
    (h₁ : ∀ m x, Function.Bijective (homotopyGroupMap f (m+1) x))
    (h₂ : ∀ m x, Function.Bijective (homotopyGroupMap (g.comp f) (m+1) x)) :
    ∀ (m : ℕ) (y : Y), Function.Bijective (homotopyGroupMap g (m+1) y) := by
  intro m y
  obtain ⟨x, rfl⟩ := hf y
  have h := h₂ m x
  rw [homotopyGroupMap_comp] at h
  exact (Function.Bijective.of_comp_iff _ (h₁ m x)).mp h

section BasepointTransport

open scoped unitInterval Topology
open Set

-- Radial projection from the point above the center of the cube gives a
-- retraction of the cylinder onto its bottom and its sides.
section Radial

variable {N : Type*} [Fintype N] [Nonempty N]

private def cubeRadius (y : I^N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => abs (2 * (y i : ℝ) - 1))

private lemma continuous_cubeRadius : Continuous (cubeRadius (N := N)) := by
  apply Continuous.finset_sup'_apply
  intro i hi
  fun_prop

private lemma le_cubeRadius (y : I^N) (i : N) :
    abs (2 * (y i : ℝ) - 1) ≤ cubeRadius y :=
  Finset.le_sup' (fun j : N => abs (2 * (y j : ℝ) - 1)) (Finset.mem_univ i)

private lemma cubeRadius_le_one (y : I^N) : cubeRadius y ≤ 1 := by
  apply Finset.sup'_le
  intro i hi
  exact abs_le.mpr ⟨by linarith [(y i).2.1], by linarith [(y i).2.2]⟩

private lemma cubeRadius_eq_one (y : I^N) (hy : y ∈ Cube.boundary N) :
    cubeRadius y = 1 := by
  obtain ⟨i, hi⟩ := hy
  apply le_antisymm (cubeRadius_le_one y)
  have h := le_cubeRadius y i
  rcases hi with hi | hi
  · simpa [hi] using h
  · norm_num [hi] at h
    exact h

private def radialDen (p : I × (I^N)) : ℝ :=
  max (1 - (p.1 : ℝ) / 2) (cubeRadius p.2)

private lemma continuous_radialDen : Continuous (radialDen (N := N)) := by
  apply Continuous.max
  · fun_prop
  · exact continuous_cubeRadius.comp continuous_snd

private lemma radialDen_pos (p : I × (I^N)) : 0 < radialDen p := by
  exact lt_of_lt_of_le (show 0 < 1 - (p.1 : ℝ) / 2 by linarith [p.1.2.2]) (le_max_left _ _)

private lemma radialDen_le_one (p : I × (I^N)) : radialDen p ≤ 1 :=
  max_le (by linarith [p.1.2.1]) (cubeRadius_le_one p.2)

private def radialTime (p : I × (I^N)) : I :=
  ⟨2 - (2 - (p.1 : ℝ)) / radialDen p, by
    constructor
    · apply sub_nonneg.mpr
      apply (div_le_iff₀ (radialDen_pos p)).2
      have h : 1 - (p.1 : ℝ) / 2 ≤ radialDen p := le_max_left _ _
      linarith
    · have h := (le_div_iff₀ (radialDen_pos p)).2
        (show (2 - (p.1 : ℝ)) * radialDen p ≤ 2 - (p.1 : ℝ) from by
          nlinarith only [radialDen_le_one p, p.1.2.2,
            mul_nonneg (sub_nonneg.mpr (radialDen_le_one p))
              (show 0 ≤ 2 - (p.1 : ℝ) by linarith [p.1.2.2])])
      linarith [p.1.2.2]⟩

private def radialPoint (p : I × (I^N)) (i : N) : I :=
  ⟨((2 * (p.2 i : ℝ) - 1) / radialDen p + 1) / 2, by
    have hb : abs (2 * (p.2 i : ℝ) - 1) ≤ radialDen p :=
      (le_cubeRadius p.2 i).trans (le_max_right _ _)
    obtain ⟨hl, hr⟩ := abs_le.mp hb
    have hl' : -1 ≤ (2 * (p.2 i : ℝ) - 1) / radialDen p :=
      (le_div_iff₀ (radialDen_pos p)).2 (by linarith)
    have hr' : (2 * (p.2 i : ℝ) - 1) / radialDen p ≤ 1 :=
      (div_le_iff₀ (radialDen_pos p)).2 (by simpa using hr)
    exact ⟨by linarith, by linarith⟩⟩

private def radial : C(I × (I^N), I × (I^N)) where
  toFun p := (radialTime p, radialPoint p)
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_const.sub ((continuous_const.sub (by fun_prop)).div
        continuous_radialDen (fun p => (radialDen_pos p).ne'))
    · apply continuous_pi
      intro i
      apply Continuous.subtype_mk
      exact ((((continuous_const.mul (by fun_prop)).sub continuous_const).div
        continuous_radialDen (fun p => (radialDen_pos p).ne')).add continuous_const).div_const 2

private lemma radial_eq_self (p : I × (I^N)) (h : radialDen p = 1) : radial p = p := by
  apply Prod.ext
  · apply Subtype.ext
    change 2 - (2 - (p.1 : ℝ)) / radialDen p = (p.1 : ℝ)
    rw [h, div_one]
    ring
  · funext i
    apply Subtype.ext
    change ((2 * (p.2 i : ℝ) - 1) / radialDen p + 1) / 2 = (p.2 i : ℝ)
    rw [h, div_one]
    ring

private lemma radial_zero (y : I^N) : radial (0, y) = (0, y) := by
  apply radial_eq_self
  simpa [radialDen] using max_eq_left (cubeRadius_le_one y)

private lemma radial_boundary (t : I) (y : I^N) (hy : y ∈ Cube.boundary N) :
    radial (t, y) = (t, y) := by
  apply radial_eq_self
  rw [radialDen, cubeRadius_eq_one y hy]
  exact max_eq_right (by linarith [t.2.1])

private lemma radial_time_zero (p : I × (I^N)) (h : cubeRadius p.2 ≤ 1 - (p.1 : ℝ) / 2) :
    (radial p).1 = 0 := by
  apply Subtype.ext
  change 2 - (2 - (p.1 : ℝ)) / radialDen p = 0
  rw [radialDen, max_eq_left h]
  have hne : 1 - (p.1 : ℝ) / 2 ≠ 0 := by
    linarith [p.1.2.2]
  have he : (2 - (p.1 : ℝ)) / (1 - (p.1 : ℝ) / 2) = 2 := by
    apply (div_eq_iff hne).2
    ring
  rw [he, sub_self]

private lemma radial_point_boundary (p : I × (I^N)) (h : 1 - (p.1 : ℝ) / 2 ≤ cubeRadius p.2) :
    (radial p).2 ∈ Cube.boundary N := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (H := Finset.univ_nonempty)
    (fun i : N => abs (2 * (p.2 i : ℝ) - 1))
  change cubeRadius p.2 = _ at hi
  have hd : radialDen p = abs (2 * (p.2 i : ℝ) - 1) :=
    (max_eq_right h).trans hi
  have hp := radialDen_pos p
  refine ⟨i, ?_⟩
  by_cases hs : 0 ≤ 2 * (p.2 i : ℝ) - 1
  · right
    apply Subtype.ext
    change ((2 * (p.2 i : ℝ) - 1) / radialDen p + 1) / 2 = 1
    have he : 2 * (p.2 i : ℝ) - 1 = radialDen p := (hd.trans (abs_of_nonneg hs)).symm
    rw [he, div_self hp.ne']
    norm_num
  · left
    apply Subtype.ext
    change ((2 * (p.2 i : ℝ) - 1) / radialDen p + 1) / 2 = 0
    have he : 2 * (p.2 i : ℝ) - 1 = -radialDen p := by
      rw [hd, abs_of_neg (lt_of_not_ge hs), neg_neg]
    rw [he, neg_div, div_self hp.ne']
    norm_num


variable {X : Type u} [TopologicalSpace X] {x y : X}

private def radialLift {A : Type*} [TopologicalSpace A] (γ : Path x y)
    (p : C(A × (I^N), X)) (hp : ∀ a z, z ∈ Cube.boundary N → p (a, z) = x) :
    C(A × (I × (I^N)), X) where
  toFun q := if cubeRadius q.2.2 ≤ 1 - (q.2.1 : ℝ) / 2 then
      p (q.1, (radial q.2).2) else γ (radial q.2).1
  continuous_toFun := by
    apply continuous_if_le
    · exact continuous_cubeRadius.comp (continuous_snd.comp continuous_snd)
    · fun_prop
    · exact (p.continuous.comp (continuous_fst.prodMk
        (continuous_snd.comp (radial.continuous.comp continuous_snd)))).continuousOn
    · exact (γ.continuous.comp (continuous_fst.comp
        (radial.continuous.comp continuous_snd))).continuousOn
    · intro q he
      rw [hp _ _ (radial_point_boundary q.2 he.ge), radial_time_zero q.2 he.le, γ.source]

private lemma radialLift_zero {A : Type*} [TopologicalSpace A] (γ : Path x y)
    (p : C(A × (I^N), X)) (hp : ∀ a z, z ∈ Cube.boundary N → p (a, z) = x)
    (a : A) (z : I^N) : radialLift γ p hp (a, 0, z) = p (a, z) := by
  have h : cubeRadius z ≤ 1 - ((0 : I) : ℝ) / 2 := by simpa using cubeRadius_le_one z
  change (if cubeRadius z ≤ 1 - ((0 : I) : ℝ) / 2 then
    p (a, (radial (0, z)).2) else γ (radial (0, z)).1) = _
  rw [if_pos h, radial_zero]

private lemma radialLift_boundary {A : Type*} [TopologicalSpace A] (γ : Path x y)
    (p : C(A × (I^N), X)) (hp : ∀ a z, z ∈ Cube.boundary N → p (a, z) = x)
    (a : A) (t : I) (z : I^N) (hz : z ∈ Cube.boundary N) :
    radialLift γ p hp (a, t, z) = γ t := by
  change (if cubeRadius z ≤ 1 - (t : ℝ) / 2 then
    p (a, (radial (t, z)).2) else γ (radial (t, z)).1) = _
  rw [radial_boundary t z hz]
  split_ifs with h
  · rw [hp _ _ hz]
    rw [cubeRadius_eq_one z hz] at h
    have ht : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith [t.2.1])
    rw [ht, γ.source]
  · rfl

private def liftPath (γ : Path x y) (p : GenLoop N X x) : C(I × (I^N), X) :=
  let f : C(Unit × (I^N), X) := p.1.comp ⟨Prod.snd, continuous_snd⟩
  (radialLift γ f (fun _ z => GenLoop.boundary p z)).comp ⟨fun q => ((), q), by fun_prop⟩

private def transportLoop (γ : Path x y) (p : GenLoop N X x) : GenLoop N X y :=
  ⟨(liftPath γ p).comp ⟨fun z => (1, z), by fun_prop⟩, by
    intro z hz
    change liftPath γ p (1, z) = y
    have h : liftPath γ p (1, z) = γ 1 := radialLift_boundary γ
      (p.1.comp ⟨Prod.snd, continuous_snd⟩) (fun _ z => GenLoop.boundary p z) () 1 z hz
    exact h.trans γ.target⟩

private def liftMotion (γ : Path x y) (p : GenLoop N X x) :
    p.1.Homotopy (transportLoop γ p).1 where
  toContinuousMap := liftPath γ p
  map_zero_left z := radialLift_zero γ
    (p.1.comp ⟨Prod.snd, continuous_snd⟩) (fun _ z => GenLoop.boundary p z) () z
  map_one_left _ := rfl

private lemma liftMotion_boundary (γ : Path x y) (p : GenLoop N X x)
    (t : I) (z : I^N) (hz : z ∈ Cube.boundary N) : liftMotion γ p (t, z) = γ t :=
  radialLift_boundary γ (p.1.comp ⟨Prod.snd, continuous_snd⟩)
    (fun _ z => GenLoop.boundary p z) () t z hz

private def radialTopHom : C(I × (I^N), I × (I^N)) where
  toFun p := (Set.Icc.convexComb 1 (radial (1, p.2)).1 p.1,
    fun i => Set.Icc.convexComb (p.2 i) ((radial (1, p.2)).2 i) p.1)
  continuous_toFun := by
    let f : C(I × (I^N), I × (I^N)) := radial.comp ⟨fun p => (1, p.2), by fun_prop⟩
    change Continuous (fun p : I × (I^N) =>
      (Set.Icc.convexComb 1 (f p).1 p.1,
        fun i => Set.Icc.convexComb (p.2 i) ((f p).2 i) p.1))
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      change Continuous (fun p : I × (I^N) => (1 - (p.1 : ℝ)) * 1 + (p.1 : ℝ) * ((f p).1 : ℝ))
      fun_prop
    · apply continuous_pi
      intro i
      apply Continuous.subtype_mk
      change Continuous (fun p : I × (I^N) =>
        (1 - (p.1 : ℝ)) * (p.2 i : ℝ) + (p.1 : ℝ) * ((f p).2 i : ℝ))
      fun_prop

private lemma radialTopHom_zero (z : I^N) : radialTopHom (0, z) = (1, z) := by
  simp [radialTopHom, ContinuousMap.coe_mk]

private lemma radialTopHom_one (z : I^N) : radialTopHom (1, z) = radial (1, z) := by
  simp [radialTopHom, ContinuousMap.coe_mk]

private lemma radialTopHom_boundary (t : I) (z : I^N) (hz : z ∈ Cube.boundary N) :
    radialTopHom (t, z) = (1, z) := by
  simp [radialTopHom, ContinuousMap.coe_mk, radial_boundary 1 z hz]

private lemma motion_unique (γ : Path x y) {p : GenLoop N X x} {q : GenLoop N X y}
    (F : p.1.Homotopy q.1) (hF : ∀ t z, z ∈ Cube.boundary N → F (t, z) = γ t) :
    GenLoop.Homotopic q (transportLoop γ p) := by
  refine ⟨⟨⟨F.toContinuousMap.comp radialTopHom, ?_, ?_⟩, ?_⟩⟩
  · intro z
    change F (radialTopHom (0, z)) = _
    rw [radialTopHom_zero, F.apply_one]
  · intro z
    change F (radialTopHom (1, z)) = liftPath γ p (1, z)
    rw [radialTopHom_one]
    change F (radial (1, z)) = (if cubeRadius z ≤ 1 - ((1 : I) : ℝ) / 2 then
      p ((radial (1, z)).2) else γ (radial (1, z)).1)
    split_ifs with h
    · have ht := radial_time_zero (1, z) h
      have he : radial (1, z) = (0, (radial (1, z)).2) := Prod.ext ht rfl
      rw [he, F.apply_zero]
      rfl
    · exact hF _ _ (radial_point_boundary (1, z) (le_of_not_ge h))
  · intro t z hz
    change F (radialTopHom (t, z)) = q z
    rw [radialTopHom_boundary t z hz, F.apply_one]
    rfl

private lemma transportLoop_congr (γ : Path x y) {p p' : GenLoop N X x}
    (hh : GenLoop.Homotopic p p') :
    GenLoop.Homotopic (transportLoop γ p) (transportLoop γ p') := by
  obtain ⟨F⟩ := hh
  let hp (t : I) (z : I^N) (hz : z ∈ Cube.boundary N) :
      F.toHomotopy.toContinuousMap (t, z) = x := (F.eq_fst t hz).trans (GenLoop.boundary p z hz)
  let G := radialLift γ F.toHomotopy.toContinuousMap hp
  refine ⟨⟨⟨G.comp ⟨fun q => (q.1, 1, q.2), by fun_prop⟩, ?_, ?_⟩, ?_⟩⟩
  · intro z
    change G (0, 1, z) = liftPath γ p (1, z)
    change (if cubeRadius z ≤ 1 - ((1 : I) : ℝ) / 2 then
      F (0, (radial (1, z)).2) else γ (radial (1, z)).1) =
      (if cubeRadius z ≤ 1 - ((1 : I) : ℝ) / 2 then
        p ((radial (1, z)).2) else γ (radial (1, z)).1)
    rw [F.apply_zero]
    rfl
  · intro z
    change G (1, 1, z) = liftPath γ p' (1, z)
    change (if cubeRadius z ≤ 1 - ((1 : I) : ℝ) / 2 then
      F (1, (radial (1, z)).2) else γ (radial (1, z)).1) =
      (if cubeRadius z ≤ 1 - ((1 : I) : ℝ) / 2 then
        p' ((radial (1, z)).2) else γ (radial (1, z)).1)
    rw [F.apply_one]
    rfl
  · intro t z hz
    change G (t, 1, z) = transportLoop γ p z
    rw [radialLift_boundary γ _ _ t 1 z hz, GenLoop.boundary (transportLoop γ p) z hz, γ.target]

private lemma transportLoop_symm (γ : Path x y) (p : GenLoop N X x) :
    GenLoop.Homotopic p (transportLoop γ.symm (transportLoop γ p)) := by
  apply motion_unique γ.symm (liftMotion γ p).symm
  intro t z hz
  exact liftMotion_boundary γ p (unitInterval.symm t) z hz

private def transportGroup (γ : Path x y) : HomotopyGroup N X x ≃ HomotopyGroup N X y where
  toFun := Quotient.map (transportLoop γ) (fun _ _ h => transportLoop_congr γ h)
  invFun := Quotient.map (transportLoop γ.symm) (fun _ _ h => transportLoop_congr γ.symm h)
  left_inv p := Quotient.inductionOn p (fun q => (Quotient.sound (transportLoop_symm γ q)).symm)
  right_inv p := Quotient.inductionOn p (fun q => by
    have h := transportLoop_symm γ.symm q
    rw [Path.symm_symm] at h
    exact (Quotient.sound h).symm)

end Radial

private def homotopyTrack {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (F : f.Homotopy g) (x : X) : Path (f x) (g x) where
  toFun t := F (t, x)
  continuous_toFun := F.continuous.comp (by fun_prop)
  source' := F.apply_zero x
  target' := F.apply_one x

private lemma homotopyGroupMap_homotopy {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f g : C(X, Y)} (F : f.Homotopy g) (m : ℕ) (x : X) :
    homotopyGroupMap g (m + 1) x =
      (transportGroup (N := Fin (m + 1)) (homotopyTrack F x)) ∘
        homotopyGroupMap f (m + 1) x := by
  funext p
  refine Quotient.inductionOn p ?_
  intro p
  let fp : GenLoop (Fin (m + 1)) Y (f x) :=
    ⟨f.comp p.1, fun z hz => congrArg f (p.2 z hz)⟩
  let gp : GenLoop (Fin (m + 1)) Y (g x) :=
    ⟨g.comp p.1, fun z hz => congrArg g (p.2 z hz)⟩
  let G : fp.1.Homotopy gp.1 :=
    { toContinuousMap := F.toContinuousMap.comp ⟨fun z => (z.1, p z.2), by
        exact continuous_fst.prodMk (p.1.continuous.comp continuous_snd)⟩
      map_zero_left z := F.apply_zero _
      map_one_left z := F.apply_one _ }
  have hG (t : I) (z : I^(Fin (m + 1))) (hz : z ∈ Cube.boundary (Fin (m + 1))) :
      G (t, z) = homotopyTrack F x t := by
    change F (t, p z) = F (t, x)
    rw [GenLoop.boundary p z hz]
  exact Quotient.sound (motion_unique (homotopyTrack F x) G hG)

private lemma homotopyGroupMap_bijective_homotopic {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f g : C(X, Y)} (F : f.Homotopy g) (m : ℕ) (x : X) :
    Function.Bijective (homotopyGroupMap g (m + 1) x) ↔
      Function.Bijective (homotopyGroupMap f (m + 1) x) := by
  rw [homotopyGroupMap_homotopy F m x]
  let e := transportGroup (N := Fin (m + 1)) (homotopyTrack F x)
  exact ⟨fun h => ⟨h.injective.of_comp, fun y => by
    obtain ⟨p, hp⟩ := h.surjective (e y)
    exact ⟨p, e.injective hp⟩⟩, fun h => e.bijective.comp h⟩

private lemma homotopyGroupMap_id {X : Type u} [TopologicalSpace X]
    (m : ℕ) (x : X) :
    Function.Bijective (homotopyGroupMap (ContinuousMap.id X) m x) := by
  have h : homotopyGroupMap (ContinuousMap.id X) m x = id := by
    funext p
    refine Quotient.inductionOn p ?_
    intro p
    rfl
  rw [h]
  exact Function.bijective_id

private lemma homotopyGroupMap_bijective_of_inverse {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (g : C(Y, X))
    (h₁ : (g.comp f).Homotopy (ContinuousMap.id X))
    (h₂ : (f.comp g).Homotopy (ContinuousMap.id Y))
    (m : ℕ) (x : X) : Function.Bijective (homotopyGroupMap f (m + 1) x) := by
  have hf := (homotopyGroupMap_bijective_homotopic h₁ m x).mp (homotopyGroupMap_id _ _)
  have hg := (homotopyGroupMap_bijective_homotopic h₂ m (f x)).mp (homotopyGroupMap_id _ _)
  rw [homotopyGroupMap_comp] at hf hg
  refine ⟨hf.injective.of_comp, ?_⟩
  intro z
  obtain ⟨p, hp⟩ := hf.surjective (homotopyGroupMap g (m + 1) (f x) z)
  exact ⟨p, hg.injective.of_comp hp⟩

end BasepointTransport

private def nerveConeShift (a : ℕ) : ⦋a⦌ ⟶ ⦋a + 1⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.succ, fun _ _ h => Fin.succ_le_succ_iff.mpr h⟩

private def nerveConeZero (a : ℕ) : ⦋0⦌ ⟶ ⦋a + 1⦌ :=
  SimplexCategory.Hom.mk (OrderHom.const _ 0)

private def nerveConeMap {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) : ⦋a + 1⦌ ⟶ ⦋b + 1⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.cases 0 (fun i => (f.toOrderHom i).succ), by
    intro i j hij
    refine Fin.cases (fun _ => Fin.zero_le _) (fun i hij => ?_) i hij
    refine Fin.cases (fun hij => ((not_le_of_gt (Fin.succ_pos i) hij).elim)) (fun j hij => ?_) j hij
    exact Fin.succ_le_succ_iff.mpr (f.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hij))⟩

section Cone

variable {D : Type u} [Category D] {o : D} (h : IsInitial o)

private def nerveCone {a : ℕ} (c : ComposableArrows D a) : ComposableArrows D (a + 1) :=
  c.precomp (h.to c.left)

private lemma nerveCone_shift {a : ℕ} (c : ComposableArrows D a) :
    (nerve D).map (nerveConeShift a).op (nerveCone h c) = c := rfl

private lemma nerveCone_zero {a : ℕ} (c : ComposableArrows D a) :
    (nerve D).map (nerveConeZero a).op (nerveCone h c) = nerveEquiv.symm o := by
  apply ComposableArrows.ext₀
  rfl

private lemma nerveCone_natural {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (c : ComposableArrows D b) :
    nerveCone h ((nerve D).map f.op c) =
      (nerve D).map (nerveConeMap f).op (nerveCone h c) := by
  have he (i : Fin (a + 1 + 1)) :
      (nerveCone h ((nerve D).map f.op c)).obj i =
        ((nerve D).map (nerveConeMap f).op (nerveCone h c)).obj i := by
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  refine CategoryTheory.Functor.ext he ?_
  intro i j g
  revert j
  refine Fin.cases ?_ (fun i => ?_) i
  · intro j g
    apply h.hom_ext
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · intro g
      exact (not_le_of_gt (Fin.succ_pos i) (leOfHom g)).elim
    · intro g
      change c.map _ = 𝟙 _ ≫ c.map _ ≫ 𝟙 _
      simp
      exact congrArg c.map (Subsingleton.elim _ _)

private def nerveConePoint {a : ℕ} (z : geoSimplex ⦋a⦌) (t : I) :
    geoSimplex ⦋a + 1⦌ :=
  simplexBlend (_root_.stdSimplex.vertex (0 : Fin (a + 1 + 1)))
    (_root_.stdSimplex.map (nerveConeShift a) z) t

private def nerveConeFamily {a : ℕ} (c : ComposableArrows D a) :
    C(geoSimplex ⦋a⦌, C(I, |nerve D|)) :=
  ContinuousMap.curry ⟨fun p => plot (X := nerve D) (nerveCone h c) (nerveConePoint p.1 p.2),
    by
      refine (plot (X := nerve D) (a := ⦋a + 1⦌) (nerveCone h c)).continuous.comp ?_
      unfold nerveConePoint
      exact continuous_simplexBlend continuous_const
        ((_root_.stdSimplex.continuous_map _).comp continuous_fst) continuous_snd⟩

private lemma nerveConeFamily_natural {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌)
    (c : ComposableArrows D b) (z : geoSimplex ⦋a⦌) :
    nerveConeFamily h ((nerve D).map f.op c) z =
      nerveConeFamily h c (_root_.stdSimplex.map f z) := by
  ext t : 1
  change plot (X := nerve D) (nerveCone h ((nerve D).map f.op c)) (nerveConePoint z t) =
    plot (X := nerve D) (nerveCone h c) (nerveConePoint (_root_.stdSimplex.map f z) t)
  rw [nerveCone_natural h]
  rw [plot_map (X := nerve D) (nerveConeMap f) (nerveCone h c) (nerveConePoint z t)]
  congr 1
  unfold nerveConePoint
  rw [simplexBlend_map, _root_.stdSimplex.map_vertex,
    _root_.stdSimplex.map_comp_apply, _root_.stdSimplex.map_comp_apply]
  rfl

private def nerveContraction : (ContinuousMap.const |nerve D|
    (plot (X := nerve D) (a := ⦋0⦌) (nerveEquiv.symm o) (_root_.stdSimplex.vertex (0 : Fin 1)))).Homotopy
      (ContinuousMap.id |nerve D|) := by
  let F (a : SimplexCategory) : (nerve D).obj (op a) → C(geoSimplex a, C(I, |nerve D|)) :=
    nerveConeFamily h (a := a.len)
  have hF {a b : SimplexCategory} (f : a ⟶ b) (c : (nerve D).obj (op b))
      (z : geoSimplex a) : F a ((nerve D).map f.op c) z =
        F b c (_root_.stdSimplex.map f z) := by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    exact nerveConeFamily_natural h f c z
  let H := realizeFamily F @hF
  refine ⟨⟨fun p => H p.2 p.1, continuous_eval.comp
    ((H.continuous.comp continuous_snd).prodMk continuous_fst)⟩, ?_, ?_⟩
  · intro x
    obtain ⟨⟨a⟩, c, z, rfl⟩ := plot_surj (nerve D) x
    change H (plot (X := nerve D) c z) 0 = _
    rw [realizeFamily_plot F @hF]
    change plot (X := nerve D) (nerveCone h c) (nerveConePoint z 0) = _
    unfold nerveConePoint
    rw [simplexBlend_zero]
    have he : _root_.stdSimplex.map (nerveConeZero a)
        (_root_.stdSimplex.vertex (0 : Fin 1) : geoSimplex ⦋0⦌) = _root_.stdSimplex.vertex (0 : Fin (a+1+1)) := by
      rw [_root_.stdSimplex.map_vertex]
      rfl
    rw [← he, ← plot_map (X := nerve D) (nerveConeZero a) (nerveCone h c)]
    exact congrArg (fun s => plot (X := nerve D) (a := ⦋0⦌) s
      (_root_.stdSimplex.vertex (0 : Fin 1))) (nerveCone_zero h c)
  · intro x
    obtain ⟨⟨a⟩, c, z, rfl⟩ := plot_surj (nerve D) x
    change H (plot (X := nerve D) c z) 1 = plot (X := nerve D) c z
    rw [realizeFamily_plot F @hF]
    change plot (X := nerve D) (nerveCone h c) (nerveConePoint z 1) = plot (X := nerve D) c z
    unfold nerveConePoint
    rw [simplexBlend_one]
    exact ((plot_map (X := nerve D) (nerveConeShift a) (nerveCone h c) z).symm.trans
      (congrArg (fun s => plot (X := nerve D) (a := ⦋a⦌) s z) (nerveCone_shift h c)))

include h in
private lemma contractible_nerve : ContractibleSpace |nerve D| := by
  rw [contractible_iff_id_nullhomotopic]
  exact ⟨_, ⟨(nerveContraction h).symm⟩⟩

end Cone

private def representableInitialObj (n d : ℕ) (hd : d ≤ n) :
    (restricted (Δ[d] : SSet.{u}) n).Elements :=
  ⟨op ⟨⦋d⦌, hd⟩, SSet.stdSimplex.objEquiv.symm (𝟙 _)⟩

private def representableInitial (n d : ℕ) (hd : d ≤ n) :
    IsInitial (representableInitialObj n d hd : (restricted (Δ[d] : SSet.{u}) n).Elements) := by
  refine IsInitial.ofUniqueHom (fun x => ?_) (fun x f => ?_)
  ·
    refine ⟨(show x.1.unop ⟶ (representableInitialObj.{u} n d hd).1.unop from
      ⟨SSet.stdSimplex.objEquiv x.2⟩).op, ?_⟩
    change (Δ[d] : SSet.{u}).map (SSet.stdSimplex.objEquiv x.2).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 _)) = x.2
    rw [SSet.stdSimplex.map_apply]
    simp
  · apply Subtype.ext
    apply Quiver.Hom.unop_inj
    apply SimplexCategory.Truncated.Hom.ext
    have hf := f.property
    change (Δ[d] : SSet.{u}).map (backward f).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 _)) = x.2 at hf
    rw [SSet.stdSimplex.map_apply] at hf
    have hq := congrArg SSet.stdSimplex.objEquiv hf
    have hh : backward f ≫ SSet.stdSimplex.objEquiv
        (SSet.stdSimplex.objEquiv.symm (𝟙 _) : (Δ[d] : SSet.{u}) _⦋d⦌) =
          SSet.stdSimplex.objEquiv x.2 := hq
    have he : backward f = SSet.stdSimplex.objEquiv x.2 := by
      rw [Equiv.apply_symm_apply] at hh
      exact (Category.comp_id (backward f)).symm.trans hh
    exact congrArg SimplexCategory.Hom.toOrderHom he

private lemma contractible_representable (n d : ℕ) (hd : d ≤ n) :
    ContractibleSpace |homotopyColimit (Δ[d] : SSet.{u}) n| :=
  contractible_nerve (representableInitial n d hd)

private lemma contractible_stdSimplex (d : ℕ) : ContractibleSpace |(Δ[d] : SSet.{u})| := by
  letI : ContractibleSpace (geoSimplex ⦋d⦌) :=
    (convex_stdSimplex ℝ (Fin (d + 1))).contractibleSpace
      ⟨_, (_root_.stdSimplex.vertex (0 : Fin (d + 1))).property⟩
  exact (SimplexCategory.toTopHomeo ⦋d⦌).contractibleSpace

open scoped ContinuousMap

private def homotopyEquivOfContractible {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [ContractibleSpace X] [ContractibleSpace Y] (f : C(X,Y)) :
    X ≃ₕ Y := by
  let x := (id_nullhomotopic X).choose
  have hx := (id_nullhomotopic X).choose_spec
  let g := ContinuousMap.const Y x
  refine ⟨f, g, ?_, ?_⟩
  · have h : g.comp f = ContinuousMap.const X x := rfl
    rw [h]
    exact hx.symm
  · obtain ⟨y, hy⟩ := id_nullhomotopic Y
    have hh := hy.comp (ContinuousMap.Homotopic.refl (f.comp g))
    simpa only [ContinuousMap.id_comp, ContinuousMap.const_comp] using hh.trans hy.symm

private def representableComparisonEquiv (n d : ℕ) (hd : d ≤ n) :
    |homotopyColimit (Δ[d] : SSet.{u}) n| ≃ₕ |(Δ[d] : SSet.{u})| :=
  letI := contractible_representable.{u} n d hd
  letI := contractible_stdSimplex.{u} d
  homotopyEquivOfContractible ((SSet.toTop.map (comparison (Δ[d] : SSet.{u}) n)).hom)

section PushoutComparison

open FundamentalGroupoid Set Filter
open scoped FundamentalGroupoid ContinuousMap unitInterval Topology

private def realizedUncurry {X : SSet.{u}} {P : Type} [TopologicalSpace P]
    [LocallyCompactSpace P] {T : Type u} [TopologicalSpace T]
    (F : C(P, C(|X|,T))) : C(P × |X|, T) := by
  let family (a : SimplexCategory) (s : X.obj (op a)) : C(geoSimplex a, C(P,T)) :=
    ContinuousMap.curry ⟨fun p => F p.2 (plot s p.1), by
      let ev := ContinuousMap.compRightContinuousMap T (plot s)
      exact continuous_eval.comp
        ((ev.continuous.comp (F.continuous.comp continuous_snd)).prodMk continuous_fst)⟩
  have hn {a b : SimplexCategory} (f : a ⟶ b) (s : X.obj (op b)) (z : geoSimplex a) :
      family a (X.map f.op s) z = family b s (_root_.stdSimplex.map f z) := by
    ext t : 1
    exact congrArg (F t) (plot_map f s z)
  let G := realizeFamily family @hn
  refine ⟨fun p => F p.1 p.2, ?_⟩
  apply (continuous_eval.comp ((G.continuous.comp continuous_snd).prodMk continuous_fst)).congr
  rintro ⟨p,x⟩
  obtain ⟨a,s,z,rfl⟩ := plot_surj X x
  exact congrArg (fun e : C(P,T) => e p) (realizeFamily_plot family @hn s z)

section MappingSpace

variable {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]

private def precompHomotopy {f g : C(X,Y)} (H : f.Homotopy g) :
    (ContinuousMap.compRightContinuousMap T f).Homotopy
      (ContinuousMap.compRightContinuousMap T g) := by
  refine ⟨⟨fun p => p.2.comp (H.curry p.1), ?_⟩, ?_, ?_⟩
  · simp_rw [continuous_iff_continuousAt, ContinuousAt,
      ContinuousMap.tendsto_nhds_compactOpen]
    rintro ⟨t,k⟩ K hK U hU (h : MapsTo (k ∘ H.curry t) K U)
    have hopen : IsOpen ((k ∘ H) ⁻¹' U) :=
      hU.preimage (k.continuous.comp H.continuous)
    have hsub : ({t} : Set I) ×ˢ K ⊆ (k ∘ H) ⁻¹' U := by
      rintro ⟨s,x⟩ ⟨hs,hx⟩
      have hst : s = t := hs
      subst s
      exact h hx
    obtain ⟨V,W,hV,hW,htV,hKW,hVW⟩ :=
      generalized_tube_lemma isCompact_singleton hK hopen hsub
    obtain ⟨L, htL, hL, hLV⟩ := exists_mem_nhds_isCompact_mapsTo continuous_id
      (hV.mem_nhds (htV (mem_singleton t)))
    have hc : IsCompact (H '' (L ×ˢ K)) := (hL.prod hK).image H.continuous
    have hm : MapsTo k (H '' (L ×ˢ K)) U := by
      rintro _ ⟨⟨s,x⟩,⟨hs,hx⟩,rfl⟩
      exact hVW ⟨hLV hs, hKW hx⟩
    filter_upwards [prod_mem_nhds htL (ContinuousMap.eventually_mapsTo hc hU hm)] with p hp
    intro x hx
    exact hp.2 ⟨(p.1,x), ⟨hp.1,hx⟩, rfl⟩
  · intro k
    ext x
    exact congrArg k (H.apply_zero x)
  · intro k
    ext x
    exact congrArg k (H.apply_one x)

private def precompEquiv (e : X ≃ₕ Y) : C(Y,T) ≃ₕ C(X,T) where
  toFun := ContinuousMap.compRightContinuousMap T e.toFun
  invFun := ContinuousMap.compRightContinuousMap T e.invFun
  left_inv := ⟨(precompHomotopy e.right_inv.some).cast (by ext f x <;> rfl) (by ext f x <;> rfl)⟩
  right_inv := ⟨(precompHomotopy e.left_inv.some).cast (by ext f x <;> rfl) (by ext f x <;> rfl)⟩

end MappingSpace

private def restriction {A B T : TopCat.{u}} (i : A ⟶ B) :
    FundamentalGroupoid C(B,T) ⥤ FundamentalGroupoid C(A,T) :=
  FundamentalGroupoid.map (ContinuousMap.compRightContinuousMap T i.hom)

private lemma restriction_comp {A B C T : TopCat.{u}} (i : A ⟶ B) (j : B ⟶ C) :
    restriction (T := T) (i ≫ j) = restriction j ⋙ restriction i := by
  rw [restriction, restriction, restriction, ← FundamentalGroupoid.map_comp]
  rfl

private lemma restriction_equivalence {A B T : TopCat.{u}} (i : A ⟶ B)
    (e : A ≃ₕ B) (he : e.toFun = i.hom) : (restriction (T := T) i).IsEquivalence := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv (precompEquiv (T := T) e)
  have hE : E.functor = restriction (T := T) i :=
    congrArg (fun f => FundamentalGroupoid.map (ContinuousMap.compRightContinuousMap T f)) he
  exact hE ▸ E.isEquivalence_functor

private def mappingPathLift {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    {T : TopCat.{u}} {b : C(|B|,T)} {a : C(|A|,T)}
    (p : Path (b.comp (SSet.toTop.map i).hom) a) :
    {q : C(I, C(|B|,T)) // q 0 = b ∧
      ∀ t, (q t).comp (SSet.toTop.map i).hom = p t} := by
  let H := realizedUncurry (X := A) p.toContinuousMap
  let G := realization_extend i b H (fun x => congrArg (fun f : C(|A|,T) => f x) p.source)
  refine ⟨ContinuousMap.curry G.val, ?_, ?_⟩
  · ext x
    exact G.property.1 x
  · intro t
    ext x
    exact G.property.2 t x

private def homotopyOfMappingPath {X : SSet.{u}} {T : TopCat.{u}}
    {f g : C(|X|,T)} (p : Path f g) : f.Homotopy g :=
  ⟨realizedUncurry (X := X) p.toContinuousMap,
    fun x => congrArg (fun h : C(|X|,T) => h x) p.source,
    fun x => congrArg (fun h : C(|X|,T) => h x) p.target⟩

private def mappingPathOfHomotopy {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    {f g : C(X,T)} (H : f.Homotopy g) : Path f g :=
  ⟨H.curry, H.curry_zero, H.curry_one⟩

section Gluing

variable {A B C P : SSet.{u}} {i : A ⟶ B} {j : A ⟶ C} {k : B ⟶ P} {l : C ⟶ P}
  (hp : IsPushout i j k l) {T : TopCat.{u}}

private def pushoutGlue (b : C(|B|, T)) (c : C(|C|, T))
    (h : ∀ a, b (SSet.toTop.map i a) = c (SSet.toTop.map j a)) : C(|P|,T) :=
  ((hp.map SSet.toTop).desc (TopCat.ofHom b) (TopCat.ofHom c)
    (ConcreteCategory.hom_ext _ _ h)).hom

private lemma pushoutGlue_left (b : C(|B|, T)) (c : C(|C|, T))
    (h : ∀ a, b (SSet.toTop.map i a) = c (SSet.toTop.map j a)) (x : |B|) :
    pushoutGlue hp b c h (SSet.toTop.map k x) = b x := by
  exact ConcreteCategory.congr_hom ((hp.map SSet.toTop).inl_desc _ _ _) x

private lemma pushoutGlue_right (b : C(|B|, T)) (c : C(|C|, T))
    (h : ∀ a, b (SSet.toTop.map i a) = c (SSet.toTop.map j a)) (x : |C|) :
    pushoutGlue hp b c h (SSet.toTop.map l x) = c x := by
  exact ConcreteCategory.congr_hom ((hp.map SSet.toTop).inr_desc _ _ _) x

include hp in
private lemma pushout_map_ext {f g : C(|P|,T)}
    (hk : ∀ x, f (SSet.toTop.map k x) = g (SSet.toTop.map k x))
    (hl : ∀ x, f (SSet.toTop.map l x) = g (SSet.toTop.map l x)) : f = g :=
  congrArg TopCat.Hom.hom ((hp.map SSet.toTop).hom_ext
    (ConcreteCategory.hom_ext _ _ hk) (ConcreteCategory.hom_ext _ _ hl) :
    TopCat.ofHom f = TopCat.ofHom g)

private def glueHomotopies {f g : C(|P|,T)}
    (Hb : (f.comp (SSet.toTop.map k).hom).Homotopy (g.comp (SSet.toTop.map k).hom))
    (Hc : (f.comp (SSet.toTop.map l).hom).Homotopy (g.comp (SSet.toTop.map l).hom))
    (h : ∀ t a, Hb (t,SSet.toTop.map i a) = Hc (t,SSet.toTop.map j a)) :
    f.Homotopy g := by
  let pb : C(|B|, C(I,T)) := ContinuousMap.curry ⟨fun p => Hb (p.2,p.1),
    Hb.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  let pc : C(|C|, C(I,T)) := ContinuousMap.curry ⟨fun p => Hc (p.2,p.1),
    Hc.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  let F := pushoutGlue (T := TopCat.of C(I,T)) hp pb pc (fun a => ContinuousMap.ext (fun t => h t a))
  refine ⟨⟨fun p => F p.2 p.1, continuous_eval.comp
    ((F.continuous.comp continuous_snd).prodMk continuous_fst)⟩, ?_, ?_⟩
  · intro x
    have he : ⟨fun x => F x 0, continuous_eval.comp (F.continuous.prodMk continuous_const)⟩ = f := by
      apply pushout_map_ext hp
      · intro b
        exact (congrArg (fun h : C(I,T) => h 0) (pushoutGlue_left (T := TopCat.of C(I,T)) hp pb pc _ b)).trans (Hb.apply_zero b)
      · intro c
        exact (congrArg (fun h : C(I,T) => h 0) (pushoutGlue_right (T := TopCat.of C(I,T)) hp pb pc _ c)).trans (Hc.apply_zero c)
    exact congrArg (fun h : C(|P|,T) => h x) he
  · intro x
    have he : ⟨fun x => F x 1, continuous_eval.comp (F.continuous.prodMk continuous_const)⟩ = g := by
      apply pushout_map_ext hp
      · intro b
        exact (congrArg (fun h : C(I,T) => h 1) (pushoutGlue_left (T := TopCat.of C(I,T)) hp pb pc _ b)).trans (Hb.apply_one b)
      · intro c
        exact (congrArg (fun h : C(I,T) => h 1) (pushoutGlue_right (T := TopCat.of C(I,T)) hp pb pc _ c)).trans (Hc.apply_one c)
    exact congrArg (fun h : C(|P|,T) => h x) he

include hp in
private lemma pushout_restrict_eq (f : C(|P|,T)) :
    (f.comp (SSet.toTop.map k).hom).comp (SSet.toTop.map i).hom =
      (f.comp (SSet.toTop.map l).hom).comp (SSet.toTop.map j).hom := by
  ext a
  exact congrArg f (ConcreteCategory.congr_hom (hp.map SSet.toTop).w a)

private def pushoutStrict (f : C(|P|,T)) :
    Comma (restriction (T := T) (SSet.toTop.map i)) (restriction (T := T) (SSet.toTop.map j)) where
  left := ⟨f.comp (SSet.toTop.map k).hom⟩
  right := ⟨f.comp (SSet.toTop.map l).hom⟩
  hom := eqToHom (congrArg FundamentalGroupoid.mk (pushout_restrict_eq hp f))

private def pushoutStrictHom {f g : C(|P|,T)} (H : f.Homotopy g) :
    pushoutStrict hp f ⟶ pushoutStrict hp g := by
  let p := Path.Homotopic.Quotient.mk (mappingPathOfHomotopy H)
  refine ⟨(restriction (SSet.toTop.map k)).map p, (restriction (SSet.toTop.map l)).map p, ?_⟩
  change ((restriction (SSet.toTop.map k) ⋙ restriction (SSet.toTop.map i)).map p) ≫ _ =
    _ ≫ ((restriction (SSet.toTop.map l) ⋙ restriction (SSet.toTop.map j)).map p)
  have hw := (hp.map SSet.toTop).w
  have hf {F G : FundamentalGroupoid C(|P|,T) ⥤ FundamentalGroupoid C(|A|,T)} (h : F = G)
      {x y : FundamentalGroupoid C(|P|,T)} (p : x ⟶ y) :
      F.map p ≫ eqToHom (congrArg (fun K => K.obj y) h) =
        eqToHom (congrArg (fun K => K.obj x) h) ≫ G.map p := by
    cases h
    simp
  let e := (restriction_comp (T := T) (SSet.toTop.map i) (SSet.toTop.map k)).symm.trans
    ((congrArg (restriction (T := T)) hw).trans
      (restriction_comp (T := T) (SSet.toTop.map j) (SSet.toTop.map l)))
  exact hf e (FundamentalGroupoid.fromPath p)

include hp in
private lemma homotopiesCorrect {f g : C(|P|,T)} [Mono i]
    (Hb : (f.comp (SSet.toTop.map k).hom).Homotopy (g.comp (SSet.toTop.map k).hom))
    (Hc : (f.comp (SSet.toTop.map l).hom).Homotopy (g.comp (SSet.toTop.map l).hom))
    (V : C(I × I, C(|A|,T)))
    (v₀ : ∀ t a, V (0,t) a = Hb (t,SSet.toTop.map i a))
    (v₁ : ∀ t a, V (1,t) a = Hc (t,SSet.toTop.map j a))
    (ve₀ : ∀ s a, V (s,0) a = f (SSet.toTop.map l (SSet.toTop.map j a)))
    (ve₁ : ∀ s a, V (s,1) a = g (SSet.toTop.map l (SSet.toTop.map j a))) :
    f.Homotopic g := by
  let W := realizedUncurry (X := A) V
  let H : C(I × |A|, C(I,T)) := ContinuousMap.curry ⟨fun p => W ((p.1.1,p.2),p.1.2),
    W.continuous.comp ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)⟩
  let b : C(|B|, C(I,T)) := ContinuousMap.curry ⟨fun p => Hb (p.2,p.1),
    Hb.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  let G := realization_extend i b H (fun a => ContinuousMap.ext (fun t => v₀ t a))
  let w : C(I × (I × |B|), T) :=
    ⟨fun p => G.val (p.1,p.2.2) p.2.1, continuous_eval.comp
      ((G.val.continuous.comp (continuous_fst.prodMk continuous_snd.snd)).prodMk continuous_snd.fst)⟩
  let eval (s t : I) : C(|B|,T) :=
    ⟨fun b => w (s,t,b), w.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩
  have w₀ (t : I) (x : |B|) : w (0,t,x) = Hb (t,x) :=
    congrArg (fun h : C(I,T) => h t) (G.property.1 x)
  have wi (s t : I) (a : |A|) : w (s,t,SSet.toTop.map i a) = V (s,t) a :=
    congrArg (fun h : C(I,T) => h t) (G.property.2 s a)
  let f' := pushoutGlue hp (eval 1 0) (f.comp (SSet.toTop.map l).hom)
    (fun a => (wi 1 0 a).trans (ve₀ 1 a))
  let g' := pushoutGlue hp (eval 1 1) (g.comp (SSet.toTop.map l).hom)
    (fun a => (wi 1 1 a).trans (ve₁ 1 a))
  have f'l (x : |B|) : f' (SSet.toTop.map k x) = w (1,0,x) :=
    pushoutGlue_left hp _ _ _ x
  have g'l (x : |B|) : g' (SSet.toTop.map k x) = w (1,1,x) :=
    pushoutGlue_left hp _ _ _ x
  have f'r : f'.comp (SSet.toTop.map l).hom = f.comp (SSet.toTop.map l).hom :=
    ContinuousMap.ext (pushoutGlue_right hp _ _ _)
  have g'r : g'.comp (SSet.toTop.map l).hom = g.comp (SSet.toTop.map l).hom :=
    ContinuousMap.ext (pushoutGlue_right hp _ _ _)
  let H₀ : f.Homotopy f' := glueHomotopies hp
    ⟨⟨fun p => w (p.1,0,p.2), w.continuous.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩,
      fun x => (w₀ 0 x).trans (Hb.apply_zero x), fun x => (f'l x).symm⟩
    ((ContinuousMap.Homotopy.refl _).cast rfl f'r.symm)
    (fun s a => (wi s 0 a).trans (ve₀ s a))
  let H₁ : f'.Homotopy g' := glueHomotopies hp
    ⟨⟨fun p => w (1,p.1,p.2), w.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun x => (f'l x).symm, fun x => (g'l x).symm⟩ (Hc.cast f'r.symm g'r.symm)
    (fun t a => (wi 1 t a).trans (v₁ t a))
  let H₂ : g.Homotopy g' := glueHomotopies hp
    ⟨⟨fun p => w (p.1,1,p.2), w.continuous.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩,
      fun x => (w₀ 1 x).trans (Hb.apply_one x), fun x => (g'l x).symm⟩
    ((ContinuousMap.Homotopy.refl _).cast rfl g'r.symm)
    (fun s a => (wi s 1 a).trans (ve₁ s a))
  exact ⟨(H₀.trans H₁).trans H₂.symm⟩

private lemma pushoutStrict_complete [Mono i] {f g : C(|P|,T)}
    (m : pushoutStrict hp f ⟶ pushoutStrict hp g) : f.Homotopic g := by
  let fi := f.comp (SSet.toTop.map k).hom
  let fj := f.comp (SSet.toTop.map l).hom
  let gi := g.comp (SSet.toTop.map k).hom
  let gj := g.comp (SSet.toTop.map l).hom
  obtain ⟨p, hpq⟩ := Path.Homotopic.Quotient.mk_surjective
    (show Path.Homotopic.Quotient fi gi from m.left)
  obtain ⟨q, hqq⟩ := Path.Homotopic.Quotient.mk_surjective
    (show Path.Homotopic.Quotient fj gj from m.right)
  let L := ContinuousMap.compRightContinuousMap T (SSet.toTop.map i).hom
  let R := ContinuousMap.compRightContinuousMap T (SSet.toTop.map j).hom
  let p' := p.map L.continuous
  let q' := (q.map R.continuous).cast (pushout_restrict_eq hp f) (pushout_restrict_eq hp g)
  have he : Path.Homotopic.Quotient.mk p' = Path.Homotopic.Quotient.mk q' := by
    have e := Path.Homotopic.Quotient.mk_cast (q.map R.continuous)
      (pushout_restrict_eq hp f) (pushout_restrict_eq hp g)
    refine Eq.trans ?_ e.symm
    refine Eq.trans ?_ (FundamentalGroupoid.conj_eqToHom
      (p := Path.Homotopic.Quotient.mk (q.map R.continuous))
      (pushout_restrict_eq hp f) (pushout_restrict_eq hp g))
    have h := m.w
    change (restriction (SSet.toTop.map i)).map m.left ≫
      eqToHom (congrArg FundamentalGroupoid.mk (pushout_restrict_eq hp g)) =
      eqToHom (congrArg FundamentalGroupoid.mk (pushout_restrict_eq hp f)) ≫
        (restriction (SSet.toTop.map j)).map m.right at h
    have move {D : Type u} [Category.{u} D] {a a' b b' : D}
        (e : a = a') (e' : b = b') (r : a ⟶ b) (s : a' ⟶ b')
        (h : r ≫ eqToHom e' = eqToHom e ≫ s) : r = eqToHom e ≫ s ≫ eqToHom e'.symm := by
      cases e
      cases e'
      simpa using h
    have hh' := move (congrArg FundamentalGroupoid.mk (pushout_restrict_eq hp f))
      (congrArg FundamentalGroupoid.mk (pushout_restrict_eq hp g)) _ _ h
    exact (show Path.Homotopic.Quotient.mk p' = (restriction (SSet.toTop.map i)).map m.left by
      exact congrArg ((restriction (SSet.toTop.map i)).map) hpq).trans
      (hh'.trans (congrArg (fun z => _ ≫ z ≫ _) (congrArg ((restriction (SSet.toTop.map j)).map) hqq.symm)))
  obtain ⟨V⟩ := Path.Homotopic.Quotient.exact he
  apply homotopiesCorrect hp (homotopyOfMappingPath (X := B) (T := T) p) (homotopyOfMappingPath (X := C) (T := T) q)
    V.toHomotopy.toContinuousMap
  · intro t a
    exact congrArg (fun F : C(|A|,T) => F a) (V.toHomotopy.apply_zero t)
  · intro t a
    exact congrArg (fun F : C(|A|,T) => F a) (V.toHomotopy.apply_one t)
  · intro t a
    exact (congrArg (fun F : C(|A|,T) => F a) ((V.eval t).source)).trans
      (congrArg (fun F : C(|A|,T) => F a) (pushout_restrict_eq hp f))
  · intro t a
    exact (congrArg (fun F : C(|A|,T) => F a) ((V.eval t).target)).trans
      (congrArg (fun F : C(|A|,T) => F a) (pushout_restrict_eq hp g))

private lemma pushoutStrict_exists [Mono i]
    (s : Comma (restriction (T := T) (SSet.toTop.map i)) (restriction (T := T) (SSet.toTop.map j))) :
    ∃ f : C(|P|,T), Nonempty (s ⟶ pushoutStrict hp f) := by
  let b := s.left.as
  let c := s.right.as
  obtain ⟨p, hps⟩ := Path.Homotopic.Quotient.mk_surjective s.hom
  let G := mappingPathLift (T := T) i p
  let f := pushoutGlue hp (G.val 1) c (fun a =>
    (congrArg (fun F : C(|A|,T) => F a) (G.property.2 1)).trans
      (congrArg (fun F : C(|A|,T) => F a) p.target))
  have hfι : f.comp (SSet.toTop.map k).hom = G.val 1 :=
    ContinuousMap.ext (pushoutGlue_left hp _ _ _)
  have hfj : f.comp (SSet.toTop.map l).hom = c :=
    ContinuousMap.ext (pushoutGlue_right hp _ _ _)
  let q : Path b (f.comp (SSet.toTop.map k).hom) := ⟨G.val,G.property.1,hfι.symm⟩
  refine ⟨f, ⟨⟨Path.Homotopic.Quotient.mk q, eqToHom (congrArg FundamentalGroupoid.mk hfj.symm), ?_⟩⟩⟩
  let L := ContinuousMap.compRightContinuousMap T (SSet.toTop.map i).hom
  let R := ContinuousMap.compRightContinuousMap T (SSet.toTop.map j).hom
  have he : ∀ t, q.map L.continuous t = p t := G.property.2
  have hcast : (q.map L.continuous).cast rfl (congrArg R hfj |>.symm.trans
      (pushout_restrict_eq hp f).symm) = p := by
    apply Path.ext
    funext t
    exact he t
  change Path.Homotopic.Quotient.mk (q.map L.continuous) ≫
      eqToHom (congrArg FundamentalGroupoid.mk (pushout_restrict_eq hp f)) =
    s.hom ≫ (restriction (SSet.toTop.map j)).map
      (eqToHom (congrArg FundamentalGroupoid.mk hfj.symm))
  let e := (congrArg R hfj).symm.trans (pushout_restrict_eq hp f).symm
  have hh : s.hom = eqToHom (congrArg FundamentalGroupoid.mk rfl) ≫
      Path.Homotopic.Quotient.mk (q.map L.continuous) ≫
      eqToHom (congrArg FundamentalGroupoid.mk e.symm) :=
    hps.symm.trans ((congrArg Path.Homotopic.Quotient.mk hcast.symm).trans
      ((Path.Homotopic.Quotient.mk_cast (q.map L.continuous) rfl e).trans
        (FundamentalGroupoid.conj_eqToHom rfl e).symm))
  rw [eqToHom_map, hh]
  simp only [eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans]
  let v := FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (q.map L.continuous))
  change v ≫ eqToHom _ = (v ≫ eqToHom _) ≫ eqToHom _
  exact (congrArg (fun z => v ≫ z) (eqToHom_trans _ _).symm).trans (Category.assoc _ _ _).symm

end Gluing

private def IsHE {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) : Prop :=
  ∃ e : X ≃ₕ Y, e.toFun = f

section ComparePushouts

variable {A B C P A' B' C' P' : SSet.{u}}
  {i : A ⟶ B} {j : A ⟶ C} {k : B ⟶ P} {l : C ⟶ P}
  {i' : A' ⟶ B'} {j' : A' ⟶ C'} {k' : B' ⟶ P'} {l' : C' ⟶ P'}
  (hp : IsPushout i j k l) (hp' : IsPushout i' j' k' l')
  (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') (p : P ⟶ P')
  (hi : i ≫ b = a ≫ i') (hj : j ≫ c = a ≫ j')
  (hk : k ≫ p = b ≫ k') (hl : l ≫ p = c ≫ l')

private lemma restriction_square {T : TopCat.{u}} {X Y U V : SSet.{u}}
    {x : X ⟶ Y} {y : Y ⟶ V} {r : X ⟶ U} {s : U ⟶ V} (h : x ≫ y = r ≫ s) :
    restriction (T := T) (SSet.toTop.map y) ⋙ restriction (SSet.toTop.map x) =
      restriction (SSet.toTop.map s) ⋙ restriction (SSet.toTop.map r) := by
  rw [← restriction_comp, ← restriction_comp, ← SSet.toTop.map_comp, ← SSet.toTop.map_comp, h]

private def pushoutCommaMap (T : TopCat.{u}) :
    Comma (restriction (T := T) (SSet.toTop.map i')) (restriction (T := T) (SSet.toTop.map j')) ⥤
    Comma (restriction (T := T) (SSet.toTop.map i)) (restriction (T := T) (SSet.toTop.map j)) :=
  Comma.map (eqToHom (restriction_square hi)) (eqToHom (restriction_square hj).symm)

private def pushoutCommaMapStrict {T : TopCat.{u}} (f : C(|P'|,T)) :
    (pushoutCommaMap a b c hi hj T).obj (pushoutStrict hp' f) ≅
      pushoutStrict hp (f.comp (SSet.toTop.map p).hom) := by
  let G := pushoutCommaMap a b c hi hj T
  have e₁ : (G.obj (pushoutStrict hp' f)).left =
      (pushoutStrict hp (f.comp (SSet.toTop.map p).hom)).left := by
    apply congrArg FundamentalGroupoid.mk
    ext x
    exact (congrArg f (ConcreteCategory.congr_hom
      (by simpa only [SSet.toTop.map_comp] using congrArg SSet.toTop.map hk.symm) x))
  have e₂ : (G.obj (pushoutStrict hp' f)).right =
      (pushoutStrict hp (f.comp (SSet.toTop.map p).hom)).right := by
    apply congrArg FundamentalGroupoid.mk
    ext x
    exact (congrArg f (ConcreteCategory.congr_hom
      (by simpa only [SSet.toTop.map_comp] using congrArg SSet.toTop.map hl.symm) x))
  refine Comma.isoMk (eqToIso e₁) (eqToIso e₂) ?_
  dsimp only [G, pushoutCommaMap, Comma.map_obj_hom, pushoutStrict]
  simp only [eqToHom_app, Category.assoc]
  change (restriction (SSet.toTop.map i)).map (eqToHom e₁) ≫ eqToHom _ =
    eqToHom _ ≫ (restriction (SSet.toTop.map a)).map (eqToHom _) ≫
      eqToHom _ ≫ (restriction (SSet.toTop.map j)).map (eqToHom e₂)
  erw [eqToHom_map, eqToHom_map, eqToHom_map]
  exact (eqToHom_trans _ _).trans
    ((eqToHom_trans_assoc _ _ _).trans
      ((eqToHom_trans_assoc _ _ _).trans (eqToHom_trans _ _))).symm

include hp hp' hi hj hk hl in
private lemma pushout_isHE [Mono i] [Mono i']
    (ha : IsHE (SSet.toTop.map a).hom) (hb : IsHE (SSet.toTop.map b).hom)
    (hc : IsHE (SSet.toTop.map c).hom) : IsHE (SSet.toTop.map p).hom := by
  let m := (SSet.toTop.map p).hom
  have hmap (T : TopCat.{u}) : (pushoutCommaMap a b c hi hj T).IsEquivalence := by
    letI := restriction_equivalence (T := T) (SSet.toTop.map a) ha.choose ha.choose_spec
    letI := restriction_equivalence (T := T) (SSet.toTop.map b) hb.choose hb.choose_spec
    letI := restriction_equivalence (T := T) (SSet.toTop.map c) hc.choose hc.choose_spec
    unfold pushoutCommaMap
    infer_instance
  have surj (f : C(|P|, |P|)) : ∃ g : C(|P'|, |P|), (g.comp m).Homotopic f := by
    let F := pushoutCommaMap a b c hi hj |P|
    letI : F.IsEquivalence := hmap _
    let S := F.objPreimage (pushoutStrict hp f)
    obtain ⟨g, ⟨h⟩⟩ := pushoutStrict_exists hp' S
    let E := pushoutCommaMapStrict hp hp' a b c p hi hj hk hl g
    exact ⟨g, pushoutStrict_complete hp (E.inv ≫
      (Comma.isoMk (asIso (F.map h).left) (asIso (F.map h).right) (F.map h).w).inv ≫ (F.objObjPreimageIso (pushoutStrict hp f)).hom)⟩
  have inj (f g : C(|P'|, |P'|)) (h : (f.comp m).Homotopic (g.comp m)) : f.Homotopic g := by
    let F := pushoutCommaMap a b c hi hj |P'|
    letI : F.IsEquivalence := hmap _
    let Ef := pushoutCommaMapStrict hp hp' a b c p hi hj hk hl f
    let Eg := pushoutCommaMapStrict hp hp' a b c p hi hj hk hl g
    exact pushoutStrict_complete hp' (F.preimage (Ef.hom ≫ pushoutStrictHom hp h.some ≫ Eg.inv))
  obtain ⟨g, hg⟩ := surj (ContinuousMap.id |P|)
  refine ⟨⟨m, g, hg, inj _ _ ?_⟩, rfl⟩
  simpa only [ContinuousMap.comp_assoc, ContinuousMap.comp_id, ContinuousMap.id_comp] using
    (ContinuousMap.Homotopic.refl m).comp hg

end ComparePushouts

end PushoutComparison

namespace CellRoute

private def hocolimFunctor (n : ℕ) : SSet.{u} ⥤ SSet.{u} :=
  (CategoryTheory.Functor.whiskeringLeft _ _ _).obj
    (SimplexCategory.Truncated.inclusion n).op ⋙
    CategoryTheory.Functor.elementsFunctor ⋙ nerveFunctor

private def baseChain {K : SSet.{u}} {n m : ℕ}
    (c : ComposableArrows (restricted K n).Elements m) :
    ComposableArrows (SimplexCategory.Truncated n)ᵒᵖ m :=
  c ⋙ CategoryOfElements.π _

private def fillChain (K : SSet.{u}) {n m : ℕ}
    (c : ComposableArrows (SimplexCategory.Truncated n)ᵒᵖ m)
    (x : (restricted K n).obj (c.obj 0)) :
    ComposableArrows (restricted K n).Elements m where
  obj i := ⟨c.obj i, (restricted K n).map (c.map (homOfLE (Fin.zero_le i))) x⟩
  map {i j} f := ⟨c.map f, by
    change (restricted K n).map (c.map f)
      ((restricted K n).map (c.map (homOfLE (Fin.zero_le i))) x) =
        (restricted K n).map (c.map (homOfLE (Fin.zero_le j))) x
    rw [← (restricted K n).map_comp_apply, ← c.map_comp]
    rfl⟩
  map_id i := Subtype.ext (c.map_id i)
  map_comp f g := Subtype.ext (c.map_comp f g)

private lemma elementsVal_eqToHom {T : Type*} [Category* T]
    {F : T ⥤ Type u} {x y : F.Elements} (h : x = y) :
    (eqToHom h : x ⟶ y).val = eqToHom (congrArg Sigma.fst h) := by
  subst y
  rfl

private lemma baseChain_fillChain (K : SSet.{u}) {n m : ℕ}
    (c : ComposableArrows (SimplexCategory.Truncated n)ᵒᵖ m)
    (x : (restricted K n).obj (c.obj 0)) :
    baseChain (fillChain K c x) = c := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j f
  change c.map f = 𝟙 _ ≫ c.map f ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

private lemma fillChain_baseChain {K : SSet.{u}} {n m : ℕ}
    (c : ComposableArrows (restricted K n).Elements m) :
    fillChain K (baseChain c) (c.obj 0).2 = c := by
  have hi (i : Fin (m+1)) : (fillChain K (baseChain c) (c.obj 0).2).obj i = c.obj i :=
    Sigma.ext rfl (heq_of_eq (c.map (homOfLE (Fin.zero_le i))).property)
  refine CategoryTheory.Functor.ext hi ?_
  intro i j f
  apply Subtype.ext
  simp only [CategoryOfElements.comp_val, elementsVal_eqToHom]
  change (c.map f).val = eqToHom (rfl : (c.obj i).1 = (c.obj i).1) ≫
    (c.map f).val ≫ eqToHom (rfl : (c.obj j).1 = (c.obj j).1)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma first_fillChain (K : SSet.{u}) {n m : ℕ}
    (c : ComposableArrows (SimplexCategory.Truncated n)ᵒᵖ m)
    (x : (restricted K n).obj (c.obj 0)) :
    (fillChain K c x).obj 0 = ⟨c.obj 0,x⟩ := by
  refine Sigma.ext (show ((fillChain K c x).obj 0).1 = c.obj 0 from rfl) ?_
  apply heq_of_eq
  change (restricted K n).map (c.map (𝟙 (0 : Fin (m+1)))) x = x
  rw [c.map_id, (restricted K n).map_id]
  rfl

private def chainEquiv (K : SSet.{u}) (n m : ℕ) :
    ComposableArrows (restricted K n).Elements m ≃
      Σ c : ComposableArrows (SimplexCategory.Truncated n)ᵒᵖ m, (restricted K n).obj (c.obj 0) where
  toFun c := ⟨baseChain c, (c.obj 0).2⟩
  invFun p := fillChain K p.1 p.2
  left_inv := fillChain_baseChain
  right_inv p := Sigma.ext (baseChain_fillChain K p.1 p.2)
    (Sigma.ext_iff.mp (first_fillChain K p.1 p.2)).2

private lemma chainEquiv_natural {K L : SSet.{u}} (f : K ⟶ L) (n m : ℕ)
    (c : ComposableArrows (restricted K n).Elements m) :
    chainEquiv L n m (((hocolimFunctor n).map f).app (op ⦋m⦌) c) =
      ⟨baseChain c, f.app ((SimplexCategory.Truncated.inclusion n).op.obj
        ((baseChain c).obj 0)) (c.obj 0).2⟩ := by
  rfl

private def hocolimComparison (n : ℕ) : hocolimFunctor.{u} n ⟶ 𝟭 SSet.{u} where
  app K := comparison K n
  naturality K L f := by
    apply NatTrans.ext
    funext a
    apply ConcreteCategory.hom_ext
    intro c
    let d : ComposableArrows (restricted K n).Elements a.unop.len := c
    let e : ComposableArrows (restricted L n).Elements a.unop.len := ((hocolimFunctor n).map f).app a c
    have h : firstVertexMap d = firstVertexMap e := rfl
    exact f.naturality_apply (firstVertexMap d).op (d.obj 0).2 |>.symm

private lemma map_hocolim_injective {K L : SSet.{u}} (f : K ⟶ L)
    (hf : ∀ a, Function.Injective (f.app a)) (n m : ℕ) :
    Function.Injective (((hocolimFunctor n).map f).app (op ⦋m⦌)) := by
  intro a b hab
  let a' := chainEquiv K n m a
  let b' := chainEquiv K n m b
  apply (chainEquiv K n m).injective
  change a' = b'
  have he := (chainEquiv_natural f n m a).symm.trans
    ((congrArg (chainEquiv L n m) hab).trans (chainEquiv_natural f n m b))
  change (⟨a'.1, f.app _ a'.2⟩ : Σ c : ComposableArrows
    (SimplexCategory.Truncated n)ᵒᵖ m, (restricted L n).obj (c.obj 0)) =
      ⟨b'.1, f.app _ b'.2⟩ at he
  generalize ha : a' = a'' at he ⊢
  generalize hb : b' = b'' at he ⊢
  obtain ⟨c,x⟩ := a''
  obtain ⟨d,y⟩ := b''
  have hcd := congrArg Sigma.fst he
  change c = d at hcd
  subst d
  have hxy := (Sigma.mk.inj_iff.mp he).2
  exact congrArg (Sigma.mk c) (hf _ (eq_of_heq hxy))

private lemma hocolim_mono {K L : SSet.{u}} (f : K ⟶ L) [Mono f] (n : ℕ) :
    Mono ((hocolimFunctor n).map f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro a
  rw [mono_iff_injective]
  obtain ⟨⟨m⟩⟩ := a
  exact map_hocolim_injective f
    (fun b => (mono_iff_injective (f.app b)).mp inferInstance) n m

private abbrev indexChains (n m : ℕ) :=
  ComposableArrows (SimplexCategory.Truncated n)ᵒᵖ m

private abbrev chainPoint {n m : ℕ} (c : indexChains n m) : SimplexCategoryᵒᵖ :=
  (SimplexCategory.Truncated.inclusion n).op.obj (c.obj 0)

private def evaluations (n m : ℕ) : SSet.{u} ⥤ Discrete (indexChains n m) ⥤ Type u where
  obj K := Discrete.functor (fun c : indexChains n m => K.obj (chainPoint c))
  map f := Discrete.natTrans (fun c => f.app (chainPoint c.as))

private def chainColimitIso (n m : ℕ) :
    evaluations.{u} n m ⋙ colim ≅ hocolimFunctor n ⋙
      (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋m⦌) := by
  refine NatIso.ofComponents (fun K => Types.coproductIso
    (fun c : indexChains n m => K.obj (chainPoint c)) ≪≫ (chainEquiv K n m).symm.toIso) ?_
  intro K L f
  apply colimit.hom_ext
  intro ⟨c⟩
  apply ConcreteCategory.hom_ext
  intro x
  let Z (A : SSet.{u}) := fun c : indexChains n m => A.obj (chainPoint c)
  have hmap : colimMap ((evaluations n m).map f) (Sigma.ι (Z K) c x) =
      Sigma.ι (Z L) c (f.app (chainPoint c) x) :=
    ConcreteCategory.congr_hom (ι_colimMap ((evaluations n m).map f) ⟨c⟩) x
  change (chainEquiv L n m).symm ((Types.coproductIso (Z L)).hom
    (colimMap ((evaluations n m).map f) (Sigma.ι (Z K) c x))) =
    ((hocolimFunctor n).map f).app (op ⦋m⦌)
      ((chainEquiv K n m).symm ((Types.coproductIso (Z K)).hom (Sigma.ι (Z K) c x)))
  have hi (A : SSet.{u}) (y : Z A c) :
      (Types.coproductIso (Z A)).hom (Sigma.ι (Z A) c y) = ⟨c,y⟩ :=
    ConcreteCategory.congr_hom (Types.coproductIso_ι_comp_hom (Z A) c) y
  rw [hmap, hi K x, hi L (f.app (chainPoint c) x)]
  apply (chainEquiv L n m).injective
  change chainEquiv L n m ((chainEquiv L n m).symm ⟨c, f.app _ x⟩) =
    chainEquiv L n m (((hocolimFunctor n).map f).app (op ⦋m⦌)
      ((chainEquiv K n m).symm ⟨c,x⟩))
  rw [Equiv.apply_symm_apply, chainEquiv_natural]
  have he := (chainEquiv K n m).apply_symm_apply ⟨c,x⟩
  exact (congrArg (fun p : Σ c : indexChains n m, K.obj (chainPoint c) =>
    (⟨p.1, f.app (chainPoint p.1) p.2⟩ : Σ c : indexChains n m, L.obj (chainPoint c))) he).symm

private lemma hocolim_preservesColimits (n : ℕ) :
    PreservesColimitsOfSize.{u,u} (hocolimFunctor.{u} n) := by
  apply preservesColimits_of_evaluation
  intro a
  obtain ⟨⟨m⟩⟩ := a
  letI : PreservesColimitsOfSize.{u,u} (evaluations.{u} n m) :=
    preservesColimits_of_evaluation _ (fun c =>
      inferInstanceAs (PreservesColimitsOfSize.{u,u}
        ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (chainPoint c.as))))
  exact preservesColimits_of_natIso (chainColimitIso n m)

open scoped ContinuousMap unitInterval Topology

private lemma cofan_homotopic {J : Type u} {X : J → TopCat.{u}} {A : Cofan X}
    (hA : IsColimit A) {T : TopCat.{u}} {f g : A.pt ⟶ T}
    (H : ∀ j, (A.inj j ≫ f).hom.Homotopic (A.inj j ≫ g).hom) :
    f.hom.Homotopic g.hom := by
  let p (j : J) := (H j).some
  let F (j : J) : X j ⟶ TopCat.of C(I,T) :=
    TopCat.ofHom (ContinuousMap.curry ⟨fun q => p j (q.2,q.1),
      (p j).continuous.comp (continuous_snd.prodMk continuous_fst)⟩)
  let q : A.pt ⟶ TopCat.of C(I,T) := hA.desc (Cofan.mk (TopCat.of C(I,T)) F)
  have hq (j : J) : A.inj j ≫ q = F j := hA.fac _ ⟨j⟩
  have eqEval (t : I) (a : A.pt ⟶ T)
      (ha : ∀ j (x : X j), p j (t,x) = a (A.inj j x)) : ∀ x, q x t = a x := by
    let et : TopCat.of C(I,T) ⟶ T := TopCat.ofHom
      ⟨fun f => f t, continuous_eval.comp (continuous_id.prodMk continuous_const)⟩
    have he : q ≫ et = a := by
      apply Cofan.IsColimit.hom_ext hA
      intro j
      rw [← Category.assoc, hq]
      apply ConcreteCategory.hom_ext
      exact ha j
    exact ConcreteCategory.congr_hom he
  exact ⟨⟨⟨fun p => q p.2 p.1, continuous_eval.comp
    ((q.hom.continuous.comp continuous_snd).prodMk continuous_fst)⟩,
    eqEval 0 f (fun j x => (p j).apply_zero x),
    eqEval 1 g (fun j x => (p j).apply_one x)⟩⟩

private lemma coproduct_isHE {J : Type u} {X Y : J → TopCat.{u}}
    {A : Cofan X} {B : Cofan Y} (hA : IsColimit A) (hB : IsColimit B)
    (f : A.pt ⟶ B.pt) (m : ∀ j, X j ⟶ Y j) (hm : ∀ j, A.inj j ≫ f = m j ≫ B.inj j)
    (he : ∀ j, IsHE (m j).hom) : IsHE f.hom := by
  let e (j : J) := (he j).choose
  let g := hB.desc (Cofan.mk A.pt (fun j => TopCat.ofHom (e j).invFun ≫ A.inj j))
  have hg (j : J) : B.inj j ≫ g = TopCat.ofHom (e j).invFun ≫ A.inj j :=
    hB.fac _ ⟨j⟩
  refine ⟨⟨f.hom,g.hom,?_,?_⟩,rfl⟩
  · apply cofan_homotopic hA (f := f ≫ g) (g := 𝟙 A.pt)
    intro j
    rw [← Category.assoc, hm, Category.assoc, hg, ← Category.assoc, Category.comp_id]
    have h := (ContinuousMap.Homotopic.refl (A.inj j).hom).comp (e j).left_inv
    rw [(he j).choose_spec, ContinuousMap.comp_id] at h
    exact h
  · apply cofan_homotopic hB (f := g ≫ f) (g := 𝟙 B.pt)
    intro j
    rw [← Category.assoc, hg, Category.assoc, hm, ← Category.assoc, Category.comp_id]
    have h := (ContinuousMap.Homotopic.refl (B.inj j).hom).comp (e j).right_inv
    rw [(he j).choose_spec, ContinuousMap.comp_id] at h
    exact h

private lemma comparison_coproduct (n : ℕ) {J : Type u} (X : J → SSet.{u})
    (h : ∀ j, IsHE (SSet.toTop.map (comparison (X j) n)).hom) :
    IsHE (SSet.toTop.map (comparison (∐ X) n)).hom := by
  letI := hocolim_preservesColimits.{u} n
  let F := hocolimFunctor.{u} n ⋙ SSet.toTop
  let E := SSet.toTop.{u}
  let A := Cofan.mk (F.obj (∐ X)) (fun j => F.map (Sigma.ι X j))
  let B := Cofan.mk (E.obj (∐ X)) (fun j => E.map (Sigma.ι X j))
  have hA : IsColimit A := isColimitCofanMkObjOfIsColimit F _ _ (coproductIsCoproduct X)
  have hB : IsColimit B := isColimitCofanMkObjOfIsColimit E _ _ (coproductIsCoproduct X)
  apply coproduct_isHE hA hB _ (fun j => E.map (comparison (X j) n)) _ h
  intro j
  change E.map ((hocolimFunctor n).map (Sigma.ι X j)) ≫ E.map (comparison (∐ X) n) =
    E.map (comparison (X j) n) ≫ E.map (Sigma.ι X j)
  exact (E.map_comp ((hocolimFunctor n).map (Sigma.ι X j)) (comparison (∐ X) n)).symm.trans
    ((congrArg E.map ((hocolimComparison n).naturality (Sigma.ι X j))).trans
      (E.map_comp (comparison (X j) n) (Sigma.ι X j)))

private lemma comparison_empty (X : SSet.{u}) (n : ℕ) (hX : X.HasDimensionLT 0) :
    IsHE (SSet.toTop.map (comparison X n)).hom := by
  letI := hocolim_preservesColimits.{u} n
  let hi := SSet.isInitialOfNotNonempty ((SSet.notNonempty_iff_hasDimensionLT_zero X).mpr hX)
  let hT := IsInitial.isInitialObj SSet.toTop X hi
  let hS := IsInitial.isInitialObj (hocolimFunctor n ⋙ SSet.toTop) X hi
  let e := hS.uniqueUpToIso hT
  exact ⟨(TopCat.homeoOfIso e).toHomotopyEquiv, congrArg TopCat.Hom.hom (hS.hom_ext _ _)⟩

private lemma skeleton_dim (K : SSet.{u}) (d : ℕ) : (K.skeleton d : SSet).HasDimensionLT d := by
  refine ⟨fun m hm => ?_⟩
  ext x
  simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
  by_contra hx
  have hx' := ((K.skeleton d).mem_degenerate_iff x).not.mp hx
  exact (not_lt_of_ge hm) ((K.mem_skeleton_obj_iff_of_nonDegenerate
    ⟨x.val, (K.mem_nonDegenerate_iff_notMem_degenerate _).mpr hx'⟩ d).mp x.property)

private lemma comparison_of_iso {X Y : SSet.{u}} (n : ℕ) (e : X ≅ Y)
    (h : IsHE (SSet.toTop.map (comparison X n)).hom) :
    IsHE (SSet.toTop.map (comparison Y n)).hom := by
  let F := hocolimFunctor.{u} n ⋙ SSet.toTop
  let e₀ := TopCat.homeoOfIso (F.mapIso e.symm)
  let e₁ := TopCat.homeoOfIso (SSet.toTop.mapIso e)
  refine ⟨(e₀.toHomotopyEquiv.trans h.choose).trans e₁.toHomotopyEquiv, ?_⟩
  have hnat : (hocolimFunctor n).map e.inv ≫ comparison X n = comparison Y n ≫ e.inv :=
    (hocolimComparison n).naturality e.inv
  have hc : ((hocolimFunctor n).map e.inv ≫ comparison X n) ≫ e.hom = comparison Y n :=
    (congrArg (fun f => f ≫ e.hom) hnat).trans
      ((Category.assoc _ _ _).trans (Iso.inv_hom_id e ▸ Category.comp_id _))
  have ht := congrArg SSet.toTop.map hc
  simp only [Functor.map_comp] at ht
  change (SSet.toTop.map e.hom).hom.comp (h.choose.toFun.comp (F.map e.inv).hom) = _
  rw [h.choose_spec]
  have ht' := congrArg (fun f => f ≫ SSet.toTop.map e.hom)
    (SSet.toTop.map_comp ((hocolimFunctor n).map e.inv) (comparison X n))
  exact congrArg TopCat.Hom.hom (ht'.symm.trans ht)

open SSet.relativeCellComplexOfMono

private lemma comparison_skeleton_induction
    (repr : ∀ (n d : ℕ), d ≤ n → IsHE (SSet.toTop.map (comparison (Δ[d] : SSet.{u}) n)).hom)
    (glue : ∀ {A B C P A' B' C' P' : SSet.{u}}
      {i : A ⟶ B} {j : A ⟶ C} {k : B ⟶ P} {l : C ⟶ P}
      {i' : A' ⟶ B'} {j' : A' ⟶ C'} {k' : B' ⟶ P'} {l' : C' ⟶ P'},
      IsPushout i j k l → IsPushout i' j' k' l' →
      ∀ (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') (p : P ⟶ P'),
      i ≫ b = a ≫ i' → j ≫ c = a ≫ j' → k ≫ p = b ≫ k' → l ≫ p = c ≫ l' →
      [Mono i] → [Mono i'] →
      IsHE (SSet.toTop.map a).hom → IsHE (SSet.toTop.map b).hom →
      IsHE (SSet.toTop.map c).hom → IsHE (SSet.toTop.map p).hom)
    (n : ℕ) (d : ℕ) (hd : d ≤ n + 1) (K : SSet.{u}) (hK : K.HasDimensionLT d) :
    IsHE (SSet.toTop.map (comparison K n)).hom := by
  induction d generalizing K with
  | zero => exact comparison_empty K n hK
  | succ d ih =>
    letI : K.HasDimensionLT (d + 1) := hK
    let F := hocolimFunctor.{u} n
    letI := hocolim_preservesColimits.{u} n
    let i := (⊥ : K.Subcomplex).ι
    have hsk (e : ℕ) : SSet.skeletonOfMono i e = K.skeleton e := by
      simp [i, SSet.skeletonOfMono, SSet.Subcomplex.range, Subfunctor.range_ι]
    have htop : SSet.skeletonOfMono i (d + 1) = ⊤ := by
      rw [hsk, SSet.Subcomplex.eq_top_iff_of_hasDimensionLT _ (d+1)]
      exact fun m hm _ _ => K.mem_skeleton _ hm
    have hp := (isPushout i d).flip
    letI : Mono (l i d) := by
      change Mono (Limits.Sigma.map (fun _ : Cell i d => (SSet.boundary.{u} d).ι))
      infer_instance
    letI : Mono (F.map (l i d)) := hocolim_mono (l i d) n
    apply comparison_of_iso n (SSet.Subcomplex.eqToIso htop ≪≫ SSet.Subcomplex.topIso K)
    apply glue (hp.map F) hp
      (comparison _ n) (comparison _ n) (comparison _ n) (comparison _ n)
      ((hocolimComparison n).naturality (l i d)) ((hocolimComparison n).naturality (t i d))
      ((hocolimComparison n).naturality (b i d)) ((hocolimComparison n).naturality (r i d))
    · apply comparison_coproduct
      intro j
      exact ih (by omega) _ inferInstance
    · apply comparison_coproduct
      intro j
      exact repr n d (by omega)
    · apply ih (by omega)
      rw [hsk]
      exact skeleton_dim K d

private lemma comparison_isHE (K : SSet.{u}) (n : ℕ) (hK : K.HasDimensionLE n) :
    IsHE (SSet.toTop.map (comparison K n)).hom := by
  apply comparison_skeleton_induction
    (fun n d hd => ⟨representableComparisonEquiv n d hd, rfl⟩)
    (fun hp hp' a b c p hi hj hk hl => pushout_isHE hp hp' a b c p hi hj hk hl)
    n (n + 1) (Nat.le_refl _) K hK

end CellRoute

end OMA.Mo176517

open OMA.S_mo_176517

theorem OMA.solution : type_of% @OMA.S_mo_176517.main := by
  intro K n hK
  letI : K.HasDimensionLE n := hK
  refine ⟨OMA.Mo176517.comparison_components K n, ?_⟩
  obtain ⟨e, he⟩ := OMA.Mo176517.CellRoute.comparison_isHE K n hK
  rw [← he]
  exact OMA.Mo176517.homotopyGroupMap_bijective_of_inverse e.toFun e.invFun
    e.left_inv.some e.right_inv.some
