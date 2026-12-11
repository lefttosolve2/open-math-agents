import OMAStatements.S_mo_509689

/-!
The source category has a central object, a large family of leaves, and two
arrows to each tip. The two composites from a leaf to a tip coincide exactly
when their indices differ. In a lucid presheaf, two distinct central elements
can restrict equally at only a small family of leaves. This confines witnesses
that might separate all the distinct pairs to a small set. A covariant
representable then detects an arrow equality that the proposed unit creates.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_509689

namespace LucidObstruction

inductive Object : Type 1
  | leaf (i : Type)
  | center
  | tip (i : Type)

def Allowed : Object → Object → Bool → Prop
  | .leaf i, .leaf j, b => i = j ∧ b = false
  | .leaf _, .center, b => b = false
  | .leaf i, .tip j, b => i = j ∨ b = false
  | .center, .center, b => b = false
  | .center, .tip _, _ => True
  | .tip i, .tip j, b => i = j ∧ b = false
  | _, _, _ => False

def Arrow (X Y : Object) : Type := {b : Bool // Allowed X Y b}

noncomputable def restrictCode (X Y : Object) (b : Bool) : Bool := by
  classical
  exact match X, Y with
    | .leaf i, .tip j => if i = j then b else false
    | _, _ => b

lemma restrict_allowed {X Y : Object} (f : Arrow X Y) : restrictCode X Y f.val = f.val := by
  classical
  rcases f with ⟨b, hb⟩
  cases X <;> cases Y <;> dsimp [Allowed] at hb <;> simp_all [restrictCode]
  intro ht
  rcases hb with hi | hf
  · exact hi
  · simp [ht] at hf

def identity (X : Object) : Arrow X X := ⟨false, by cases X <;> simp [Allowed]⟩

noncomputable def compose {X Y Z : Object} (f : Arrow X Y) (g : Arrow Y Z) : Arrow X Z := by
  classical
  refine ⟨restrictCode X Z (f.val || g.val), ?_⟩
  rcases f with ⟨b, fb⟩
  rcases g with ⟨c, gc⟩
  cases X <;> cases Y <;> cases Z <;> dsimp [Allowed] at fb gc ⊢ <;>
    simp_all [restrictCode] <;> tauto

lemma compose_assoc {W X Y Z : Object} (f : Arrow W X) (g : Arrow X Y) (h : Arrow Y Z) :
    compose (compose f g) h = compose f (compose g h) := by
  classical
  apply Subtype.ext
  rcases f with ⟨a, fa⟩
  rcases g with ⟨b, gb⟩
  rcases h with ⟨c, hc⟩
  cases W <;> cases X <;> cases Y <;> cases Z <;>
    dsimp [Allowed] at fa gb hc <;> simp_all [compose, restrictCode]

noncomputable instance : Category.{0} Object where
  Hom := Arrow
  id := identity
  comp := compose
  id_comp f := by apply Subtype.ext; simpa [compose, identity] using restrict_allowed f
  comp_id f := by apply Subtype.ext; simpa [compose, identity] using restrict_allowed f
  assoc := compose_assoc

def enter (i : Type) : Object.leaf i ⟶ Object.center := ⟨false, rfl⟩

def leave (j : Type) (b : Bool) : Object.center ⟶ Object.tip j := ⟨b, trivial⟩

lemma composites_equal {i j : Type} (h : i ≠ j) :
    enter i ≫ leave j false = enter i ≫ leave j true := by
  apply Subtype.ext
  simp [CategoryStruct.comp, compose, restrictCode, h]

lemma composites_different (i : Type) :
    enter i ≫ leave i false ≠ enter i ≫ leave i true := by
  intro h
  have h' := congrArg Subtype.val h
  simp [enter, leave, CategoryStruct.comp, compose, restrictCode] at h'

lemma leaf_arrow {i : Type} {Y : Object} (h : Y ≠ Object.leaf i) (f : Object.leaf i ⟶ Y) :
    ∃ g : Object.center ⟶ Y, f = enter i ≫ g := by
  cases Y with
  | leaf j =>
    exact False.elim (h (congrArg Object.leaf f.property.1.symm))
  | center =>
    refine ⟨𝟙 _, ?_⟩
    rw [Category.comp_id]
    exact Subtype.ext f.property
  | tip j =>
    refine ⟨leave j f.val, Subtype.ext ?_⟩
    simpa [CategoryStruct.comp, compose, enter, leave] using (restrict_allowed f).symm

lemma center_arrow (f : Object.center ⟶ Object.center) : f = 𝟙 _ :=
  Subtype.ext f.property

lemma no_tip_arrow {j : Type} {Y : Object} (h : Y ≠ Object.tip j) (f : Object.tip j ⟶ Y) : False := by
  cases Y with
  | leaf i => exact f.property
  | center => exact f.property
  | tip k => exact h (congrArg Object.tip f.property.1.symm)

abbrev Presheaf := Objectᵒᵖ ⥤ Type

structure Generators (P : Presheaf) where
  Index : Type
  atObject : Index → Object
  element : ∀ i, P.obj (op (atObject i))
  covers : ∀ (X : Object) (x : P.obj (op X)),
    ∃ (i : Index) (f : X ⟶ atObject i), P.map f.op (element i) = x

lemma petty_generators {P : Presheaf} (h : IsPetty P) : Nonempty (Generators P) := by
  classical
  rcases h with ⟨I, A, hc, π, ⟨hπ⟩⟩
  let U : I → Presheaf := fun i ↦ yoneda.obj (A i)
  let : HasCoproduct U := hc
  let ι (i : I) : U i ⟶ P := Sigma.ι U i ≫ π
  refine ⟨⟨I, A, fun i ↦ yonedaEquiv (ι i), ?_⟩⟩
  intro X x
  let E := (evaluation Objectᵒᵖ (Type 0)).obj (op X)
  let V (i : I) := E.obj (U i)
  let e : (Σ i, V i) ≅ E.obj (∐ U) :=
    (Types.coproductIso V).symm.trans (PreservesCoproduct.iso E U).symm
  have hᵢ (i : I) (f : X ⟶ A i) : e.hom ⟨i, f⟩ = (Sigma.ι U i).app (op X) f := by
    have he : (↾fun y : V i ↦ (⟨i, y⟩ : Σ j, V j)) ≫ e.hom = E.map (Sigma.ι U i) := by
      change (↾fun y : V i ↦ (⟨i, y⟩ : Σ j, V j)) ≫
        ((Types.coproductIso V).inv ≫ sigmaComparison E U) = _
      rw [← Category.assoc, Types.coproductIso_mk_comp_inv V i, ι_comp_sigmaComparison]
    exact ConcreteCategory.congr_hom he f
  have hsur := (CategoryTheory.epi_iff_surjective (π.app (op X))).1
    ((NatTrans.epi_iff_epi_app π).1 (RegularEpi.epi π hπ) (op X))
  obtain ⟨y, hy⟩ := hsur x
  rcases (isIso_iff_bijective e.hom).1 inferInstance |>.surjective y with ⟨⟨i, f⟩, hf⟩
  refine ⟨i, f, ?_⟩
  rw [yonedaEquiv_naturality]
  change (ι i).app (op X) (𝟙 X ≫ f) = x
  rw [Category.id_comp]
  change π.app (op X) ((Sigma.ι U i).app (op X) f) = x
  rw [← hᵢ i f, hf, hy]

lemma yoneda_petty (X : Object) : IsPetty (yoneda.obj X) := by
  let U : Unit → Presheaf := fun _ ↦ yoneda.obj X
  let e : (∐ U) ≅ yoneda.obj X := coproductUniqueIso U
  exact ⟨Unit, fun _ ↦ X, inferInstance, e.hom, ⟨RegularEpi.ofIso e⟩⟩

lemma leaf_covered {P : Presheaf} (g : Generators P) {i : Type}
    (hi : ∀ j, g.atObject j ≠ Object.leaf i) (p : P.obj (op (Object.leaf i))) :
    ∃ z : P.obj (op Object.center), P.map (enter i).op z = p := by
  obtain ⟨j, f, hf⟩ := g.covers _ p
  obtain ⟨k, rfl⟩ := leaf_arrow (hi j) f
  refine ⟨P.map k.op (g.element j), ?_⟩
  rw [← P.map_comp_apply]
  exact hf

lemma tip_generated {P : Presheaf} (g : Generators P) {i : Type}
    (p : P.obj (op (Object.tip i))) : ∃ j, g.atObject j = Object.tip i := by
  classical
  obtain ⟨j, f, _⟩ := g.covers _ p
  exact ⟨j, not_not.mp (fun hn ↦ no_tip_arrow hn f)⟩

lemma small_leaf_agreement {R : Presheaf} (hR : IsLucid R)
    {p q : R.obj (op Object.center)} (hpq : p ≠ q) :
    Small.{0} {i : Type // R.map (enter i).op p = R.map (enter i).op q} := by
  classical
  let α : yoneda.obj Object.center ⟶ R := yonedaEquiv.symm p
  let β : yoneda.obj Object.center ⟶ R := yonedaEquiv.symm q
  obtain ⟨hlim, hE⟩ := hR.2 _ α β (yoneda_petty Object.center)
  let E := equalizer α β
  obtain ⟨g⟩ := petty_generators hE
  have noCenter (x : E.obj (op Object.center)) : False := by
    let z : Object.center ⟶ Object.center := (equalizer.ι α β).app (op Object.center) x
    have he := ConcreteCategory.congr_hom
      (NatTrans.congr_app (equalizer.condition α β) (op Object.center)) x
    change R.map z.op p = R.map z.op q at he
    rw [center_arrow z, op_id, R.map_id] at he
    exact hpq he
  have toLeaf (i : Type) (hi : R.map (enter i).op p = R.map (enter i).op q) :
      E.obj (op (Object.leaf i)) := by
    have he : yoneda.map (enter i) ≫ α = yoneda.map (enter i) ≫ β := by
      apply yonedaEquiv.injective
      rw [← yonedaEquiv_naturality, ← yonedaEquiv_naturality]
      simpa [α, β] using hi
    exact (equalizer.lift (yoneda.map (enter i)) he).app (op (Object.leaf i)) (𝟙 _)
  have cover (i : {i : Type // R.map (enter i).op p = R.map (enter i).op q}) :
      ∃ j, g.atObject j = Object.leaf i.val := by
    by_contra! hn
    obtain ⟨z, _⟩ := leaf_covered g hn (toLeaf i.val i.property)
    exact noCenter z
  apply small_of_injective (f := fun i ↦ Classical.choose (cover i))
  intro i j hij
  apply Subtype.ext
  apply Object.leaf.inj
  change Classical.choose (cover i) = Classical.choose (cover j) at hij
  rw [← Classical.choose_spec (cover i), hij, Classical.choose_spec (cover j)]

theorem identifies_a_composite (L : Object ⥤ LucidPresheaf Object) :
    ∃ i : Type, L.map (enter i ≫ leave i false) = L.map (enter i ≫ leave i true) := by
  classical
  by_contra! h
  let F := L ⋙ ObjectProperty.ι (fun P : Presheaf ↦ IsLucid P)
  let P := F.obj Object.center
  let R (j : Type) := F.obj (Object.tip j)
  let s (i : Type) := F.map (enter i)
  let f (j : Type) : P ⟶ R j := F.map (leave j false)
  let g (j : Type) : P ⟶ R j := F.map (leave j true)
  have unequal (j : Type) : s j ≫ f j ≠ s j ≫ g j := by
    intro he
    apply h j
    apply ObjectProperty.hom_ext
    change F.map (enter j ≫ leave j false) = F.map (enter j ≫ leave j true)
    simpa only [F.map_comp] using he
  have cross {i j : Type} (hij : i ≠ j) : s i ≫ f j = s i ≫ g j := by
    simpa only [F.map_comp] using congrArg F.map (composites_equal hij)
  obtain ⟨gen⟩ := petty_generators (L.obj Object.center).property.1
  let Point := Σ X : Object, P.obj (op X)
  let ImageAt (i : Type) (w : Point) : Prop :=
    ∃ t, (s i).app (op w.1) t = w.2
  let Distinguishes (j : Type) (w : Point) : Prop :=
    ImageAt j w ∧ (f j).app (op w.1) w.2 ≠ (g j).app (op w.1) w.2
  have equality_at {i j : Type} (hij : i ≠ j) (w : Point) (hw : ImageAt i w) :
      (f j).app (op w.1) w.2 = (g j).app (op w.1) w.2 := by
    obtain ⟨t, ht⟩ := hw
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app (cross hij) (op w.1)) t
    change (f j).app (op w.1) ((s i).app (op w.1) t) =
      (g j).app (op w.1) ((s i).app (op w.1) t) at he
    rwa [ht] at he
  have unique {i j : Type} {w : Point} (hi : Distinguishes i w) (hj : Distinguishes j w) :
      i = j := by
    by_contra hij
    exact hj.2 (equality_at hij w hi.1)
  have witness (j : Type) : ∃ w : Point, Distinguishes j w := by
    by_contra hn
    apply unequal j
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro t
    by_contra he
    exact hn ⟨⟨X.unop, (s j).app X t⟩, ⟨t, rfl⟩, he⟩
  let Active := {p : P.obj (op Object.center) //
    ∃ j : Type, (f j).app (op Object.center) p ≠ (g j).app (op Object.center) p}
  let selected (p : Active) := Classical.choose p.property
  let Collision (p : Active) := {i : Type //
    (R (selected p)).map (enter i).op ((f (selected p)).app (op Object.center) p.val) =
    (R (selected p)).map (enter i).op ((g (selected p)).app (op Object.center) p.val)}
  have : ∀ p : Active, Small.{0} (Collision p) := fun p ↦
    small_leaf_agreement (L.obj (Object.tip (selected p))).property (Classical.choose_spec p.property)
  let Observation := Unit ⊕ (gen.Index ⊕ (Σ p : Active, Collision p))
  let observed : Observation → Object :=
    fun
    | .inl _ => .center
    | .inr (.inl k) => gen.atObject k
    | .inr (.inr v) => .leaf v.2.val
  let Located := Σ k : Observation, P.obj (op (observed k))
  let point (x : Located) : Point := ⟨observed x.1, x.2⟩
  have confined (j : Type) (hj : ∀ p : Active, selected p ≠ j) (w : Point)
      (hw : Distinguishes j w) : ∃ k : Observation, observed k = w.1 := by
    rcases w with ⟨X, value⟩
    by_cases hx : ∃ k, gen.atObject k = X
    · obtain ⟨k, hk⟩ := hx
      exact ⟨Sum.inr (Sum.inl k), hk⟩
    cases X with
    | center => exact ⟨Sum.inl (), rfl⟩
    | tip i => exact (hx (tip_generated gen value)).elim
    | leaf i =>
      obtain ⟨p, hp⟩ := leaf_covered gen (not_exists.mp hx) value
      have naturalAt (k : Type) (τ : P ⟶ R k) :
          τ.app (op (Object.leaf i)) value =
            (R k).map (enter i).op (τ.app (op Object.center) p) := by
        rw [← hp]
        exact NatTrans.naturality_apply τ (enter i).op p
      have hdiff : (f j).app (op Object.center) p ≠ (g j).app (op Object.center) p := by
        intro he
        apply hw.2
        change (f j).app (op (Object.leaf i)) value = (g j).app (op (Object.leaf i)) value
        rw [naturalAt j (f j), naturalAt j (g j), he]
      let p₀ : Active := ⟨p, j, hdiff⟩
      have he := equality_at (Ne.symm (hj p₀)) ⟨Object.leaf i, value⟩ hw.1
      change (f (selected p₀)).app (op (Object.leaf i)) value =
        (g (selected p₀)).app (op (Object.leaf i)) value at he
      rw [naturalAt _ (f _), naturalAt _ (g _)] at he
      exact ⟨Sum.inr (Sum.inr ⟨p₀, ⟨i, he⟩⟩), rfl⟩
  let LocatedWitness := {x : Located // ∃ j, Distinguishes j (point x)}
  let readIndex : Active ⊕ LocatedWitness → Type :=
    Sum.elim selected (fun x ↦ Classical.choose x.property)
  have sur : Function.Surjective readIndex := by
    intro j
    by_cases hj : ∃ p : Active, selected p = j
    · obtain ⟨p, hp⟩ := hj
      exact ⟨Sum.inl p, hp⟩
    obtain ⟨⟨X, value⟩, hw⟩ := witness j
    obtain ⟨k, hk⟩ := confined j (not_exists.mp hj) ⟨X, value⟩ hw
    change observed k = X at hk
    subst X
    let x : LocatedWitness := ⟨⟨k, value⟩, j, hw⟩
    exact ⟨Sum.inr x, unique (Classical.choose_spec x.property) hw⟩
  exact not_small_type.{0,0} (small_of_surjective sur)

universe v u

lemma sets_have_colimits (Φ : WeightClass.{v, u}) :
    HasWeightedColimitsOfClass (C := Type (max 1 (max u v))) Φ := by
  intro W _
  let := W.category
  intro V
  infer_instance

end LucidObstruction

open LucidObstruction

universe v u

theorem LucidObstruction.impossible : ¬ (type_of% @OMA.S_mo_509689.main.{v, u}) := by
  intro h
  obtain ⟨Φ, hΦ⟩ := h
  obtain ⟨L, hL⟩ := hΦ Object
  obtain ⟨i, hi⟩ := identifies_a_composite L
  let r := enter i ≫ leave i false
  let s := enter i ≫ leave i true
  let Y := coyoneda.obj (op (Object.leaf i)) ⋙ uliftFunctor.{max 1 (max u v),0}
  let T := restrict (D := Type (max 1 (max u v))) Φ L
  letI : T.IsEquivalence := hL.2 (sets_have_colimits Φ)
  let G := (T.objPreimage Y).obj
  let e : L ⋙ G ≅ Y := T.objObjPreimageIso Y
  have hG : (L ⋙ G).map r = (L ⋙ G).map s := congrArg G.map hi
  have hY : Y.map r = Y.map s := by
    apply (cancel_epi (e.hom.app (Object.leaf i))).mp
    rw [← e.hom.naturality, ← e.hom.naturality, hG]
  let x : Y.obj (Object.leaf i) :=
    (ULift.up (𝟙 (Object.leaf i)) : ULift.{max 1 (max u v)} (Object.leaf i ⟶ Object.leaf i))
  have hₓ : Y.map r x = Y.map s x := ConcreteCategory.congr_hom hY x
  have he := congrArg (fun z : ULift.{max 1 (max u v)} (Object.leaf i ⟶ Object.tip i) ↦ z.down) hₓ
  change 𝟙 (Object.leaf i) ≫ r = 𝟙 (Object.leaf i) ≫ s at he
  exact composites_different i (by simpa only [Category.id_comp] using he)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509689.main) :=
  LucidObstruction.impossible
