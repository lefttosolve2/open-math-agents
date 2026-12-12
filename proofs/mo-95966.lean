import OMAStatements.S_mo_95966
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.CategoryTheory.Limits.Shapes.Images
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.Data.Finset.Order
import Mathlib.Data.Finset.Powerset

open OMA.S_mo_95966 CategoryTheory CategoryTheory.Limits
namespace Proof_S_mo_95966

universe u v
variable {C : Type v} [Category.{u} C] {α : Type u}

-- Iterating once for each proper inclusion of finite sets allows a monotone choice.
private lemma upper [PartialOrder α] [Nonempty α] [IsDirectedOrder α] :
    ∃ m : Finset α → α, Monotone m ∧ ∀ (S : Finset α) (i : α), i ∈ S → i ≤ m S := by
  classical
  choose b hb using (fun s : Finset α => s.exists_le)
  let a : ℕ → Finset α → α := Nat.rec b
    (fun _ f s => b (s ∪ s.powerset.image f))
  have dominates (n : ℕ) (S : Finset α) (i : α) (hi : i ∈ S) : i ≤ a n S := by
    cases n
    · exact hb _ _ hi
    · exact hb _ _ (Finset.mem_union_left _ hi)
  have step (n : ℕ) (S T : Finset α) (h : S ⊆ T) : a n S ≤ a (n+1) T :=
    hb _ _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨S,Finset.mem_powerset.mpr h,rfl⟩))
  have hm (S : Finset α) : Monotone (fun n => a n S) :=
    monotone_nat_of_le_succ (fun n => step n S S (Finset.Subset.refl _))
  refine ⟨fun S => a S.card S,?_,fun S => dominates _ S⟩
  intro S T h
  rcases eq_or_lt_of_le h with rfl | lt
  · exact le_rfl
  · exact (step S.card S T h).trans (hm T (Finset.card_lt_card lt))

-- The generators jointly factor through a mono only when the entire stage does.
private def Joint {I : Type u} {X : I → C} {U : C} (e : ∀ i, X i ⟶ U) : Prop :=
  ∀ (Y Z : C) (p : Y ⟶ Z), Mono p → ∀ (g : U ⟶ Z),
    (∀ i, Through (e i ≫ g) p) → Through g p

private lemma jointImage [HasPullbacks C] [HasImages C] (h : Unions C)
    {I : Type u} [Finite I] (X : I → C) {Y : C} (f : ∀ i, X i ⟶ Y) :
    ∃ (U : C) (m : U ⟶ Y) (e : ∀ i, X i ⟶ U),
      Mono m ∧ (∀ i, e i ≫ m = f i) ∧ Joint e := by
  obtain ⟨U,m,hm,he,hmin⟩ := h I (fun i => image (f i)) Y (fun i => image.ι (f i))
    (fun _ => inferInstance)
  unfold Through at he
  choose b hb using he
  let e (i : I) := factorThruImage (f i) ≫ b i
  have eq (i : I) : e i ≫ m = f i := by simp [e,hb]
  refine ⟨U,m,e,hm,eq,?_⟩
  intro W Z p hp g hg
  -- Pull back the tested mono along g, and use minimality of the union.
  have goal : Through m (pullback.fst g p ≫ m) := by
    apply hmin _ _ (by infer_instance)
    intro i
    obtain ⟨k,hk⟩ := hg i
    let F : MonoFactorisation (f i) := {
      I := pullback g p
      m := pullback.fst g p ≫ m
      e := pullback.lift (e i) k hk.symm
      fac := by rw [pullback.lift_fst_assoc,eq]
    }
    exact ⟨image.lift F,image.lift_fac F⟩
  obtain ⟨j,hj⟩ := goal
  have sec : j ≫ pullback.fst g p = 𝟙 U := by
    apply (cancel_mono m).mp
    rwa [Category.assoc,Category.id_comp]
  exact ⟨j ≫ pullback.snd g p,by rw [Category.assoc,← pullback.condition,← Category.assoc,
    sec,Category.id_comp]⟩

variable [PartialOrder α] {F : α ⥤ C}

private structure Stages (F : α ⥤ C) where
  bound : Finset α → α
  mono : Monotone bound
  le : ∀ S : Finset α, ∀ i : S, i.val ≤ bound S
  obj : Finset α → C
  inc : ∀ S, obj S ⟶ F.obj (bound S)
  inject : ∀ S, Mono (inc S)
  gen : ∀ S : Finset α, ∀ i : S, F.obj i.val ⟶ obj S
  fac : ∀ S i, gen S i ≫ inc S = F.map (homOfLE (le S i))
  joint : ∀ S, Joint (gen S)

-- At each bound retain only the union of the images of the indicated objects.
private lemma stages [HasPullbacks C] [HasImages C] (h : Unions C)
    [Nonempty α] [IsDirectedOrder α] (F : α ⥤ C) : Nonempty (Stages F) := by
  classical
  obtain ⟨m,hm,le⟩ := upper (α := α)
  let b (S : Finset α) (i : S) := le S i i.property
  choose U a e ha he hj using (fun S : Finset α =>
    jointImage h (fun i : S => F.obj i.val) (fun i => F.map (homOfLE (b S i))))
  exact ⟨⟨m,hm,b,U,a,ha,e,he,hj⟩⟩

variable (p : Stages F)

-- Maps between bounds restrict uniquely to maps between the corresponding unions.
private lemma lifts {S T : Finset α} (h : S ≤ T) :
    Through (p.inc S ≫ F.map (homOfLE (p.mono h))) (p.inc T) := by
  apply p.joint S _ _ _ (p.inject T)
  intro i
  refine ⟨p.gen T ⟨i.val,h i.property⟩,?_⟩
  rw [p.fac,← Category.assoc,p.fac,← F.map_comp,homOfLE_comp]

private noncomputable abbrev diagram : Finset α ⥤ C where
  obj := p.obj
  map f := (lifts p (leOfHom f)).choose
  map_id S := by
    let _ := p.inject S
    apply (cancel_mono (p.inc S)).mp
    rw [(lifts p (le_refl S)).choose_spec]
    change p.inc S ≫ F.map (𝟙 _) = 𝟙 _ ≫ p.inc S
    rw [F.map_id,Category.comp_id,Category.id_comp]
  map_comp {S T U} f g := by
    let _ := p.inject U
    apply (cancel_mono (p.inc U)).mp
    rw [(lifts p (leOfHom (f ≫ g))).choose_spec,Category.assoc,
      (lifts p (leOfHom g)).choose_spec,← Category.assoc,
      (lifts p (leOfHom f)).choose_spec,Category.assoc,← F.map_comp,homOfLE_comp]

private lemma inc_natural {S T : Finset α} (h : S ≤ T) :
    (diagram p).map (homOfLE h) ≫ p.inc T =
      p.inc S ≫ F.map (homOfLE (p.mono h)) := (lifts p h).choose_spec

private lemma gen_natural {S T : Finset α} (h : S ≤ T) (i : S) :
    p.gen S i ≫ (diagram p).map (homOfLE h) = p.gen T ⟨i.val,h i.property⟩ := by
  let _ := p.inject T
  apply (cancel_mono (p.inc T)).mp
  rw [Category.assoc,inc_natural,p.fac,← Category.assoc,p.fac,← F.map_comp,homOfLE_comp]

private lemma enough {S : Finset α} {Z : C} (k : Z ⟶ p.obj S) (hk : Mono k)
    (h : ∀ i : S, Through (p.gen S i) k) : IsIso k := by
  obtain ⟨g,hg⟩ := p.joint S _ _ k hk (𝟙 _) (fun i => by rw [Category.comp_id]; exact h i)
  exact ⟨g,(cancel_mono k).mp (by rw [Category.assoc,hg,Category.comp_id,Category.id_comp]),hg⟩

private lemma joins [DecidableEq α] : JoinDiagram (diagram p) := by
  constructor
  · intro Z k hk
    apply enough p k hk
    intro i
    exact (Finset.notMem_empty _ i.property).elim
  · intro S T Z k hk hs ht
    apply enough p k hk
    intro i
    rcases Finset.mem_union.mp i.property with hi | hi
    · obtain ⟨a,ha⟩ := hs
      refine ⟨p.gen S ⟨i,hi⟩ ≫ a,?_⟩
      rw [Category.assoc,ha,gen_natural]
    · obtain ⟨a,ha⟩ := ht
      refine ⟨p.gen T ⟨i,hi⟩ ≫ a,?_⟩
      rw [Category.assoc,ha,gen_natural]

private noncomputable def into (i : α) :
    yoneda.obj (F.obj i) ⟶ colimit (diagram p ⋙ yoneda) :=
  yoneda.map (p.gen {i} ⟨i,Finset.mem_singleton_self i⟩) ≫ colimit.ι (diagram p ⋙ yoneda) {i}

-- The singleton inclusion can also be computed through any stage containing i.
private lemma into_at (S : Finset α) (i : S) :
    into p i.val = yoneda.map (p.gen S i) ≫ colimit.ι (diagram p ⋙ yoneda) S := by
  let h : ({i.val} : Finset α) ≤ S := Finset.singleton_subset_iff.mpr i.property
  unfold into
  rw [← colimit.w (diagram p ⋙ yoneda) (homOfLE h),Functor.comp_map,
    ← Category.assoc,← yoneda.map_comp,gen_natural]

variable [DecidableEq α]

private lemma into_nat {i j : α} (f : i ⟶ j) :
    yoneda.map (F.map f) ≫ into p j = into p i := by
  let S : Finset α := {i,j}
  have hi : i ∈ S := by simp [S]
  have hj : j ∈ S := by simp [S]
  have e : F.map f ≫ p.gen S ⟨j,hj⟩ = p.gen S ⟨i,hi⟩ := by
    let _ := p.inject S
    apply (cancel_mono (p.inc S)).mp
    rw [Category.assoc,p.fac,p.fac,← F.map_comp]
    exact congrArg F.map (Subsingleton.elim _ _)
  rw [into_at p S ⟨j,hj⟩,into_at p S ⟨i,hi⟩,← Category.assoc,← yoneda.map_comp,e]

private noncomputable def forward : Cocone (F ⋙ yoneda) where
  pt := colimit (diagram p ⋙ yoneda)
  ι := {
    app := into p
    naturality := by
      intro i j f
      simp only [Functor.const_obj_obj,Functor.const_obj_map,Functor.comp_obj,Category.comp_id]
      exact into_nat p f
  }

private noncomputable def back : Cocone (diagram p ⋙ yoneda) where
  pt := colimit (F ⋙ yoneda)
  ι := {
    app := fun S => yoneda.map (p.inc S) ≫ colimit.ι (F ⋙ yoneda) (p.bound S)
    naturality := by
      intro S T f
      let h : S ≤ T := leOfHom f
      have hw := colimit.w (F ⋙ yoneda) (homOfLE (p.mono h))
      rw [Functor.comp_map] at hw
      simp only [Functor.const_obj_obj,Functor.const_obj_map,Functor.comp_obj,Category.comp_id]
      rw [Functor.comp_map,← Category.assoc,
        ← yoneda.map_comp,inc_natural p h,yoneda.map_comp,Category.assoc,hw]
  }

-- The two cocones give inverse maps. To check the composite at a finite
-- stage S, enlarge S by its own bound, which need not already lie in S.
private lemma compare : Nonempty (colimit (diagram p ⋙ yoneda) ≅ colimit (F ⋙ yoneda)) := by
  let a : colimit (diagram p ⋙ yoneda) ⟶ colimit (F ⋙ yoneda) := colimit.desc _ (back p)
  let b : colimit (F ⋙ yoneda) ⟶ colimit (diagram p ⋙ yoneda) := colimit.desc _ (forward p)
  have ha (S : Finset α) : colimit.ι (diagram p ⋙ yoneda) S ≫ a =
      yoneda.map (p.inc S) ≫ colimit.ι (F ⋙ yoneda) (p.bound S) := colimit.ι_desc (back p) S
  have hb (i : α) : colimit.ι (F ⋙ yoneda) i ≫ b = into p i := colimit.ι_desc (forward p) i
  refine ⟨⟨a,b,?_,?_⟩⟩
  · apply colimit.hom_ext
    intro S
    rw [← Category.assoc,ha,Category.assoc,hb,Category.comp_id]
    let T := insert (p.bound S) S
    have h : S ≤ T := Finset.subset_insert _ _
    let i : T := ⟨p.bound S,Finset.mem_insert_self _ _⟩
    have e : p.inc S ≫ p.gen T i = (diagram p).map (homOfLE h) := by
      let _ := p.inject T
      apply (cancel_mono (p.inc T)).mp
      rw [Category.assoc,p.fac,inc_natural]
    rw [into_at p T i,← Category.assoc,← yoneda.map_comp,e]
    exact colimit.w (diagram p ⋙ yoneda) (homOfLE h)
  · apply colimit.hom_ext
    intro i
    rw [← Category.assoc,hb,Category.comp_id]
    unfold into
    rw [Category.assoc,ha,← Category.assoc,← yoneda.map_comp,p.fac]
    exact colimit.w (F ⋙ yoneda) (homOfLE (p.le {i} ⟨i,Finset.mem_singleton_self _⟩))

end Proof_S_mo_95966

open Proof_S_mo_95966

theorem OMA.solution : type_of% @OMA.S_mo_95966.main := by
  classical
  intro C _ _ _ h J _ _ F
  obtain ⟨α,hα,hd,hn,K,hK⟩ := IsFiltered.exists_directed J
  obtain ⟨p⟩ := stages h (K ⋙ F)
  obtain ⟨e⟩ := compare p
  exact ⟨α,inferInstance,diagram p,inferInstance,joins p,⟨e ≪≫ Functor.Final.colimitIso K (F ⋙ yoneda)⟩⟩
