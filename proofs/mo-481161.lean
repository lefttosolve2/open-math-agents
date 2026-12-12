import OMAStatements.S_mo_481161

/-!
Formalization by Lozio, following Brian Day's graphic Fourier transform.
First descend a pairing along the Day universal arrow. The balancing
relations make the reverse pairing on the tensor product well defined,
and uniqueness for the same Kan extension checks the second composite.
The obstruction to inversion is independent of the kernel construction.
Mutual divisibility in the Cartesian product of sets gives embeddings
both ways, so that each frequency identifies the two objects.
-/

open CategoryTheory MonoidalCategory DayConvolution Opposite OMA.S_mo_481161
open scoped ExternalProduct

namespace Lozio

universe u

variable {C : Type u} [Category.{u} C]
    (K : Cᵒᵖ ⥤ Type u) (P : C ⥤ Type u) (D : Type u)

lemma slide {X Y : C} (f : X ⟶ Y) (p : P.obj X) (k : K.obj (op Y)) :
    sample K P Y (P.map f p) k = sample K P X p (K.map f.op k) :=
  Quot.sound ⟨X,Y,f,p,k,rfl,rfl⟩

def dual : C ⥤ Type u where
  obj X := K.obj (op X) → D
  map f := ↾fun t k => t (K.map f.op k)
  map_id := by
    intro X
    apply ConcreteCategory.hom_ext
    intro t
    funext k
    change t (K.map (𝟙 X).op k) = t k
    simp
  map_comp := by
    intro X Y Z f g
    apply ConcreteCategory.hom_ext
    intro t
    funext k
    change t (K.map (f ≫ g).op k) = t (K.map f.op (K.map g.op k))
    simp

def transpose : (Transform K P → D) ≃ (P ⟶ dual K D) where
  toFun t :=
    { app := fun X => ↾fun p k => t (sample K P X p k)
      naturality := by
        intro X Y f
        apply ConcreteCategory.hom_ext
        intro p
        funext k
        exact congrArg t (slide K P f p k) }
  invFun t := Quot.lift (fun a : Generator K P => t.app a.1 a.2.1 a.2.2) (by
    rintro a b ⟨X,Y,f,p,k,rfl,rfl⟩
    exact congrFun (ConcreteCategory.congr_hom (t.naturality f) p) k)
  left_inv t := by
    funext a
    refine Quot.inductionOn a ?_
    rintro ⟨X,p,k⟩
    rfl
  right_inv t := by
    apply NatTrans.ext
    funext X
    rfl

variable [MonoidalCategory C]
    (split : ∀ X Y : C, K.obj (op (X ⊗ Y)) ≃ K.obj (op X) × K.obj (op Y))
    (nat : ∀ {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y')
      (k : K.obj (op (X' ⊗ Y'))),
      split X Y (K.map (f ⊗ₘ g).op k) =
        (K.map f.op (split X' Y' k).1, K.map g.op (split X' Y' k).2))
    (Q : C ⥤ Type u)

include nat in
lemma pairing :
    ∃ t : P ⊠ Q ⟶ tensor C ⋙ dual K (Transform K P × Transform K Q),
      ∀ (X Y : C) (p : P.obj X) (q : Q.obj Y) (k : K.obj (op (X ⊗ Y))),
        t.app (X,Y) (p,q) k =
          (sample K P X p (split X Y k).1, sample K Q Y q (split X Y k).2) := by
  refine ⟨{ app := fun A => ↾fun z k =>
              (sample K P A.1 z.1 (split A.1 A.2 k).1,
               sample K Q A.2 z.2 (split A.1 A.2 k).2)
            naturality := ?_ }, fun _ _ _ _ _ => rfl⟩
  rintro ⟨X,Y⟩ ⟨X',Y'⟩ f
  apply ConcreteCategory.hom_ext
  rintro ⟨p,q⟩
  funext k
  change (sample K P X' (P.map f.1 p) (split X' Y' k).1,
          sample K Q Y' (Q.map f.2 q) (split X' Y' k).2) =
         (sample K P X p (split X Y (K.map (f.1 ⊗ₘ f.2).op k)).1,
          sample K Q Y q (split X Y (K.map (f.1 ⊗ₘ f.2).op k)).2)
  rw [slide, slide, nat]

variable [DayConvolution P Q]

noncomputable def universal :
    (Transform K (P ⊛ Q) → D) ≃ (P ⊠ Q ⟶ tensor C ⋙ dual K D) :=
  (transpose K (P ⊛ Q) D).trans
    (Functor.homEquivOfIsLeftKanExtension (P ⊛ Q) (unit P Q) (dual K D))

lemma universal_apply (t : Transform K (P ⊛ Q) → D)
    (X Y : C) (p : P.obj X) (q : Q.obj Y) (k : K.obj (op (X ⊗ Y))) :
    (universal K P D Q t).app (X,Y) (p,q) k =
      t (sample K (P ⊛ Q) (X ⊗ Y) ((unit P Q).app (X,Y) (p,q)) k) := rfl

def combine (a : Generator K P) (b : Generator K Q) : Transform K (P ⊛ Q) :=
  sample K (P ⊛ Q) (a.1 ⊗ b.1) ((unit P Q).app (a.1,b.1) (a.2.1,b.2.1))
    ((split a.1 b.1).symm (a.2.2,b.2.2))

include nat in
lemma combine_slide {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y')
    (p : P.obj X) (q : Q.obj Y) (k : K.obj (op X')) (l : K.obj (op Y')) :
    combine K P split Q ⟨X', P.map f p, k⟩ ⟨Y', Q.map g q, l⟩ =
      combine K P split Q ⟨X, p, K.map f.op k⟩ ⟨Y, q, K.map g.op l⟩ := by
  have hunit : (unit P Q).app (X',Y') (P.map f p, Q.map g q) =
      (P ⊛ Q).map (f ⊗ₘ g) ((unit P Q).app (X,Y) (p,q)) :=
    congrArg (fun t : P.obj X ⊗ Q.obj Y ⟶ (P ⊛ Q).obj (X' ⊗ Y') => t (p,q))
      (unit_naturality P Q f g)
  have hk : K.map (f ⊗ₘ g).op ((split X' Y').symm (k,l)) =
      (split X Y).symm (K.map f.op k, K.map g.op l) := by
    apply (split X Y).injective
    rw [nat, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [combine, hunit, slide, hk]

include nat in
lemma descend :
    ∃ r : Transform K P × Transform K Q → Transform K (P ⊛ Q),
      ∀ a b, r (Quot.mk (Slide K P) a, Quot.mk (Slide K Q) b) = combine K P split Q a b := by
  have hQ : ∀ a b b', Slide K Q b b' → combine K P split Q a b = combine K P split Q a b' := by
    rintro ⟨X,p,k⟩ b b' ⟨Y,Y',g,q,l,rfl,rfl⟩
    simpa using combine_slide K P split nat Q (𝟙 X) g p q k l
  have hP : ∀ a a' b, Slide K P a a' → combine K P split Q a b = combine K P split Q a' b := by
    rintro a a' ⟨Y,q,l⟩ ⟨X,X',f,p,k,rfl,rfl⟩
    simpa using combine_slide K P split nat Q f (𝟙 Y) p q k l
  exact ⟨fun z => Quot.lift₂ (combine K P split Q) hQ hP z.1 z.2, fun _ _ => rfl⟩

lemma mutualEmbedding {A B X Y : Type u} (e : A × X ≃ B) (d : B × Y ≃ A) :
    Nonempty (A ↪ B) := by
  by_cases h : Nonempty A
  · obtain ⟨a⟩ := h
    let x := (e.symm (d.symm a).1).2
    exact ⟨⟨fun z => e (z,x), fun _ _ he => congrArg Prod.fst (e.injective he)⟩⟩
  · exact ⟨⟨fun a => False.elim (h ⟨a⟩), fun a => False.elim (h ⟨a⟩)⟩⟩

end Lozio

open Lozio

theorem OMA.solution : type_of% @OMA.S_mo_481161.main := by
  intro C _ _
  constructor
  · intro K split nat
    have hex (P Q : C ⥤ Type _) [DayConvolution P Q] : ∃ e, Formula K split P Q e := by
      obtain ⟨t, ht⟩ := pairing K P split nat Q
      obtain ⟨s, hs⟩ := (universal K P _ Q).surjective t
      obtain ⟨r, hr⟩ := descend K P split nat Q
      have hs' (X Y : C) (p : P.obj X) (q : Q.obj Y) (k : K.obj (op (X ⊗ Y))) :
          s (sample K (P ⊛ Q) (X ⊗ Y) ((unit P Q).app (X,Y) (p,q)) k) =
            (sample K P X p (split X Y k).1, sample K Q Y q (split X Y k).2) := by
        rw [← universal_apply K P _ Q s X Y p q k, hs, ht]
      have hi : Function.LeftInverse r s := by
        suffices h : r ∘ s = id from fun x => congrFun h x
        apply (universal K P _ Q).injective
        apply NatTrans.ext
        funext A
        rcases A with ⟨X,Y⟩
        apply ConcreteCategory.hom_ext
        rintro ⟨p,q⟩
        funext k
        rw [universal_apply, universal_apply, Function.comp_apply, hs']
        unfold sample
        rw [hr]
        simp only [combine, Prod.mk.eta, Equiv.symm_apply_apply, sample]
        rfl
      have hj : Function.RightInverse r s := by
        rintro ⟨a,b⟩
        refine Quot.inductionOn a ?_
        rintro ⟨X,p,k⟩
        refine Quot.inductionOn b ?_
        rintro ⟨Y,q,l⟩
        rw [hr]
        simp only [combine, hs', Equiv.apply_symm_apply]
        rfl
      exact ⟨⟨s,r,hi,hj⟩, hs'⟩
    refine ⟨⟨?_, ?_⟩, hex, ?_⟩
    · intro P Q h
      exact ⟨((fourier K).mapIso h).toEquiv⟩
    · intro P Q _
      obtain ⟨e, _⟩ := hex P Q
      exact ⟨e⟩
    · intro P Q R S _ _ f g e e' he he'
      let a : Transform K (P ⊛ Q) → Transform K R × Transform K S :=
        fun z => e' ((fourier K).map (DayConvolution.map f g) z)
      let b : Transform K (P ⊛ Q) → Transform K R × Transform K S :=
        fun z => ((fourier K).map f (e z).1, (fourier K).map g (e z).2)
      suffices h : a = b from fun z => congrFun h z
      apply (universal K P _ Q).injective
      apply NatTrans.ext
      funext A
      rcases A with ⟨X,Y⟩
      apply ConcreteCategory.hom_ext
      rintro ⟨p,q⟩
      funext k
      have hm : (DayConvolution.map f g).app (X ⊗ Y) ((unit P Q).app (X,Y) (p,q)) =
          (unit R S).app (X,Y) (f.app X p,g.app Y q) :=
        congrArg (fun t : P.obj X ⊗ Q.obj Y ⟶ (R ⊛ S).obj (X ⊗ Y) => t (p,q))
          (unit_app_map_app f g X Y)
      rw [universal_apply, universal_apply]
      change e' (sample K (R ⊛ S) (X ⊗ Y)
        ((DayConvolution.map f g).app (X ⊗ Y) ((unit P Q).app (X,Y) (p,q))) k) = _
      unfold Formula at he he'
      unfold b
      rw [hm, he', he]
      rfl
  · intro I T hT hSep A B X Y _ _ hB hA
    apply hSep
    intro i
    obtain ⟨f⟩ := (hT i).2 A X
    obtain ⟨g⟩ := (hT i).2 B Y
    obtain ⟨b⟩ := (hT i).1 _ _ hB
    obtain ⟨a⟩ := (hT i).1 _ _ hA
    obtain ⟨u⟩ := mutualEmbedding (f.symm.trans b) (g.symm.trans a)
    obtain ⟨v⟩ := mutualEmbedding (g.symm.trans a) (f.symm.trans b)
    exact Function.Embedding.antisymm u v
