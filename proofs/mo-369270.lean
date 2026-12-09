import OMAStatements.S_mo_369270

/-! Independent concrete PartOrd factorization systems.
Source: Tim Campion, MO369270; statement @harryxo PR139848.
Mathlib: Johan Commelin (PartOrd), Joël Riou (factorization/retract argument),
Jack McKoen (stability under retracts), and the Mathlib contributors.
-/

open CategoryTheory CategoryTheory.MorphismProperty

namespace D8Poset

universe d8p

def Surj : MorphismProperty PartOrd.{d8p} := fun _ _ f => Function.Surjective f

def Emb : MorphismProperty PartOrd.{d8p} := fun _ _ f =>
  ∀ ⦃x y⦄, f x ≤ f y → x ≤ y

lemma emb_inj {X Y : PartOrd.{d8p}} {m : X ⟶ Y} (hm : Emb m) : Function.Injective m := by
  intro x y h
  exact le_antisymm (hm h.le) (hm h.ge)

lemma unique_diagonal {A B X Y : PartOrd.{d8p}} {e : A ⟶ B} {m : X ⟶ Y}
    (he : Surj e) (hm : Emb m) {f : A ⟶ X} {g : B ⟶ Y}
    (sq : CommSq f e m g) : ∃! d : B ⟶ X, e ≫ d = f ∧ d ≫ m = g := by
  classical
  let s : B → A := fun b => Classical.choose (he b)
  have hs : ∀ b, e (s b) = b := fun b => Classical.choose_spec (he b)
  have hc : ∀ a, m (f a) = g (e a) := fun a =>
    congrArg (fun q : A ⟶ Y => q a) sq.w
  let l : B → X := fun b => f (s b)
  have hl : ∀ b, m (l b) = g b := fun b =>
    (hc (s b)).trans (congrArg g (hs b))
  let d : B ⟶ X := PartOrd.ofHom {
    toFun := l
    monotone' := by
      intro b c hbc
      apply hm
      rw [hl, hl]
      exact g.hom.monotone hbc }
  have hdleft : e ≫ d = f := by
    apply PartOrd.ext
    intro a
    apply emb_inj hm
    change m (l (e a)) = m (f a)
    rw [hl, hc]
  have hdright : d ≫ m = g := by
    apply PartOrd.ext
    exact hl
  refine ⟨d, ⟨hdleft, hdright⟩, ?_⟩
  intro d' hd'
  apply PartOrd.ext
  intro b
  apply emb_inj hm
  exact (congrArg (fun q : B ⟶ Y => q b) hd'.2).trans (hl b).symm

lemma lifting {A B X Y : PartOrd.{d8p}} (e : A ⟶ B) (m : X ⟶ Y)
    (he : Surj e) (hm : Emb m) : HasLiftingProperty e m := by
  constructor
  intro f g sq
  obtain ⟨d, hd, _⟩ := unique_diagonal he hm sq
  exact CommSq.HasLift.mk' ⟨d, hd.1, hd.2⟩

instance surj_retracts : Surj.IsStableUnderRetracts where
  of_retract {X Y Z W f g} h hg := by
    intro y
    obtain ⟨z, hz⟩ := hg (h.i.right y)
    refine ⟨h.r.left z, ?_⟩
    calc
      f (h.r.left z) = h.r.right (g z) :=
        congrArg (fun q : Z ⟶ Y => q z) h.r_w
      _ = h.r.right (h.i.right y) := congrArg h.r.right hz
      _ = y := congrArg (fun q : Y ⟶ Y => q y) h.retract_right

instance emb_retracts : Emb.IsStableUnderRetracts where
  of_retract {X Y Z W f g} h hg := by
    intro x y hxy
    have hc : ∀ a, g (h.i.left a) = h.i.right (f a) := fun a =>
      congrArg (fun q : X ⟶ W => q a) h.i_w
    have ht : g (h.i.left x) ≤ g (h.i.left y) := by
      rw [hc, hc]
      exact h.i.right.hom.monotone hxy
    have hr := h.r.left.hom.monotone (hg ht)
    have hret : ∀ a, h.r.left (h.i.left a) = a := fun a =>
      congrArg (fun q : X ⟶ X => q a) h.retract_left
    simpa only [hret] using hr

noncomputable def image_factor {A B : PartOrd.{d8p}} (f : A ⟶ B) :
    MapFactorizationData Surj Emb f where
  Z := PartOrd.of (Set.range f)
  i := PartOrd.ofHom {
    toFun := fun a => ⟨f a, ⟨a, rfl⟩⟩
    monotone' := f.hom.monotone }
  p := PartOrd.ofHom {
    toFun := Subtype.val
    monotone' := fun _ _ h => h }
  fac := by apply PartOrd.ext; intro a; rfl
  hi := by
    rintro ⟨b, a, rfl⟩
    exact ⟨a, rfl⟩
  hp := by intro x y h; exact h

structure Flat (B : Type*) where
  val : B

instance {B : Type*} : PartialOrder (Flat B) where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

def includeMap (A B : PartOrd.{d8p}) : A ⟶ PartOrd.of (A ⊕ Flat B) :=
  PartOrd.ofHom {
    toFun := Sum.inl
    monotone' := fun _ _ h => Sum.inl_le_inl_iff.mpr h }

lemma include_llp (A B : PartOrd.{d8p}) : Surj.llp (includeMap A B) := by
  classical
  intro X Y p hp
  constructor
  intro f g sq
  let s : B → X := fun b => Classical.choose (hp (g (Sum.inr ⟨b⟩)))
  have hs : ∀ b, p (s b) = g (Sum.inr ⟨b⟩) := fun b =>
    Classical.choose_spec (hp (g (Sum.inr ⟨b⟩)))
  let l : A ⊕ Flat B → X := Sum.elim f (fun b => s b.val)
  have hmono : Monotone l := by
    intro x y h
    cases x with
    | inl a =>
      cases y with
      | inl a' => exact f.hom.monotone (Sum.inl_le_inl_iff.mp h)
      | inr b => exact (Sum.not_inl_le_inr h).elim
    | inr b =>
      cases y with
      | inl a => exact (Sum.not_inr_le_inl h).elim
      | inr b' =>
        have heq : b = b' := Sum.inr_le_inr_iff.mp h
        subst b'
        exact le_rfl
  let d : PartOrd.of (A ⊕ Flat B) ⟶ X := PartOrd.ofHom ⟨l, hmono⟩
  apply CommSq.HasLift.mk'
  refine ⟨d, ?_, ?_⟩
  · apply PartOrd.ext
    intro a
    rfl
  · apply PartOrd.ext
    intro x
    cases x with
    | inl a => exact congrArg (fun q : A ⟶ Y => q a) sq.w
    | inr b => exact hs b.val

noncomputable def free_factor {A B : PartOrd.{d8p}} (f : A ⟶ B) :
    MapFactorizationData Surj.llp Surj f where
  Z := PartOrd.of (A ⊕ Flat B)
  i := includeMap A B
  p := PartOrd.ofHom {
    toFun := Sum.elim f Flat.val
    monotone' := by
      intro x y h
      cases x with
      | inl a =>
        cases y with
        | inl a' => exact f.hom.monotone (Sum.inl_le_inl_iff.mp h)
        | inr b => exact (Sum.not_inl_le_inr h).elim
      | inr b =>
        cases y with
        | inl a => exact (Sum.not_inr_le_inl h).elim
        | inr b' =>
          have heq : b = b' := Sum.inr_le_inr_iff.mp h
          subst b'
          exact le_rfl }
  fac := by apply PartOrd.ext; intro a; rfl
  hi := include_llp A B
  hp := fun b => ⟨Sum.inr ⟨b⟩, rfl⟩

theorem first_wfs : IsWeakFactorizationSystem Surj.llp Surj := by
  letI : HasFactorization Surj.llp Surj := ⟨fun f => ⟨free_factor f⟩⟩
  exact IsWeakFactorizationSystem.mk' _ _ (fun i p hi hp => hi p hp)

theorem second_wfs : IsWeakFactorizationSystem Surj Emb := by
  letI : HasFactorization Surj Emb := ⟨fun f => ⟨image_factor f⟩⟩
  exact IsWeakFactorizationSystem.mk' _ _ (fun e m he hm => lifting e m he hm)

end D8Poset

theorem OMA.solution : type_of% @OMA.S_mo_369270.main := by
  refine ⟨D8Poset.first_wfs, D8Poset.second_wfs, ?_⟩
  intro A B X Y e m he hm f g sq
  exact D8Poset.unique_diagonal he hm sq
