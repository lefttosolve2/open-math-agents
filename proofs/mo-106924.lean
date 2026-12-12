import OMAStatements.S_mo_106924
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty

namespace OMA.MoH106924

universe u

def Pf : Type u ⥤ Type u where
  obj A := Set A
  map f := TypeCat.ofHom (Set.image (fun a => f a))
  map_id := by
    intro A; ext S x; simp
  map_comp := by
    intro A B C f g; ext S x; simp

def sm (κ : Cardinal.{u}) (A : Type u) (S : Set A) : Set (Set A) :=
  {B | B ⊆ S ∧ Cardinal.mk B < κ}

theorem sm_nat (κ : Cardinal.{u}) {A B : Type u} (f : A → B) (S : Set A) :
    sm κ B (f '' S) = Set.image (Set.image f) (sm κ A S) := by
  ext T
  constructor
  · rintro ⟨hT, hk⟩
    classical
    rcases Set.eq_empty_or_nonempty T with hT0 | ⟨y0, hy0⟩
    · subst hT0
      exact ⟨∅, ⟨Set.empty_subset _, by simpa using hk⟩, Set.image_empty _⟩
    obtain ⟨x0, -, -⟩ := hT hy0
    have : Nonempty A := ⟨x0⟩
    have hs : ∀ y ∈ T, ∃ x ∈ S, f x = y := fun y hy => hT hy
    choose! g hg1 hg2 using hs
    refine ⟨g '' T, ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩; exact hg1 y hy
    · exact lt_of_le_of_lt Cardinal.mk_image_le hk
    · ext y; constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rw [hg2 z hz]; exact hz
      · intro hy; exact ⟨g y, ⟨y, hy, rfl⟩, hg2 y hy⟩
  · rintro ⟨U, ⟨hU, hk⟩, rfl⟩
    exact ⟨Set.image_mono hU, lt_of_le_of_lt Cardinal.mk_image_le hk⟩

def al (κ : Cardinal.{u}) : Pf ⟶ Pf ⋙ Pf where
  app A := TypeCat.ofHom (sm κ A)
  naturality := by
    intro A B f
    ext S
    exact sm_nat κ (fun a => f a) S

theorem al_inj : Function.Injective al.{u} := by
  intro κ l h
  by_contra hne
  have key : ∀ a b : Cardinal.{u}, a < b → al a = al b → False := by
    intro a b hab h
    have := congrArg (fun t : Pf ⟶ Pf ⋙ Pf => (t.app a.out) (Set.univ : Set a.out)) h
    change sm a a.out Set.univ = sm b a.out Set.univ at this
    have hm : (Set.univ : Set a.out) ∈ sm b a.out Set.univ := by
      refine ⟨subset_rfl, ?_⟩
      rw [Cardinal.mk_univ, Cardinal.mk_out]
      exact hab
    rw [← this] at hm
    have h2 := hm.2
    rw [Cardinal.mk_univ, Cardinal.mk_out] at h2
    exact lt_irrefl _ h2
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact key _ _ h1 h
  · exact key _ _ h1 h.symm


theorem notLS : ¬ LocallySmall.{u} (Type u ⥤ Type u) := by
  intro h
  have : Small.{u} (Pf ⟶ Pf ⋙ Pf) := LocallySmall.hom_small _ _
  have : Small.{u} Cardinal.{u} := small_of_injective al_inj
  exact not_small_cardinal.{u, u} this


def cK (b : Bool) : 𝟭 (Type u) ⟶ (Functor.const (Type u)).obj (ULift.{u} Bool) where
  app X := TypeCat.ofHom (fun _ => ULift.up b)
  naturality := by
    intro X Y f
    rfl

open Classical in
theorem notLim : ¬ HasLimitsOfSize.{u + 1, u + 1} (Type u ⥤ Type u) := by
  intro h
  let f : Type u → (Type u ⥤ Type u) := fun _ => (Functor.const (Type u)).obj (ULift.{u} Bool)
  have : HasProduct f := inferInstance
  let η : Type u → (𝟭 (Type u) ⟶ ∏ᶜ f) := fun X => Pi.lift (fun Y => if Y = X then cK true else cK false)
  let g : Type u → (∏ᶜ f).obj PUnit := fun X => (η X).app PUnit PUnit.unit
  have hπ : ∀ X Y, (Pi.π f X).app PUnit (g Y) = ULift.up (decide (X = Y)) := by
    intro X Y
    have e : (Pi.π f X).app PUnit (g Y) = (η Y ≫ Pi.π f X).app PUnit PUnit.unit := rfl
    rw [e, Pi.lift_π]
    by_cases hXY : X = Y
    · simp [hXY]; rfl
    · simp [hXY]; rfl
  have hinj : Function.Injective g := by
    intro X Y hXY
    have := hπ X Y
    rw [← hXY, hπ X X] at this
    have h2 := congrArg ULift.down this
    simpa using h2
  have : Small.{u} (Type u) := small_of_injective hinj
  exact not_small_type.{u, u} this


instance wT : CategoryWithWeakEquivalences (Type u) := ⟨isomorphisms _⟩
instance fT : CategoryWithFibrations (Type u) := ⟨⊤⟩
instance cT : CategoryWithCofibrations (Type u) := ⟨⊤⟩

theorem weq : weakEquivalences (Type u) = isomorphisms (Type u) := rfl
theorem feq : fibrations (Type u) = ⊤ := rfl
theorem ceq : cofibrations (Type u) = ⊤ := rfl

theorem we_iff {A B : Type u} (i : A ⟶ B) : weakEquivalences (Type u) i ↔ IsIso i := by
  rw [weq]

theorem fib_all {A B : Type u} (i : A ⟶ B) : fibrations (Type u) i := by
  rw [feq]; trivial

theorem cof_all {A B : Type u} (i : A ⟶ B) : cofibrations (Type u) i := by
  rw [ceq]; trivial

def triv : ModelCategory (Type u) where
  cm2 := by rw [weq]; infer_instance
  cm3a := by rw [weq]; infer_instance
  cm3b := ⟨fun _ _ => fib_all _⟩
  cm3c := ⟨fun _ _ => cof_all _⟩
  cm4a := fun i p _ hw _ => by
    have : IsIso i := (we_iff i).1 ((weakEquivalence_iff i).1 hw)
    infer_instance
  cm4b := fun i p _ _ hw => by
    have : IsIso p := (we_iff p).1 ((weakEquivalence_iff p).1 hw)
    infer_instance
  cm5a := ⟨fun f => ⟨{
    Z := _
    i := 𝟙 _
    p := f
    hi := ⟨cof_all _, (we_iff _).2 inferInstance⟩
    hp := fib_all _ }⟩⟩
  cm5b := ⟨fun f => ⟨{
    Z := _
    i := f
    p := 𝟙 _
    hi := cof_all _
    hp := ⟨fib_all _, (we_iff _).2 inferInstance⟩ }⟩⟩

theorem hov : OMA.S_mo_106924.HoveyConditions.{u} (Type u) triv where
  localSmall := inferInstance
  limits := inferInstance
  colimits := inferInstance
  factorTrivialCofibration := ⟨⟨{
    Z := Arrow.leftFunc
    i := 𝟙 _
    p := Arrow.leftToRight
    hi := fun _ => ⟨cof_all _, (we_iff _).2 inferInstance⟩
    hp := fun _ => fib_all _ }⟩⟩
  factorTrivialFibration := ⟨⟨{
    Z := Arrow.rightFunc
    i := Arrow.leftToRight
    p := 𝟙 _
    hi := fun _ => cof_all _
    hp := fun _ => ⟨fib_all _, (we_iff _).2 inferInstance⟩ }⟩⟩

theorem disp : ¬ (∀ (C : Type (u + 1)) [Category.{u} C] (M : ModelCategory C),
    OMA.S_mo_106924.HoveyConditions.{u} C M →
      ∃ N : ModelCategory (C ⥤ C),
        (OMA.S_mo_106924.HoveyConditions.{u} (C ⥤ C) N ∨
          OMA.S_mo_106924.HoveyConditions.{u + 1} (C ⥤ C) N) ∧
        ∀ (F G : C ⥤ C) (α : F ⟶ G),
          N.categoryWithWeakEquivalences.weakEquivalences α ↔
            ∀ c : C, M.categoryWithWeakEquivalences.weakEquivalences (α.app c)) := by
  intro H
  obtain ⟨N, hN, -⟩ := H (Type u) triv hov
  rcases hN with h | h
  · exact notLS h.localSmall
  · exact notLim h.limits

end OMA.MoH106924

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106924.main) := OMA.MoH106924.disp
