import OMAStatements.S_mo_415336
open OMA.S_mo_415336
open CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace OMAAux_S_mo_415336
open CategoryTheory CategoryTheory.Limits MonoidalCategory
abbrev GS := Equiv.Perm (Fin 3)
abbrev BB : EnrichedCategory (Type 0) PUnit.{1} where
  Hom _ _ := GS
  id _ := TypeCat.ofHom (fun _ => (1 : GS))
  comp _ _ _ := TypeCat.ofHom (fun p : GS × GS => p.1 * p.2)
  id_comp _ _ := by
    refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
    exact @one_mul GS _ x
  comp_id _ _ := by
    refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
    exact @mul_one GS _ x
  assoc _ _ _ _ := by
    refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
    obtain ⟨a, b, c⟩ := x
    exact @mul_assoc GS _ a b c
def ss : GS := Equiv.swap 0 1
def cj (x : GS) : GS := ss * x * ss⁻¹
theorem main_aux : ¬ (∀ (V : Type 1) [Category.{0} V] [MonoidalCategory V] [SymmetricCategory V]
      [MonoidalClosed V] [HasCoequalizers V] (O : Type)
      (A B : EnrichedCategory V O)
      (f g : ∀ X Y, A.Hom X Y ⟶ B.Hom X Y)
      (h : ∀ X Y, B.Hom X Y ⟶ A.Hom X Y),
      PreservesEnrichment A B f → PreservesEnrichment A B g →
      PreservesEnrichment B A h → (∀ X Y, h X Y ≫ f X Y = 𝟙 _) →
      ∀ (Q : O → O → V) (q : ∀ X Y, B.Hom X Y ⟶ Q X Y),
        (∀ X Y, IsCoequalizer (f X Y) (g X Y) (q X Y)) →
        ∃ (E : EnrichedCategory V O) (e : E.Hom = Q),
          PreservesEnrichment B E (fun X Y => q X Y ≫ eqToHom (congrFun (congrFun e X) Y).symm)) := by
  intro h
  let gmap : GS ⟶ GS := TypeCat.ofHom cj
  let Q : PUnit.{1} → PUnit.{1} → Type 0 := fun _ _ => Quot (fun a b : GS => b = cj a)
  let q : ∀ X Y : PUnit.{1}, BB.Hom X Y ⟶ Q X Y := fun _ _ =>
    TypeCat.ofHom (fun x : GS => Quot.mk _ x)
  have hg : PreservesEnrichment BB BB (fun _ _ => gmap) := by
    constructor
    · intro X
      refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
      show cj 1 = 1
      simp [cj]
    · intro X Y Z
      refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
      obtain ⟨(a : GS), (b : GS)⟩ := p
      show cj (@HMul.hMul GS GS GS _ a b) = @HMul.hMul GS GS GS _ (cj a) (cj b)
      simp only [cj]
      group
  have hf : PreservesEnrichment BB BB (fun X Y => 𝟙 (BB.Hom X Y)) := by
    constructor
    · intro X
      exact Category.comp_id _
    · intro X Y Z
      rw [Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]
  have hco : ∀ X Y : PUnit.{1}, IsCoequalizer (𝟙 (BB.Hom X Y)) (gmap : BB.Hom X Y ⟶ BB.Hom X Y) (q X Y) := by
    intro X Y
    constructor
    · refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
      exact Quot.sound (show cj x = cj x from rfl)
    · intro Z k hk
      have hk' : ∀ a b : GS, b = cj a → (k : GS → Z) a = (k : GS → Z) b := by
        intro a b hab
        subst hab
        exact ConcreteCategory.congr_hom hk a
      refine ⟨TypeCat.ofHom (Quot.lift (fun a => (k : GS → Z) a) hk'), ?_, ?_⟩
      · refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
        rfl
      · intro l hl
        refine ConcreteCategory.hom_ext _ _ (fun z => ?_)
        induction z using Quot.ind with
        | _ a => exact ConcreteCategory.congr_hom hl a
  obtain ⟨E, e, hE⟩ := h (Type 0) PUnit.{1} BB BB (fun X Y => 𝟙 (BB.Hom X Y)) (fun _ _ => gmap)
    (fun X Y => 𝟙 (BB.Hom X Y)) hf hg hf (fun X Y => Category.comp_id _) Q q hco
  obtain ⟨H, i, c, h1, h2, h3⟩ := E
  dsimp only at e
  subst e
  have hc := hE.2 PUnit.unit PUnit.unit PUnit.unit
  simp only [eqToHom_refl, Category.comp_id] at hc
  have key : ∀ x y : GS, Quot.mk (fun a b : GS => b = cj a) (x * y)
      = (c PUnit.unit PUnit.unit PUnit.unit : _)
          (Quot.mk (fun a b : GS => b = cj a) x, Quot.mk (fun a b : GS => b = cj a) y) := by
    intro x y
    exact ConcreteCategory.congr_hom hc (show GS × GS from (x, y))
  let a : GS := Equiv.swap 1 2
  have e1 : Quot.mk (fun a b : GS => b = cj a) a = Quot.mk (fun a b : GS => b = cj a) (cj a) :=
    Quot.sound rfl
  have e2 : Quot.mk (fun a b : GS => b = cj a) (a * a)
      = Quot.mk (fun a b : GS => b = cj a) (cj a * a) := by
    rw [key, key, ← e1]
  have inv : ∀ x y : GS, y = cj x → decide (x = 1) = decide (y = 1) := by
    intro x y hxy
    subst hxy
    have : (x = 1) ↔ (cj x = 1) := by
      unfold cj
      constructor
      · rintro rfl; simp
      · intro h
        have := congrArg (fun z => ss⁻¹ * z * ss) h
        simpa [mul_assoc] using this
    exact decide_eq_decide.2 this
  have e3 := congrArg (Quot.lift (fun x : GS => decide (x = 1)) inv) e2
  have e4 : a * a = 1 := Equiv.swap_mul_self _ _
  have e5 : cj a * a ≠ 1 := by
    unfold cj ss
    decide
  simp only at e3
  rw [e4] at e3
  simp [e5] at e3
end OMAAux_S_mo_415336

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415336.main) := by exact @OMAAux_S_mo_415336.main_aux
