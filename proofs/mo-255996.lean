import OMAStatements.S_mo_255996
import Mathlib

open CategoryTheory MonoidalCategory

namespace OMA255996

theorem part1 {C D : Type} [Category C] [Category D] [MonoidalCategory C] [SymmetricCategory C]
    (W : MorphismProperty C) [W.IsMultiplicative]
    (h : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂), W f → W g → W (f ⊗ₘ g))
    (L : C ⥤ D) [L.IsLocalization W] :
    (L.prod L).IsLocalization (W.prod W) ∧
      (∃ M : MonoidalCategory D,
        letI : MonoidalCategory D := M
        ∃ _ : L.Monoidal, ∃ _ : SymmetricCategory D, Nonempty L.Braided) := by
  have : W.IsMonoidal := MorphismProperty.IsMonoidal.mk' W (fun f g hf hg => h f g hf hg)
  refine ⟨inferInstance, ?_⟩
  exact ⟨(inferInstance : MonoidalCategory (LocalizedMonoidal L W (Iso.refl (L.obj (𝟙_ C))))),
    (inferInstance : (Localization.Monoidal.toMonoidalCategory L W
      (Iso.refl (L.obj (𝟙_ C)))).Monoidal),
    (inferInstance : SymmetricCategory (LocalizedMonoidal L W (Iso.refl (L.obj (𝟙_ C))))),
    ⟨(inferInstance : (Localization.Monoidal.toMonoidalCategory L W
      (Iso.refl (L.obj (𝟙_ C)))).Braided)⟩⟩

open CategoryTheory.SemilatticeInf

def D4 : Type := Bool × Bool

noncomputable instance : SemilatticeInf D4 := inferInstanceAs (SemilatticeInf (Bool × Bool))

noncomputable instance : OrderTop D4 := inferInstanceAs (OrderTop (Bool × Bool))

instance : DecidableEq D4 := inferInstanceAs (DecidableEq (Bool × Bool))

def pa : D4 := (true, false)

def pb : D4 := (true, true)

def pz : D4 := (false, true)

theorem pa_le_pb : pa ≤ pb := (by decide : ((true, false) : Bool × Bool) ≤ (true, true))

noncomputable def F : D4 ⥤ Bool :=
  Monotone.functor (f := fun p : D4 => p.1 ⊔ p.2) (fun _ _ h => sup_le_sup h.1 h.2)

def W : MorphismProperty D4 := fun X Y _ => X = pa ∧ Y = pb

theorem part2 : ∃ (C : Type) (cat : Category.{0} C),
      letI : Category.{0} C := cat
      ∃ (M : MonoidalCategory C),
        letI : MonoidalCategory C := M
        ∃ (_ : SymmetricCategory C) (W : MorphismProperty C),
          (∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
            W f → W g → W (f ⊗ₘ g)) ∧
          ∃ (A B Z : C) (f : A ⟶ B), W f ∧ ¬ IsIso (W.Q.map (f ▷ Z)) := by
  refine ⟨D4, inferInstance, inferInstance, inferInstance, W, ?_,
    pa, pb, pz, homOfLE pa_le_pb, ⟨rfl, rfl⟩, ?_⟩
  · rintro X₁ X₂ Y₁ Y₂ f g ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [SemilatticeInf.tensorObj]; decide
    · rw [SemilatticeInf.tensorObj]; decide
  · intro hiso
    have hF : W.IsInvertedBy F := by
      rintro X Y f ⟨rfl, rfl⟩
      exact ⟨⟨homOfLE (by decide), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
    have h2 : IsIso ((W.Q ⋙ Localization.Construction.lift F hF).map
        ((homOfLE pa_le_pb) ▷ pz)) := by
      rw [Functor.comp_map]; infer_instance
    rw [Localization.Construction.fac] at h2
    have h3 := leOfHom (inv (F.map ((homOfLE pa_le_pb) ▷ pz)))
    rw [SemilatticeInf.tensorObj, SemilatticeInf.tensorObj] at h3
    revert h3
    decide

end OMA255996

theorem OMA.solution : type_of% @OMA.S_mo_255996.main := by
  exact ⟨fun W _ h L _ => OMA255996.part1 W h L, OMA255996.part2⟩
