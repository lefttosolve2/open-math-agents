import OMAStatements.S_mo_426660
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.Order.Fin.Basic

namespace OMA.P_mo_426660

open CategoryTheory CategoryTheory.Limits OMA.S_mo_426660

private inductive Span where
  | left | right | apex
  deriving DecidableEq

private def spanLE (a b : Span) : Prop := a = b ∨ b = .apex

private instance (a b : Span) : Decidable (spanLE a b) :=
  inferInstanceAs (Decidable (a = b ∨ b = .apex))

private instance : PartialOrder Span where
  le := spanLE
  le_refl a := Or.inl rfl
  le_trans := by
    intro a b c
    cases a <;> cases b <;> cases c <;> decide
  le_antisymm := by
    intro a b
    cases a <;> cases b <;> decide

private inductive Target where
  | left | right | reflect | apex | top
  deriving DecidableEq

private def targetLE (a b : Target) : Prop :=
  a = b ∨ b = .top ∨
    (a = .left ∨ a = .right) ∧ (b = .apex ∨ b = .reflect)

private instance (a b : Target) : Decidable (targetLE a b) :=
  inferInstanceAs
    (Decidable (a = b ∨ b = .top ∨
      (a = .left ∨ a = .right) ∧ (b = .apex ∨ b = .reflect)))

private instance : PartialOrder Target where
  le := targetLE
  le_refl a := Or.inl rfl
  le_trans := by
    intro a b c
    cases a <;> cases b <;> cases c <;> decide
  le_antisymm := by
    intro a b
    cases a <;> cases b <;> decide

private def includeSpan : Span → Target
  | .left => .left
  | .right => .right
  | .apex => .apex

private def collapse : Target → Bool
  | .left | .right | .reflect => false
  | .apex | .top => true

private def closedPoints : Bool → Target
  | false => .reflect
  | true => .top

private theorem γgc : GaloisConnection (fun _ : Span => (0 : Fin 1)) (fun _ => Span.apex) :=
  fun _ b => iff_of_true (le_of_eq (Fin.eq_zero b).symm) (Or.inr rfl)

private theorem δgc : GaloisConnection collapse closedPoints := by
  intro a b
  change collapse a ≤ b ↔ targetLE a (closedPoints b)
  cases a <;> cases b <;> decide

private def γ : Span ⥤ Fin 1 := γgc.monotone_l.functor
private def δ : Target ⥤ Bool := δgc.monotone_l.functor

private def F : Span ⥤ Target :=
  Monotone.functor (f := includeSpan) (by
    intro a b
    change spanLE a b → targetLE (includeSpan a) (includeSpan b)
    cases a <;> cases b <;> decide)

private def canonicalWeak {C D : Type} [SmallCategory C] [PartialOrder D]
    (L : C ⥤ D) : MorphismProperty C :=
  (MorphismProperty.isomorphisms D).inverseImage L

private theorem weak_iff {C D : Type} [SmallCategory C] [PartialOrder D]
    (L : C ⥤ D) {a b : C} (f : a ⟶ b) :
    canonicalWeak L f ↔ L.obj a = L.obj b :=
  PartialOrder.isIso_iff_eq _

private theorem canonical_isHomotopical {C D : Type} [SmallCategory C] [PartialOrder D]
    (L : C ⥤ D) : IsHomotopical (canonicalWeak L) := by
  refine ⟨fun X => (weak_iff L (𝟙 X)).2 rfl, ?_⟩
  intro X Y Z T f g h hfg hgh
  have hXZ := (weak_iff L (f ≫ g)).1 hfg
  have hYT := (weak_iff L (g ≫ h)).1 hgh
  have hXY : L.obj X = L.obj Y :=
    le_antisymm (L.map f).le (hXZ ▸ (L.map g).le)
  have hYZ : L.obj Y = L.obj Z :=
    le_antisymm (L.map g).le (hYT ▸ (L.map h).le)
  have hZT := hYZ.symm.trans hYT
  exact ⟨(weak_iff L f).2 hXY, (weak_iff L g).2 hYZ, (weak_iff L h).2 hZT,
    (weak_iff L (f ≫ g ≫ h)).2 (hXZ.trans hZT)⟩

private theorem γ_localization : γ.IsLocalization (canonicalWeak γ) := by
  let S := γgc.monotone_u.functor
  let _ : S.Full := ⟨fun {a b} _ =>
    ⟨homOfLE (le_of_eq (Subsingleton.elim a b)), Subsingleton.elim _ _⟩⟩
  let _ : S.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  exact γgc.adjunction.isLocalization_leftAdjoint'

private theorem δ_localization : δ.IsLocalization (canonicalWeak δ) := by
  let S := δgc.monotone_u.functor
  have section_eq (b : Bool) : collapse (closedPoints b) = b := by cases b <;> rfl
  let _ : S.Full := ⟨fun {a b} f => ⟨homOfLE (by
    have h : collapse (closedPoints a) ≤ collapse (closedPoints b) :=
      δgc.monotone_l f.le
    simpa only [section_eq] using h), Subsingleton.elim _ _⟩⟩
  let _ : S.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  exact δgc.adjunction.isLocalization_leftAdjoint'

private def R : Fin 1 ⥤ Bool := (Functor.const (Fin 1)).obj false

private def comparison : γ ⋙ R ⟶ F ⋙ δ where
  app a := homOfLE (by
    change false ≤ collapse (includeSpan a)
    cases a <;> decide)
  naturality := by
    intros
    apply Subsingleton.elim

private theorem total_derived : R.IsRightKanExtension comparison := by
  have toR (X : Functor.RightExtension γ (F ⋙ δ)) : X.left ⟶ R :=
    { app := fun b => homOfLE (by
        change X.left.obj b ≤ false
        rw [Fin.eq_zero b]
        exact (X.hom.app Span.left).le)
      naturality := by
        intros
        apply Subsingleton.elim }
  refine ⟨⟨IsTerminal.ofUniqueHom
    (fun X => CostructuredArrow.homMk (toR X) (by ext; apply Subsingleton.elim)) ?_⟩⟩
  intro X m
  ext
  apply Subsingleton.elim

private theorem no_lift :
    ¬ HasPointSetLeftDerived (canonicalWeak γ) (canonicalWeak δ) F γ δ := by
  rintro ⟨G, a, hW, _⟩
  have left_bound : targetLE (G.obj .left) .left := (a.app Span.left).le
  have right_bound : targetLE (G.obj .right) .right := (a.app Span.right).le
  have apex_bound : targetLE (G.obj .apex) .apex := (a.app Span.apex).le
  have left_eq : G.obj .left = Target.left := by
    simpa [targetLE] using left_bound
  have right_eq : G.obj .right = Target.right := by
    simpa [targetLE] using right_bound
  let i : Span.left ⟶ Span.apex := homOfLE (show spanLE _ _ from Or.inr rfl)
  let j : Span.right ⟶ Span.apex := homOfLE (show spanLE _ _ from Or.inr rfl)
  have hh := (weak_iff δ (G.map i)).1 (hW i ((weak_iff γ i).2 rfl))
  change collapse (G.obj .left) = collapse (G.obj .apex) at hh
  rw [left_eq] at hh
  have hi : targetLE (G.obj .left) (G.obj .apex) := (G.map i).le
  have hj : targetLE (G.obj .right) (G.obj .apex) := (G.map j).le
  rw [left_eq] at hi
  rw [right_eq] at hj
  cases ha : G.obj Span.apex <;> simp_all [collapse, targetLE]

end OMA.P_mo_426660

open CategoryTheory OMA.S_mo_426660 OMA.P_mo_426660

theorem OMA.solution : type_of% @OMA.S_mo_426660.main := by
  refine ⟨Span, Target, Fin 1, Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    canonicalWeak γ, canonicalWeak δ, F, γ, δ, canonical_isHomotopical γ,
    canonical_isHomotopical δ, γ_localization, δ_localization, ?_, no_lift⟩
  exact ⟨R, comparison, total_derived⟩
