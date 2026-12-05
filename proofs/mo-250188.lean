import OMAStatements.S_mo_250188
import Mathlib

open OMA.S_mo_250188

namespace OMA.P_mo_250188

variable {A G : Type*} [Group A] [Group G] [TopologicalSpace A] [TopologicalSpace G]
    (φ : G →* MulAut A)

private def toSection (f : Cocycles φ) : Sections φ := by
  let s : G →* A ⋊[φ] G :=
    { toFun := fun g => ⟨f.val g, g⟩
      map_one' := by
        have h := f.property.2 1 1
        simp only [one_mul, map_one, MulAut.one_apply] at h
        have h1 : f.val 1 = 1 := (mul_left_cancel (h.symm.trans (mul_one _).symm))
        exact SemidirectProduct.ext h1 rfl
      map_mul' := fun g h => SemidirectProduct.ext (f.property.2 g h) rfl }
  exact ⟨s, fun _ => rfl, f.property.1⟩

private def toCocycle (s : Sections φ) : Cocycles φ :=
  ⟨fun g => (s.val g).left, s.property.2, fun g h => by
    change (s.val (g*h)).left = (s.val g).left * φ g (s.val h).left
    rw [map_mul, SemidirectProduct.mul_left, s.property.1]⟩

private lemma toSection_related (f h : Cocycles φ) :
    CocycleRelated φ f h → SectionRelated φ (toSection φ f) (toSection φ h) := by
  rintro ⟨a, ha⟩
  refine ⟨a, fun g => ?_⟩
  apply SemidirectProduct.ext
  · simpa [toSection] using ha g
  · simp [toSection]

private lemma toCocycle_related (s t : Sections φ) :
    SectionRelated φ s t → CocycleRelated φ (toCocycle φ s) (toCocycle φ t) := by
  rintro ⟨a, ha⟩
  refine ⟨a, fun g => ?_⟩
  have he := congrArg SemidirectProduct.left (ha g)
  simpa [toCocycle, s.property.1] using he

private lemma section_ext {s t : Sections φ} (h : ∀ g, (s.val g).left = (t.val g).left) :
    s = t := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro g
  exact SemidirectProduct.ext (h g) ((s.property.1 g).trans (t.property.1 g).symm)

end OMA.P_mo_250188

open OMA.P_mo_250188

theorem OMA.solution : type_of% @OMA.S_mo_250188.main := by
  intro A G _ _ _ _ φ
  let e : Quot (CocycleRelated φ) ≃ Quot (SectionRelated φ) :=
    { toFun := Quot.map (toSection φ) (toSection_related φ)
      invFun := Quot.map (toCocycle φ) (toCocycle_related φ)
      left_inv := by
        intro f
        induction f using Quot.ind with
        | mk f =>
          exact congrArg (Quot.mk _) (Subtype.ext rfl)
      right_inv := by
        intro s
        induction s using Quot.ind with
        | mk s =>
          exact congrArg (Quot.mk _) (section_ext φ fun _ => rfl) }
  refine ⟨e, ?_, fun f s h => ?_⟩
  · exact congrArg (Quot.mk _) (section_ext φ fun _ => rfl)
  · exact congrArg (Quot.mk _) (section_ext φ fun g => (h g).symm)
