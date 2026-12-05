import OMAStatements.S_mo_131635
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_131635

def OMA.canon131635 {C : Type*} [Category C] {A B : C} (c : Contracted A B) : Diagram A B :=
  ⟨c.ends, c.ends.Z, c.ends.Z, c.left, 𝟙 _, c.right, 𝟙 _⟩

theorem OMA.mk_eq131635 {C : Type*} [Category C] {A B : C} (d : Diagram A B) :
    Quot.mk (Slide A B) d = Quot.mk _ (OMA.canon131635 d.contract) := by
  obtain ⟨o, X, Y, p, q, r, s⟩ := d
  have h1 := Quot.sound (Slide.left (A := A) (B := B) (o := o) p q (𝟙 _) r s)
  have h2 := Quot.sound (Slide.right (A := A) (B := B) (o := o) (p ≫ q) (𝟙 _) r s (𝟙 _))
  simp only [Category.comp_id] at h1 h2
  exact h1.trans h2

theorem OMA.solution : type_of% @OMA.S_mo_131635.main := by
  intro C _ _
  let e : ∀ A B : C, Quot (Slide A B) ≃ Contracted A B := fun A B =>
    { toFun := Quot.lift Diagram.contract (by
        rintro _ _ (⟨p, h, q, r, s⟩ | ⟨p, q, r, h, s⟩) <;> simp [Diagram.contract])
      invFun := fun c => Quot.mk _ (OMA.canon131635 c)
      left_inv := by rintro ⟨d⟩; exact (OMA.mk_eq131635 d).symm
      right_inv := by rintro ⟨o, l, r⟩; simp [Diagram.contract, OMA.canon131635] }
  refine ⟨e, fun A B d => rfl, fun A A' B B' a b d => ?_⟩
  simp [e, Diagram.contract, Diagram.postcompose, Contracted.pullbackSpan, Span.postcompose]
