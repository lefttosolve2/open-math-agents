import OMAStatements.S_mo_131635
import Mathlib


namespace OMA.S_mo_131635.Aux
open CategoryTheory CategoryTheory.Limits OMA.S_mo_131635
universe u v
variable {C : Type u} [Category.{v} C] {A B : C}

def nf (c : Contracted A B) : Diagram A B :=
  ⟨c.ends, c.ends.Z, c.ends.Z, c.left, 𝟙 _, c.right, 𝟙 _⟩

theorem contract_nf (c : Contracted A B) : (nf c).contract = c := by
  cases c; simp [nf, Diagram.contract]

theorem toNf (d : Diagram A B) : Quot.mk (Slide A B) d = Quot.mk (Slide A B) (nf d.contract) := by
  obtain ⟨o, X, Y, p, q, r, s⟩ := d
  have h1 : Quot.mk (Slide A B) (⟨o, X, Y, p, q, r, s⟩ : Diagram A B)
      = Quot.mk (Slide A B) (⟨o, o.Z, Y, p ≫ q, 𝟙 _, r, s⟩ : Diagram A B) := by
    have := Slide.left (A := A) (B := B) (o := o) (X := X) (X' := o.Z) (Y := Y) p q (𝟙 _) r s
    simp only [Category.comp_id] at this
    exact Quot.sound this
  have h2 : Quot.mk (Slide A B) (⟨o, o.Z, Y, p ≫ q, 𝟙 _, r, s⟩ : Diagram A B)
      = Quot.mk (Slide A B) (⟨o, o.Z, o.Z, p ≫ q, 𝟙 _, r ≫ s, 𝟙 _⟩ : Diagram A B) := by
    have := Slide.right (A := A) (B := B) (o := o) (X := o.Z) (Y := Y) (Y' := o.Z) (p ≫ q) (𝟙 _) r s (𝟙 _)
    simp only [Category.comp_id] at this
    exact Quot.sound this
  exact h1.trans h2

end OMA.S_mo_131635.Aux

theorem OMA.solution : type_of% @OMA.S_mo_131635.main := by
  intro C _ _
  open OMA.S_mo_131635 OMA.S_mo_131635.Aux CategoryTheory in
  let lift : ∀ A B : C, Quot (Slide A B) → Contracted A B :=
    fun A B => Quot.lift Diagram.contract (by
      intro a b h
      cases h <;> simp [Diagram.contract])
  refine ⟨fun A B => Equiv.ofBijective (lift A B) ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y hxy
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    rw [toNf a, toNf b]
    have : a.contract = b.contract := hxy
    rw [this]
  · intro c
    exact ⟨Quot.mk _ (nf c), contract_nf c⟩
  · intro A B d; rfl
  · intro A A' B B' a b d
    show Contracted.pullbackSpan (Diagram.contract (d.postcompose a b)) = (Contracted.pullbackSpan d.contract).postcompose a b
    simp [Contracted.pullbackSpan, Span.postcompose, Diagram.contract, Diagram.postcompose]
