import Mathlib

/-! # How are the two categories of models of a first-order theory related?
https://mathoverflow.net/questions/14435

An equivalence-invariant obstruction to the proposed reverse characterization:
all arrows are monic in every elementary model category, whereas the model
category of the complete theory of an infinite pure set fails this property.
Monicity is spelled out by its categorical left cancellation law.
-/
namespace OMA.S_mo_14435
open FirstOrder FirstOrder.Language
universe u v w

def HomAllMono {L : FirstOrder.Language.{u,v}} (T : L.Theory) : Prop :=
  ∀ (A B C : Theory.ModelType.{u,v,w} T) (f : B →[L] C) (g h : A →[L] B),
    f.comp g = f.comp h → g = h

def ElemAllMono {L : FirstOrder.Language.{u,v}} (T : L.Theory) : Prop :=
  ∀ (A B C : Theory.ModelType.{u,v,w} T) (f : B ↪ₑ[L] C) (g h : A ↪ₑ[L] B),
    f.comp g = f.comp h → g = h

theorem main : (∀ (L : FirstOrder.Language.{u,v}) (T : L.Theory), T.IsComplete →
    (∃ A : Theory.ModelType.{u,v,w} T, Infinite A) → ElemAllMono.{u,v,w} T) ∧
    ∃ (L : FirstOrder.Language.{0,0}) (T : L.Theory), T.IsComplete ∧
      (∃ A : Theory.ModelType.{0,0,0} T, Infinite A) ∧ ¬ HomAllMono.{0,0,0} T := by sorry
end OMA.S_mo_14435
