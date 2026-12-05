import OMAStatements.S_mo_377875
import Mathlib

/-!
Use two actions of the group with two elements on the two-element type `ULift Bool`:
the trivial action (two orbits) and the swap action (one orbit). Both quotients must have
the class `Q (cls X)`, so they have the same class, against the hypothesis since their
cardinalities differ (2 and 1).
-/

theorem OMA.solution : type_of% @OMA.S_mo_377875.main := by
  intro A cls hcls ⟨Q, hQ⟩
  have hmul : ∀ (g h : Multiplicative (ZMod 2)) (b : Bool),
      (if g * h = 1 then b else !b) =
        (if g = 1 then (if h = 1 then b else !b) else !(if h = 1 then b else !b)) := by
    decide
  have hone : ∀ b : Bool, (if (1 : Multiplicative (ZMod 2)) = 1 then b else !b) = b := by
    decide
  have h₁ := @hQ (ULift Bool) _
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have h₂ := @hQ (ULift Bool) _
    { smul := fun g x => ⟨if g.down = 1 then x.down else !x.down⟩,
      one_smul := fun x => congrArg ULift.up (hone x.down),
      mul_smul := fun g h x => congrArg ULift.up (hmul g.down h.down x.down) }
  refine hcls _ _ ?_ (h₁.symm.trans h₂)
  intro hc
  refine absurd (hc.trans (Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk _ ⟨true⟩⟩⟩)) ?_
  · refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    cases x <;> cases y
    exacts [⟨1, rfl⟩, ⟨⟨Multiplicative.ofAdd 1⟩, rfl⟩, ⟨⟨Multiplicative.ofAdd 1⟩, rfl⟩, ⟨1, rfl⟩]
  · intro h
    obtain ⟨hs, -⟩ := Nat.card_eq_one_iff_unique.mp h
    obtain ⟨g, hg⟩ := Quotient.exact (hs.elim (Quotient.mk _ ⟨true⟩) (Quotient.mk _ ⟨false⟩))
    exact Bool.false_ne_true (congrArg ULift.down hg)
