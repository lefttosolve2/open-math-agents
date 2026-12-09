import OMAStatements.S_mo_393592

open OMA.S_mo_393592

universe u

theorem packEval_rel {A B : Type u} {p q : Pack A B} (h : packRel p q) :
    packEval p = packEval q := by
  obtain ⟨g, hg, hc⟩ := h
  funext a
  unfold packEval
  rw [hc p.2.1 a, hg]

theorem packEval_eqv {A B : Type u} {p q : Pack A B}
    (h : Relation.EqvGen (packRel (A := A) (B := B)) p q) :
    packEval p = packEval q := by
  induction h with
  | rel x y h => exact packEval_rel h
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

theorem unit_rel {A B : Type u} (p : Pack A B) :
    Relation.EqvGen (packRel (A := A) (B := B)) (unitPack (packEval p)) p := by
  apply Relation.EqvGen.rel
  refine ⟨fun _ => p.2.1, rfl, ?_⟩
  intro x a
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_393592.main := by
  refine ⟨?_, ?_⟩
  · intro A B
    constructor
    · rintro ⟨E, he, h⟩ a
      exact h he a
    · intro f
      exact ⟨A → B, f, fun g => g⟩
  · intro A B
    refine ⟨{
      toFun := Quotient.lift packEval (fun p q h => packEval_eqv h)
      invFun := fun f => Quotient.mk (packSetoid A B) (unitPack f)
      left_inv := ?_
      right_inv := fun f => rfl }, ?_, ?_⟩
    · intro x
      induction x using Quotient.inductionOn with
      | h p => exact Quotient.sound (unit_rel p)
    · intro p
      rfl
    · intro f
      rfl
