import OMAStatements.S_mo_426245
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_426245.main := by

  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩
    have e1 : ∀ x y z : OMA.S_mo_426245.F, x + y + z = x + z + y := by decide +kernel
    have e2 : ∀ x y z : OMA.S_mo_426245.F,
        (if x = y ∧ y = z then OMA.S_mo_426245.η else 0) =
          (if x = z ∧ z = y then OMA.S_mo_426245.η else 0) := by
      decide +kernel
    simp only [OMA.S_mo_426245.o]
    refine Prod.ext (e1 _ _ _) ?_
    show x2 + y2 + z2 + _ = x2 + z2 + y2 + _
    rw [e1 x2 y2 z2]
    exact congrArg (HAdd.hAdd _) (e2 x1 y1 z1)
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩
    have e1 : ∀ x y z : OMA.S_mo_426245.F, x + y + z = y + z + x := by decide +kernel
    have e2 : ∀ x y z : OMA.S_mo_426245.F,
        (if x = y ∧ y = z then OMA.S_mo_426245.η else 0) =
          (if y = z ∧ z = x then OMA.S_mo_426245.η else 0) := by
      decide +kernel
    simp only [OMA.S_mo_426245.o]
    refine Prod.ext (e1 _ _ _) ?_
    show x2 + y2 + z2 + _ = y2 + z2 + x2 + _
    rw [e1 x2 y2 z2]
    exact congrArg (HAdd.hAdd _) (e2 x1 y1 z1)
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩
    have e1 : ∀ x y z : OMA.S_mo_426245.F, x + y + z + y + z = x := by decide +kernel
    have e2 : ∀ x y z : OMA.S_mo_426245.F,
        (if x = y ∧ y = z then OMA.S_mo_426245.η else 0) +
          (if x + y + z = y ∧ y = z then OMA.S_mo_426245.η else 0) = 0 := by
      decide +kernel
    have e3 : ∀ x y z p q : OMA.S_mo_426245.F,
        x + y + z + p + y + z + q = x + (p + q) := by
      intro x y z p q
      have := e1 x y z
      calc x + y + z + p + y + z + q = (x + y + z + y + z) + (p + q) := by abel
        _ = x + (p + q) := by rw [this]
    simp only [OMA.S_mo_426245.o]
    refine Prod.ext (e1 _ _ _) ?_
    show x2 + y2 + z2 + _ + y2 + z2 + _ = x2
    rw [e3]
    exact (congrArg (HAdd.hAdd x2) (e2 x1 y1 z1)).trans (add_zero x2)
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩ ⟨w1, w2⟩
    have e1 : ∀ x y z w : OMA.S_mo_426245.F,
        x + y + z + (x + y + w) + y = x + y + z + (x + z + w) + z := by
      decide +kernel
    have e2 : ∀ x y z w : OMA.S_mo_426245.F,
        (if x = y ∧ y = w then OMA.S_mo_426245.η else 0) +
          (if x + y + z = x + y + w ∧ x + y + w = y then OMA.S_mo_426245.η else 0) =
        (if x = z ∧ z = w then OMA.S_mo_426245.η else 0) +
          (if x + y + z = x + z + w ∧ x + z + w = z then OMA.S_mo_426245.η else 0) := by
      decide +kernel
    have e3 : ∀ x y z w p q r : OMA.S_mo_426245.F,
        x + y + z + p + (x + y + w + q) + y + r
          = (x + y + z + (x + y + w) + y) + p + (q + r) := by
      intro x y z w p q r; abel
    have e4 : ∀ x y z w p q r : OMA.S_mo_426245.F,
        x + y + z + p + (x + z + w + q) + z + r
          = (x + y + z + (x + z + w) + z) + p + (q + r) := by
      intro x y z w p q r; abel
    simp only [OMA.S_mo_426245.o]
    refine Prod.ext (e1 _ _ _ _) ?_
    show x2 + y2 + z2 + _ + (x2 + y2 + w2 + _) + y2 + _
      = x2 + y2 + z2 + _ + (x2 + z2 + w2 + _) + z2 + _
    rw [e3, e4, e1 x2 y2 z2 w2]
    exact congrArg (HAdd.hAdd _) (e2 x1 y1 z1 w1)
  · dsimp only [OMA.S_mo_426245.Distinct3]
    repeat' apply And.intro
    all_goals decide +kernel
