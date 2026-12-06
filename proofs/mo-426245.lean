import OMAStatements.S_mo_426245
import Mathlib

namespace MO426245
open OMA.S_mo_426245

def eps (x y z : F) : F := if x = y ∧ y = z then η else 0

theorem o_eq (p q r : A) :
    o p q r = (p.1 + q.1 + r.1, p.2 + q.2 + r.2 + eps p.1 q.1 r.1) := rfl

theorem add_self' : ∀ u : F, u + u = 0 := by decide

theorem two (u : F) : 2 * u = 0 := by rw [two_mul]; exact add_self' u

theorem s1 : ∀ x y z : F, eps x y z = eps x z y := by decide

theorem s2 : ∀ x y z : F, eps x y z = eps y z x := by decide

theorem i2 : ∀ x y z : F, eps (x + y + z) y z = eps x y z := by decide

set_option maxRecDepth 100000 in
theorem e2 : ∀ x y z w : F,
    eps x y w + eps (x + y + z) (x + y + w) y = eps x z w + eps (x + y + z) (x + z + w) z := by
  decide

end MO426245

open OMA.S_mo_426245 MO426245 in
theorem OMA.solution : type_of% @OMA.S_mo_426245.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩
    simp only [o_eq]
    rw [Prod.mk.injEq]
    constructor
    · ring
    · linear_combination s1 x1 y1 z1
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩
    simp only [o_eq]
    rw [Prod.mk.injEq]
    constructor
    · ring
    · linear_combination s2 x1 y1 z1
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩
    simp only [o_eq]
    rw [Prod.mk.injEq]
    constructor
    · linear_combination two y1 + two z1
    · linear_combination two y2 + two z2 + two (eps x1 y1 z1) + i2 x1 y1 z1
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩ ⟨w1, w2⟩
    simp only [o_eq]
    rw [Prod.mk.injEq]
    constructor
    · linear_combination two y1 - two z1
    · linear_combination two y2 - two z2 + e2 x1 y1 z1 w1
  · simp only [Distinct3]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_⟩, ?_⟩ <;> decide
