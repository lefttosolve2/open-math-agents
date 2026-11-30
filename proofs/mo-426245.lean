import OMAStatements.S_mo_426245
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic

-- Problem: the answer's 16-element countermodel (MathOverflow 426245)
-- Upstream: formal-conjectures statements/mo-426245.lean (declaration OMA.S_mo_426245.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- Each equation splits into the first coordinates (a char-2 identity, decided over 𝔽₂²) and
-- the second coordinates (linear in α, β, … plus correction terms that depend only on the
-- first coordinates, decided over (𝔽₂²)^4); the concrete failure of (P) is decided.

namespace OMA.P426245

open OMA.S_mo_426245

/-- The correction term `ε(x,y,z) η`. -/
def eps (x y z : F) : F := if x = y ∧ y = z then η else 0

theorem o_eq (p q r : A) : o p q r = (p.1 + q.1 + r.1, p.2 + q.2 + r.2 + eps p.1 q.1 r.1) := rfl

theorem two : (2 : F) = 0 := by decide

theorem eps_s1 : ∀ x y z : F, eps x y z = eps x z y := by decide
theorem eps_s2 : ∀ x y z : F, eps x y z = eps y z x := by decide
theorem eps_i : ∀ x y z : F, eps x y z + eps (x + y + z) y z = 0 := by decide
theorem fst_i : ∀ x y z : F, x + y + z + y + z = x := by decide
theorem fst_e : ∀ x y z w : F,
    x + y + z + (x + y + w) + y = x + y + z + (x + z + w) + z := by decide
theorem eps_e : ∀ x y z w : F,
    eps x y w + eps (x + y + z) (x + y + w) y = eps x z w + eps (x + y + z) (x + z + w) z := by
  decide

end OMA.P426245

open OMA.S_mo_426245 OMA.P426245 in
theorem OMA.solution : type_of% @OMA.S_mo_426245.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, α⟩ ⟨y, β⟩ ⟨z, γ⟩
    simp only [o_eq, Prod.mk.injEq]
    exact ⟨by ring, by rw [eps_s1]; ring⟩
  · rintro ⟨x, α⟩ ⟨y, β⟩ ⟨z, γ⟩
    simp only [o_eq, Prod.mk.injEq]
    exact ⟨by ring, by rw [eps_s2]; ring⟩
  · rintro ⟨x, α⟩ ⟨y, β⟩ ⟨z, γ⟩
    simp only [o_eq, Prod.mk.injEq]
    exact ⟨fst_i x y z, by linear_combination eps_i x y z + (β + γ) * two⟩
  · rintro ⟨x, α⟩ ⟨y, β⟩ ⟨z, γ⟩ ⟨w, δ⟩
    simp only [o_eq, Prod.mk.injEq]
    exact ⟨fst_e x y z w, by linear_combination eps_e x y z w + (β - γ) * two⟩
  · simp only [Distinct3]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
      decide
