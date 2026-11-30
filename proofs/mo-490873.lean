import OMAStatements.S_mo_490873
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Group

-- Problem: orbit partitions of finite groups are algebraic (MathOverflow 490873)
-- Upstream: formal-conjectures statements/mo-490873.lean (declaration OMA.S_mo_490873.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- (f * g)(x) = ∑_y f(y) g(y⁻¹ x). For an automorphism a, reindex y = a y'; for the double
-- cosets, reindex y = h₁ y' and use (h₁ y')⁻¹ h₁ x h₂ = y'⁻¹ x h₂.

namespace OMA.P490873

theorem conv {G : Type} [Group G] [Fintype G] (f g : MonoidAlgebra ℤ G) (x : G) :
    (f * g).coeff x = ∑ y, f.coeff y * g.coeff (y⁻¹ * x) := by
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
  intro i; simp

end OMA.P490873

open OMA.P490873 in
theorem OMA.solution : type_of% @OMA.S_mo_490873.main := by
  intro G _ _
  constructor
  · intro A f g hf hg a ha x
    rw [conv, conv]
    refine (Fintype.sum_equiv a.toEquiv (fun y => f.coeff y * g.coeff (y⁻¹ * x)) _
      (fun y => ?_)).symm
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
    rw [← map_inv, ← map_mul, hf a ha, hg a ha]
  · intro H f g hf hg h₁ hh₁ h₂ hh₂ x
    rw [conv, conv]
    refine (Fintype.sum_equiv (Equiv.mulLeft h₁) (fun y => f.coeff y * g.coeff (y⁻¹ * x)) _
      (fun y => ?_)).symm
    simp only [Equiv.coe_mulLeft]
    have e1 := hf h₁ hh₁ 1 (one_mem H) y
    have e2 := hg 1 (one_mem H) h₂ hh₂ (y⁻¹ * x)
    rw [mul_one] at e1
    rw [one_mul] at e2
    rw [e1, show (h₁ * y)⁻¹ * (h₁ * x * h₂) = y⁻¹ * x * h₂ by group, e2]
