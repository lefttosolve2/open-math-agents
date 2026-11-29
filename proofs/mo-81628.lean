import OMAStatements.S_mo_81628
import Mathlib

-- Problem mo-81628: the radical of a homogeneous ideal need not be homogeneous.
-- Counterexample (from a comment by Darij Grinberg on the question): the group algebra
-- S = F_2[Z/2] = F_2[x]/(x^2 - 1), graded by Z/2 with x of degree 1. The zero ideal is homogeneous,
-- and 1 + x lies in its radical since (1 + x)^2 = 1 + x^2 = 0, but the degree 1 component x of 1 + x
-- is a unit (x^2 = 1), so it is not nilpotent.

namespace OMA.P_mo_81628

open AddMonoidAlgebra

abbrev S := AddMonoidAlgebra (ZMod 2) (ZMod 2)

abbrev 𝒜 : ZMod 2 → Submodule (ZMod 2) S := AddMonoidAlgebra.grade (ZMod 2)

theorem a_sq : (single 0 1 + single 1 1 : S) ^ 2 = 0 := by
  rw [pow_two, add_mul, mul_add, mul_add, single_mul_single, single_mul_single,
    single_mul_single, single_mul_single]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [add_zero, zero_add, mul_one, h11]
  rw [show (single 0 1 + single 1 1 + (single 1 1 + single 0 1) : S) =
      single 0 1 + single 0 1 + (single 1 1 + single 1 1) by abel]
  rw [← single_add, ← single_add, h11]
  simp

theorem x_not_nil : (single 1 1 : S) ∉ (⊥ : Ideal S).radical := by
  rintro ⟨n, hn⟩
  rw [Ideal.mem_bot, single_pow, one_pow] at hn
  exact one_ne_zero (single_eq_zero.mp hn)

theorem component : (DirectSum.decompose 𝒜 (single 0 1 + single 1 1 : S) 1 : S) = single 1 1 := by
  rw [DirectSum.decompose_add, grade.decompose_single, grade.decompose_single]
  rw [DirectSum.add_apply, DirectSum.of_eq_of_ne _ _ _ (by decide), DirectSum.of_eq_same]
  simp

end OMA.P_mo_81628

theorem OMA.solution : type_of% @OMA.S_mo_81628.main := by
  intro h
  have hI := h (ZMod 2) (ZMod 2) OMA.P_mo_81628.S OMA.P_mo_81628.𝒜 ⊥ (Ideal.IsHomogeneous.bot _)
  have ha : (AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single 1 1 : OMA.P_mo_81628.S) ∈
      (⊥ : Ideal OMA.P_mo_81628.S).radical := ⟨2, by rw [OMA.P_mo_81628.a_sq]; exact Ideal.zero_mem _⟩
  have := hI 1 ha
  rw [OMA.P_mo_81628.component] at this
  exact OMA.P_mo_81628.x_not_nil this
