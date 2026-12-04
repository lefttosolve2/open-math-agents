import OMAStatements.S_mo_354390
import Mathlib

-- Problem: When is $\lfloor C^n \rfloor \mod b$ efficiently computable?
-- Upstream: formal-conjectures statements/mo-354390.lean:0 (declaration OMA.S_mo_354390.main)
-- Credit: @rongou (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/- The real combination `α^(n+3) - 2α^(n+2) + α^(n+1) - α^n` vanishes, and each floor differs from
its argument by less than one, so the integer combination of floors lies strictly between
`-2` and `3`; it is therefore one of the roots `-2, …, 3` of the product. -/
theorem OMA.solution : type_of% @OMA.S_mo_354390.main := by
  intro α _ h n
  have key : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n = 0 := by
    have e : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n
        = α ^ n * (α ^ 3 - 2 * α ^ 2 + α - 1) := by ring
    rw [e, h, mul_zero]
  have a1 := Int.floor_le (α ^ (n + 3))
  have a2 := Int.lt_floor_add_one (α ^ (n + 3))
  have b1 := Int.floor_le (α ^ (n + 2))
  have b2 := Int.lt_floor_add_one (α ^ (n + 2))
  have c1 := Int.floor_le (α ^ (n + 1))
  have c2 := Int.lt_floor_add_one (α ^ (n + 1))
  have d1 := Int.floor_le (α ^ n)
  have d2 := Int.lt_floor_add_one (α ^ n)
  have lo : -2 < ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ := by
    have : ((-2 : ℤ) : ℝ) <
        ((⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have hi : ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ < 3 := by
    have : ((⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ : ℤ) : ℝ) <
        ((3 : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  exact Finset.prod_eq_zero
    (i := ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (sub_self _)
