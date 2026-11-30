import OMAStatements.S_mo_334657
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

-- Problem: branch values of (z^5 - z)^4 (MathOverflow 334657)
-- Upstream: formal-conjectures statements/mo-334657.lean (declaration OMA.S_mo_334657.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- P' = 4 (X^5 - X)^3 (5X^4 - 1): at c^5 = c the value is 0, at c^4 = 1/5 it is
-- c^4 (c^4 - 1)^4 = (1/5)(4/5)^4 = 256/3125; on x^5 - x = 1 it is 1.

namespace OMA.P334657

open Polynomial OMA.S_mo_334657

theorem evalP (c : ℂ) : P.eval c = (c ^ 5 - c) ^ 4 := by
  simp [P]

theorem evalD (c : ℂ) : (derivative P).eval c = 4 * (c ^ 5 - c) ^ 3 * (5 * c ^ 4 - 1) := by
  simp [P, derivative_pow]

theorem crit_val {c : ℂ} (h4 : c ^ 4 = 1 / 5) : (c ^ 5 - c) ^ 4 = 256 / 3125 := by
  have : (c ^ 5 - c) ^ 4 = c ^ 4 * (c ^ 4 - 1) ^ 4 := by ring
  rw [this, h4]
  norm_num

end OMA.P334657

theorem OMA.solution : type_of% @OMA.S_mo_334657.main := by
  refine ⟨?_, ?_⟩
  · ext v
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      OMA.P334657.evalP, OMA.P334657.evalD]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rcases mul_eq_zero.1 hc with h | h
      · left
        have : c ^ 5 - c = 0 := by
          rcases mul_eq_zero.1 h with h' | h'
          · norm_num at h'
          · exact pow_eq_zero_iff (by norm_num) |>.1 h'
        rw [this]; norm_num
      · right
        exact OMA.P334657.crit_val (by linear_combination h / 5)
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num, by norm_num⟩
      · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 5 : ℂ) (by norm_num : 0 < 4)
        refine ⟨z, ?_, OMA.P334657.crit_val hz⟩
        rw [hz]; ring
  · intro x hx
    rw [OMA.P334657.evalP, show x ^ 5 - x = 1 by linear_combination hx]
    norm_num
