import OMAStatements.S_mo_80329
import Mathlib

open OMA.S_mo_80329

theorem OMA.solution : type_of% @OMA.S_mo_80329.main := by
  intro K _ h2 h3
  have h1 : (1 : K) ≠ -1 := by grind
  refine ⟨?_, ?_⟩
  · ext ⟨x, y, z⟩
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      F, Fx, Fy, Fz]
    constructor
    · rintro ⟨hF, hx, hy, hz⟩
      have hz0 : z = 0 := by grind
      subst hz0
      have hy' : (3 * y ^ 2 - x ^ 2) * (x - 1) = 0 := by linear_combination -hy
      have hx' : y * (y ^ 2 - 3 * x ^ 2 + 2 * x) = 0 := by linear_combination -hx
      have hF' : y * (y ^ 2 - x ^ 2) * (x - 1) = 0 := by linear_combination -hF
      rcases mul_eq_zero.1 hy' with ha | hb
      · grind
      · grind
    · grind
  · simp_all
