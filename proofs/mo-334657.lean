import OMAStatements.S_mo_334657
import Mathlib
open OMA.S_mo_334657
open Polynomial
namespace OMAAux_S_mo_334657

theorem main_aux :
    {v : ℂ | ∃ c : ℂ, (derivative P).eval c = 0 ∧ P.eval c = v} = {0, 256 / 3125} ∧
      ∀ x : ℂ, x ^ 5 - x - 1 = 0 → P.eval x = 1  := by
  have ev : ∀ c : ℂ, P.eval c = (c ^ 5 - c) ^ 4 := fun c => by simp [P]
  have der : ∀ c : ℂ, (derivative P).eval c = 4 * (c ^ 5 - c) ^ 3 * (5 * c ^ 4 - 1) := by
    intro c
    simp [P, derivative_pow]
  have val : ∀ c : ℂ, 5 * c ^ 4 = 1 → (c ^ 5 - c) ^ 4 = 256 / 3125 := by
    intro c h
    have h4 : c ^ 4 = 1 / 5 := by linear_combination h / 5
    have e : c ^ 5 - c = c * (-(4 / 5)) := by
      linear_combination c * h4
    rw [e, mul_pow, h4]
    norm_num
  constructor
  · ext v
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [der] at hc
      rw [ev]
      rcases mul_eq_zero.mp hc with h | h
      · left
        have : c ^ 5 - c = 0 := by
          have h' : (c ^ 5 - c) ^ 3 = 0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
          exact eq_zero_of_pow_eq_zero h'
        rw [this]
        norm_num
      · right
        exact val c (by linear_combination h)
    · rintro (rfl | rfl)
      · exact ⟨0, by rw [der]; norm_num, by rw [ev]; norm_num⟩
      · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 5 : ℂ) (n := 4) (by norm_num)
        have h5 : 5 * c ^ 4 = 1 := by rw [hc]; norm_num
        refine ⟨c, ?_, ?_⟩
        · rw [der, h5]
          ring
        · rw [ev]
          exact val c h5
  · intro x hx
    have e : x ^ 5 - x = 1 := by linear_combination hx
    rw [ev, e, one_pow]
end OMAAux_S_mo_334657

theorem OMA.solution : type_of% @OMA.S_mo_334657.main := by exact @OMAAux_S_mo_334657.main_aux
