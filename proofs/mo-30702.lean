import OMAStatements.S_mo_30702
import Mathlib
open OMA.S_mo_30702
namespace OMAAux_S_mo_30702

theorem main_aux :
    ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      ((b * c * (1 - (a / (b + c)) ^ 2) = a * b * (1 - (c / (a + b)) ^ 2)) ↔
          (c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b)) = 0) ∧
        (b * c * (1 - (a / (b + c)) ^ 2) = a * b * (1 - (c / (a + b)) ^ 2) → a = c)  := by
  intro a b c ha hb hc
  have bc : b + c ≠ 0 := by positivity
  have ab : a + b ≠ 0 := by positivity
  set P : ℝ := a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b) with hP
  have Ppos : 0 < P := by positivity
  have id : b * c * (1 - (a / (b + c)) ^ 2) - a * b * (1 - (c / (a + b)) ^ 2) =
      b * (a + b + c) * ((c - a) * P) / ((b + c) ^ 2 * (a + b) ^ 2) := by
    rw [hP]
    field_simp
    ring
  have iff : (b * c * (1 - (a / (b + c)) ^ 2) = a * b * (1 - (c / (a + b)) ^ 2)) ↔ (c - a) * P = 0 := by
    rw [← sub_eq_zero, id, div_eq_zero_iff]
    have k : b * (a + b + c) ≠ 0 := by positivity
    have den : (b + c) ^ 2 * (a + b) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ bc) (pow_ne_zero _ ab)
    constructor
    · rintro (h | h)
      · exact (mul_eq_zero.mp h).resolve_left k
      · exact absurd h den
    · intro h
      left
      rw [h, mul_zero]
  refine ⟨iff, fun h => ?_⟩
  have := (mul_eq_zero.mp (iff.mp h)).resolve_right Ppos.ne'
  linarith
end OMAAux_S_mo_30702

theorem OMA.solution : type_of% @OMA.S_mo_30702.main := by exact @OMAAux_S_mo_30702.main_aux
