import OMAStatements.S_mo_194409
import Mathlib

namespace OMA194409

open ComplexConjugate

theorem conj_root {w : ℂ} {n : ℕ} (hn : 0 < n) (hw : w ^ n = 1) : conj w = w ^ (n - 1) := by
  have hnorm : ‖w‖ = 1 := by
    have := congrArg norm hw
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp this
  have h1 : w * conj w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
  calc conj w = w ^ n * conj w := by rw [hw, one_mul]
    _ = w ^ (n - 1) * (w * conj w) := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
    _ = w ^ (n - 1) := by rw [h1, mul_one]

theorem sq_norm_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem part1 (w : ℂ) (hw : w ^ 7 = 1) : ∃ n : ℕ, ‖w ^ 3 + w + 1‖ ^ 2 = (n : ℝ) := by
  by_cases h1 : w = 1
  · subst h1
    refine ⟨9, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    have hs : 1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 = 0 := by
      have : (w - 1) * (1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6) = 0 := by
        linear_combination hw
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sub_eq_zero.mp h) h1
      · exact h
    have hc := conj_root (by norm_num) hw
    apply Complex.ofReal_injective
    rw [sq_norm_eq, map_add, map_add, map_pow, hc, map_one]
    push_cast
    linear_combination (2 + w ^ 2 + w ^ 4 + w ^ 5 + w ^ 7 + w ^ 11 + w ^ 12 + w ^ 14) * hw + hs

theorem part2 (w : ℂ) (hw : w ^ 13 = 1) :
    ∃ n : ℕ, ‖w ^ 6 + w ^ 5 + w ^ 2 + 1‖ ^ 2 = (n : ℝ) := by
  by_cases h1 : w = 1
  · subst h1
    refine ⟨16, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    have hs : 1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 + w ^ 7 + w ^ 8 + w ^ 9 + w ^ 10
        + w ^ 11 + w ^ 12 = 0 := by
      have : (w - 1) * (1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 + w ^ 7 + w ^ 8 + w ^ 9
          + w ^ 10 + w ^ 11 + w ^ 12) = 0 := by
        linear_combination hw
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sub_eq_zero.mp h) h1
      · exact h
    have hc := conj_root (by norm_num) hw
    apply Complex.ofReal_injective
    rw [sq_norm_eq, map_add, map_add, map_add, map_pow, map_pow, map_pow, hc, map_one]
    push_cast
    linear_combination (3 + w + w^3 + w^4 + w^7 + w^8 + w^9 + w^10 + w^11 + w^12 + 3*w^13
      + w^14 + w^16 + w^17 + w^20 + w^21 + w^22 + w^23 + w^25 + 2*w^26 + w^27 + w^33 + w^34
      + w^35 + w^36 + w^38 + 2*w^39 + w^40 + w^46 + w^47 + w^48 + w^49 + w^51 + 2*w^52 + w^53
      + w^59 + w^61 + w^64 + w^65) * hw + hs

end OMA194409

theorem OMA.solution : type_of% @OMA.S_mo_194409.main :=
  ⟨OMA194409.part1, OMA194409.part2⟩
