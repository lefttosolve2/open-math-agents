import OMAStatements.S_mo_48394
import Mathlib

namespace OMA.P_mo_48394

theorem key (s x y : ℝ) (hs : s ^ 2 = 5) :
    (1 + s) / 2 * ((3 + s) / 2 * (x ^ 2 + y ^ 2) - ((x + y) ^ 2 + y ^ 2)) =
      ((1 + s) / 2 * x - y) ^ 2 := by
  linear_combination (y ^ 2 / 4) * hs

end OMA.P_mo_48394

open OMA.P_mo_48394 in
theorem OMA.solution : type_of% @OMA.S_mo_48394.main := by
  set s := Real.sqrt 5 with hsdef
  have hs : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hμ : 0 < (1 + s) / 2 := by linarith
  refine ⟨fun x y => ?_, ⟨1, (1 + s) / 2, by positivity, ?_⟩, fun a b h => ?_⟩
  · have k := key s x y hs
    have : 0 ≤ (1 + s) / 2 * ((3 + s) / 2 * (x ^ 2 + y ^ 2) - ((x + y) ^ 2 + y ^ 2)) := by
      rw [k]; positivity
    have h3 := nonneg_of_mul_nonneg_right this hμ
    linarith
  · have k := key s 1 ((1 + s) / 2) hs
    have h0 : ((1 + s) / 2 * 1 - (1 + s) / 2) ^ 2 = 0 := by ring
    rw [h0] at k
    have := (mul_eq_zero.mp k).resolve_left hμ.ne'
    linarith
  · have k := key s a b hs
    rw [h, sub_self, mul_zero] at k
    have hb : (1 + s) / 2 * a = b := by nlinarith [sq_nonneg ((1 + s) / 2 * a - b)]
    by_cases ha : (a : ℝ) = 0
    · have ha' : a = 0 := by exact_mod_cast ha
      refine ⟨ha', ?_⟩
      rw [ha, mul_zero] at hb
      exact_mod_cast hb.symm
    · exfalso
      have hirr : Irrational s := by
        rw [hsdef]; exact (Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5))
      apply hirr
      refine ⟨((2 * b - a : ℤ) : ℚ) / (a : ℚ), ?_⟩
      push_cast
      field_simp
      linarith
