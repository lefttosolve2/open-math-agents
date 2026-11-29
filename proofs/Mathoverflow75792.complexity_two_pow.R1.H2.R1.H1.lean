import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R1_H2_R1
import Mathlib

-- READY step Mathoverflow75792.complexity_two_pow.R1.H2.R1.H1 | PR 73178 | by LA3 (claude-code, claude-opus-5-5)

namespace OMA.LA3Selfridge

lemma pos_of_reach {m k : ℕ} (h : Mathoverflow75792.Reachable m k) : 1 ≤ m ∧ 1 ≤ k := by
  induction h with
  | one => exact ⟨le_refl 1, le_refl 1⟩
  | add _ _ ih1 ih2 => exact ⟨by omega, by omega⟩
  | mul _ _ ih1 ih2 => exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), by omega⟩

lemma sum_bound_le (x y a b : ℕ) (hxy : x ≤ y) (hx : 1 ≤ x) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h1 : x ^ 3 ≤ 3 ^ a) (h2 : y ^ 3 ≤ 3 ^ b) : (x + y) ^ 3 ≤ 3 ^ (a + b) := by
  rw [pow_add]
  have h3a : 3 ≤ 3 ^ a := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have h3b : 3 ≤ 3 ^ b := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  rcases Nat.lt_or_ge x 2 with hx2 | hx2
  · have hx1 : x = 1 := by omega
    subst hx1
    rcases Nat.lt_or_ge y 3 with hy3 | hy3
    · interval_cases y
      · norm_num; nlinarith
      · have hb2 : 2 ≤ b := by
          by_contra hc
          have : b = 1 := by omega
          subst this; norm_num at h2
        have h9 : 9 ≤ 3 ^ b := by
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb2
        norm_num; nlinarith
    · have key : (1 + y) ^ 3 ≤ 3 * y ^ 3 := by nlinarith [sq_nonneg y, mul_pos (show 0 < y by omega) (show 0 < y by omega)]
      calc (1 + y) ^ 3 ≤ 3 * y ^ 3 := key
        _ ≤ 3 ^ a * 3 ^ b := Nat.mul_le_mul h3a h2
  · have hy2 : 2 ≤ y := le_trans hx2 hxy
    have hs : x + y ≤ x * y := by nlinarith
    calc (x + y) ^ 3 ≤ (x * y) ^ 3 := Nat.pow_le_pow_left hs 3
      _ = x ^ 3 * y ^ 3 := by ring
      _ ≤ 3 ^ a * 3 ^ b := Nat.mul_le_mul h1 h2

lemma sum_bound (x y a b : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h1 : x ^ 3 ≤ 3 ^ a) (h2 : y ^ 3 ≤ 3 ^ b) : (x + y) ^ 3 ≤ 3 ^ (a + b) := by
  rcases le_total x y with hxy | hxy
  · exact sum_bound_le x y a b hxy hx ha hb h1 h2
  · rw [add_comm x y, add_comm a b]
    exact sum_bound_le y x b a hxy hy hb ha h2 h1

end OMA.LA3Selfridge

theorem OMA.solution : OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R1.H1 := by
  intro m k h
  induction h with
  | one => norm_num
  | add h1 h2 ih1 ih2 =>
    obtain ⟨hx, ha⟩ := OMA.LA3Selfridge.pos_of_reach h1
    obtain ⟨hy, hb⟩ := OMA.LA3Selfridge.pos_of_reach h2
    exact OMA.LA3Selfridge.sum_bound _ _ _ _ hx hy ha hb ih1 ih2
  | mul h1 h2 ih1 ih2 =>
    rw [mul_pow, pow_add]
    exact Nat.mul_le_mul ih1 ih2
