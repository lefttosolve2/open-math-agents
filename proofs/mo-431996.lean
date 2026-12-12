import OMAStatements.S_mo_431996
import Mathlib

namespace OMA.P431996

open OMA.S_mo_431996

lemma key (u a b s : ℝ) (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h0 : 0 < s) (h1 : s < 1) :
    (u * a) ^ (1 + s) * b ≤ (u * b) ^ s * (u * a) := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp [Real.zero_rpow (by linarith : (1 + s) ≠ 0)]
  rcases hb.eq_or_lt with rfl | hb'
  · simp
    positivity
  have e1 : (u * a) ^ (1 + s) = (u * a) * (u * a) ^ s := by
    rw [Real.rpow_add' (by positivity) (by linarith), Real.rpow_one]
  have key2 : a ^ s * b ≤ b ^ s := by
    have hg := Real.geom_mean_le_arith_mean2_weighted (w₁ := s) (w₂ := 1 - s)
      (p₁ := a) (p₂ := b) h0.le (by linarith) ha hb (by ring)
    have h3 : a ^ s * b ^ (1 - s) ≤ 1 := by nlinarith
    have h4 : b = b ^ (1 - s) * b ^ s := by
      rw [← Real.rpow_add hb']; simp
    calc a ^ s * b = (a ^ s * b ^ (1 - s)) * b ^ s := by
          conv_lhs => rw [h4]
          ring
      _ ≤ 1 * b ^ s := by gcongr
      _ = b ^ s := one_mul _
  rw [e1, Real.mul_rpow hu ha'.le, Real.mul_rpow hu hb'.le]
  have hus : 0 ≤ u ^ s := Real.rpow_nonneg hu s
  have : u * a * (u ^ s * a ^ s) * b ≤ u ^ s * b ^ s * (u * a) := by
    calc u * a * (u ^ s * a ^ s) * b = (u * a * u ^ s) * (a ^ s * b) := by ring
      _ ≤ (u * a * u ^ s) * b ^ s := by gcongr
      _ = _ := by ring
  exact this

end OMA.P431996

theorem OMA.solution : type_of% @OMA.S_mo_431996.main := by
  intro n a b c s ha hb hc hab h0 h1
  apply Finset.sum_le_sum
  intro i _
  have := OMA.P431996.key (c i * c i) (a i) (b i) s (mul_self_nonneg _) (ha i) (hb i) (hab i) h0 h1
  have e : ∀ x : ℝ, c i * x * c i = c i * c i * x := fun x => by ring
  rw [e, e]
  exact this
