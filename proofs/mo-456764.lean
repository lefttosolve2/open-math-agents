import OMAStatements.S_mo_456764
import Mathlib

open OMA.S_mo_456764

namespace OMA.Aux456764

lemma dvd12 (a : ℤ) : (12 : ℤ) ∣ a ^ 2 * (a ^ 2 - 1) := by
  have h : ∀ x : ZMod 12, x ^ 2 * (x ^ 2 - 1) = 0 := by decide +kernel
  have := h (a : ZMod 12)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).1 (by push_cast; exact this)

lemma dvd120 (a : ℤ) : (120 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
  have h : ∀ x : ZMod 120, x ^ 3 * (x ^ 4 - 1) = 0 := by decide +kernel
  have := h (a : ZMod 120)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 120).1 (by push_cast; exact this)

end OMA.Aux456764

theorem OMA.solution : type_of% @OMA.S_mo_456764.main := by
  intro k h1 h2 a
  interval_cases k
  · obtain ⟨c, hc⟩ := OMA.Aux456764.dvd12 a
    refine ⟨c, ?_⟩
    have hc' : (a : ℚ) ^ 2 * ((a : ℚ) ^ 2 - 1) = 12 * c := by exact_mod_cast hc
    norm_num [bernoulli_two]
    linear_combination (1 / 12 : ℚ) * hc'
  · obtain ⟨c, hc⟩ := OMA.Aux456764.dvd120 a
    refine ⟨-c, ?_⟩
    have hc' : (a : ℚ) ^ 3 * ((a : ℚ) ^ 4 - 1) = 120 * c := by exact_mod_cast hc
    have hb : bernoulli 4 = (-1 / 30 : ℚ) := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]; exact bernoulli'_four
    norm_num [hb]
    linear_combination (-1 / 120 : ℚ) * hc' 
