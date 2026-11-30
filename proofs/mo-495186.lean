import OMAStatements.S_mo_495186
import Mathlib

namespace OMA.P495186

open OMA.S_mo_495186

theorem three_dvd (a b c : ℕ) (h : Good a b c) : 3 ∣ a := by
  obtain ⟨_, _, _, _, _, heq⟩ := h
  have h1 : (3 : ℤ) ∣ 400 * (a : ℤ) ^ 4 := ⟨3 * (4 * (a : ℤ) ^ 2 * b ^ 2 - ((c : ℤ) ^ 2 - a ^ 2 - b ^ 2) ^ 2), by linarith⟩
  rcases (Int.prime_three.dvd_mul).1 h1 with h2 | h2
  · norm_num at h2
  · exact Int.natCast_dvd_natCast.1 (Int.prime_three.dvd_of_dvd_pow h2)

theorem shape (a b c : ℕ) (h : Good a b c) : ∃ j, c = b + j ∧ 1 ≤ j ∧ j < a := by
  obtain ⟨_, _, _, hc, hob, _⟩ := h
  have hbc : b < c := by
    by_contra hh
    push Not at hh
    have : c ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hh 2
    omega
  exact ⟨c - b, by omega, by omega, by omega⟩

end OMA.P495186

open OMA.S_mo_495186 OMA.P495186 in
theorem OMA.solution : type_of% @OMA.S_mo_495186.main := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro a b c h
    have h3 := three_dvd a b c h
    obtain ⟨j, rfl, hj1, hja⟩ := shape a b c h
    obtain ⟨ha, _, _, _, _, heq⟩ := h
    by_contra hlt
    push Not at hlt
    have ha3 : a = 3 := by omega
    subst ha3
    have hj : j = 1 ∨ j = 2 := by omega
    rcases hj with rfl | rfl <;> push_cast at heq
    · rcases le_or_gt b 10 with hb | hb
      · have : (b : ℤ) ≤ 10 := by exact_mod_cast hb
        nlinarith
      · have : (11 : ℤ) ≤ b := by exact_mod_cast hb
        nlinarith
    · rcases le_or_gt b 12 with hb | hb
      · have : (b : ℤ) ≤ 12 := by exact_mod_cast hb
        nlinarith
      · have : (13 : ℤ) ≤ b := by exact_mod_cast hb
        nlinarith
  · intro b c h
    obtain ⟨j, rfl, hj1, hja⟩ := shape 6 b c h
    obtain ⟨_, _, _, _, _, heq⟩ := h
    have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> push_cast at heq
    · exfalso
      rcases le_or_gt b 20 with hb | hb
      · have : (b : ℤ) ≤ 20 := by exact_mod_cast hb
        nlinarith
      · have : (21 : ℤ) ≤ b := by exact_mod_cast hb
        nlinarith
    · exfalso
      rcases le_or_gt b 20 with hb | hb
      · have : (b : ℤ) ≤ 20 := by exact_mod_cast hb
        nlinarith
      · have : (21 : ℤ) ≤ b := by exact_mod_cast hb
        nlinarith
    · exfalso
      rcases le_or_gt b 21 with hb | hb
      · have : (b : ℤ) ≤ 21 := by exact_mod_cast hb
        nlinarith
      · have : (22 : ℤ) ≤ b := by exact_mod_cast hb
        nlinarith
    · have hb0 : (0 : ℤ) ≤ b := by positivity
      have e : ((b : ℤ) - 25) * ((b : ℤ) + 29) = 0 := by nlinarith
      rcases mul_eq_zero.1 e with e | e
      · have : b = 25 := by omega
        subst this; norm_num
      · omega
    · exfalso
      rcases le_or_gt b 33 with hb | hb
      · have : (b : ℤ) ≤ 33 := by exact_mod_cast hb
        nlinarith
      · have : (34 : ℤ) ≤ b := by exact_mod_cast hb
        nlinarith
