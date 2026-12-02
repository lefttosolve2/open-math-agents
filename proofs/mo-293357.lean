import OMAStatements.S_mo_293357
import Mathlib

theorem OMA.gap_aux_293357 (s : ℕ) (hs : 1 ≤ s) :
    ∃ t : ℕ, OMA.S_mo_293357.IsSumTwoSq t ∧ s < t ∧ (t - s) ^ 4 ≤ 1296 * s := by
  set a := Nat.sqrt (s + 1) with ha
  have ha1 : a * a ≤ s + 1 := Nat.sqrt_le (s + 1)
  have ha2 : s + 1 < (a + 1) * (a + 1) := Nat.lt_succ_sqrt (s + 1)
  obtain ⟨r, hr⟩ : ∃ r, s + 1 = a * a + r := ⟨s + 1 - a * a, by omega⟩
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · refine ⟨a ^ 2 + 0 ^ 2, ⟨a, 0, rfl⟩, ?_, ?_⟩
    · rw [h0] at hr; nlinarith
    · have : a ^ 2 + 0 ^ 2 - s = 1 := by rw [h0] at hr; rw [pow_two]; omega
      rw [this]; omega
  · obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    set b := Nat.sqrt q with hb
    have hb1 : b * b ≤ q := Nat.sqrt_le q
    have hb2 : q < (b + 1) * (b + 1) := Nat.lt_succ_sqrt q
    have hr2 : q + 1 ≤ 2 * a := by nlinarith
    refine ⟨a ^ 2 + (b + 1) ^ 2, ⟨a, b + 1, rfl⟩, ?_, ?_⟩
    · rw [pow_two, pow_two]; nlinarith
    · have hd : a ^ 2 + (b + 1) ^ 2 - s ≤ 1 + 2 * b := by
        rw [pow_two, pow_two]
        have : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by ring
        omega
      calc (a ^ 2 + (b + 1) ^ 2 - s) ^ 4 ≤ (1 + 2 * b) ^ 4 := Nat.pow_le_pow_left hd 4
        _ ≤ 1296 * s := by
          rcases Nat.eq_zero_or_pos b with hb0 | hb0
          · rw [hb0]; omega
          · have h3 : 1 + 2 * b ≤ 3 * b := by omega
            have h4 : (1 + 2 * b) ^ 4 ≤ (3 * b) ^ 4 := Nat.pow_le_pow_left h3 4
            have h5 : (b * b) * (b * b) ≤ (2 * a) * (2 * a) := Nat.mul_le_mul (by omega) (by omega)
            have h6 : (3 * b) ^ 4 = 81 * ((b * b) * (b * b)) := by ring
            nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_293357.main := by
  refine ⟨6, fun s s' hs1 _ hs' hlt hgap => ?_⟩
  obtain ⟨t, ht, hst, ht4⟩ := OMA.gap_aux_293357 s hs1
  have hts : s' ≤ t := by
    by_contra h
    exact hgap t hst (by omega) ht
  have hN : (s' - s) ^ 4 ≤ 1296 * s :=
    le_trans (Nat.pow_le_pow_left (by omega) 4) ht4
  have hR : (((s' - s : ℕ) : ℝ)) ^ 4 ≤ 1296 * (s : ℝ) := by exact_mod_cast hN
  have h4 : ((s : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hpos : 0 ≤ 6 * (s : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hpos ?_
  rw [mul_pow, h4]
  linarith
