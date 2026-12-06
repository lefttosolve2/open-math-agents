import OMAReductions.R_OeisA249609_conjecture_R2
import Mathlib

-- Step OeisA249609.conjecture.R2.H1
-- Credit: @faddat
-- Lemma count_ones_append' is reused from the merged reduction
-- reductions/OeisA249609.conjecture.R2.lean (Credit: @julianibarz, Apache 2.0).

namespace OMA.A249609Step

lemma count_ones_append' (high k low : ℕ) (hlow : low < 2 ^ k) :
    (Nat.digits 2 (high * 2 ^ k + low)).count 1 =
      (Nat.digits 2 high).count 1 + (Nat.digits 2 low).count 1 := by
  by_cases hhigh : high = 0
  · simp [hhigh]
  have hlen := (Nat.digits_length_le_iff (by norm_num : 1 < (2 : ℕ)) low).mpr hlow
  have h := Nat.digits_append_zeroes_append_digits (b := 2) (m := high) (n := low)
    (k := k - (Nat.digits 2 low).length) (by norm_num) (Nat.pos_of_ne_zero hhigh)
  rw [Nat.add_sub_of_le hlen] at h
  rw [show high * 2 ^ k + low = low + 2 ^ k * high by ac_rfl, ← h]
  simp [List.count_replicate, Nat.add_comm]

lemma two_choose (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

end OMA.A249609Step

open OMA.A249609Step in
theorem OMA.solution : OMA.R_OeisA249609_conjecture_R2.H1 := by
  unfold OMA.R_OeisA249609_conjecture_R2.H1
  intro e d hd h1 h2
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := by
    rcases e with _ | f
    · simp at h1; omega
    · exact ⟨f, rfl⟩
  have hP : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
  have b := two_choose (c + 1)
  simp only [Nat.add_sub_cancel] at b h1 h2
  rw [hP] at h1 h2
  have key : (2 ^ (f + 1) + (c + 1)).choose 2 =
      (1 * 2 ^ (f + 1) + (c * 2 ^ 1 + 1)) * 2 ^ f + (c + 1).choose 2 := by
    have a := two_choose (2 ^ (f + 1) + (c + 1))
    rw [hP] at a ⊢
    have e1 : 2 * 2 ^ f + (c + 1) - 1 = 2 * 2 ^ f + c := by omega
    rw [e1] at a
    apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
    rw [a, mul_add 2 _ ((c + 1).choose 2), b]
    ring
  have hlow : (c + 1).choose 2 < 2 ^ f := by nlinarith
  have hmid : c * 2 ^ 1 + 1 < 2 ^ (f + 1) := by rw [hP]; omega
  rw [key, count_ones_append' _ f _ hlow, count_ones_append' 1 (f + 1) _ hmid,
    count_ones_append' c 1 1 (by norm_num)]
  simp
  omega
