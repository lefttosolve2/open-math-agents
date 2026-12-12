import OMAReductions.R_itp_gaussian_interference_channel_R1_H2_R1_H1_R1

-- Step itp-gaussian-interference-channel.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction itp-gaussian-interference-channel.R1.H2.R1.H1.R1
-- H1 := in the regime (a = 0 or a >= 1) and (b = 0 or b >= 1), every rate pair obeying the
-- single-user and strong-interference sum bounds lies in the Gaussian Han-Kobayashi region.
-- Proof: one time-sharing phase (m = 1, w = 1). A user whose signal hits the other receiver with
-- gain >= 1 sends everything as common message; a user whose cross gain is 0 sends everything as
-- private message. All seven HK bounds then follow from the hypotheses and monotonicity of
-- s -> (1/2) log2 (1 + s).

namespace OMA.ST1ITP

open OMA.S_itp_gaussian_interference_channel

lemma log2_one' : log2 1 = 0 := by simp [log2]

lemma cap_mono {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    (1 / 2 : ℝ) * log2 (1 + s) ≤ (1 / 2 : ℝ) * log2 (1 + t) := by
  unfold log2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 := Real.log_le_log (by linarith) (by linarith : 1 + s ≤ 1 + t)
  have h4 := div_le_div_of_nonneg_right h3 h2.le
  linarith

lemma cap_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ (1 / 2 : ℝ) * log2 (1 + s) := by
  have := cap_mono le_rfl hs
  simpa [log2_one'] using this

lemma sq_zero' : (0 : ℝ) ^ 2 = 0 := by norm_num

lemma gain {a P : ℝ} (ha : 1 ≤ a) (hP : 0 ≤ P) : P ≤ a ^ 2 * P := by
  have : 1 ≤ a ^ 2 := by nlinarith
  nlinarith

end OMA.ST1ITP

open OMA.S_itp_gaussian_interference_channel OMA.ST1ITP in
theorem OMA.solution : OMA.R_itp_gaussian_interference_channel_R1_H2_R1_H1_R1.H1 := by
  intro a b P₁ P₂ R₁ R₂ ha hb hP₁ hP₂ hR₁ hR₂ c1 c2 sa sb
  have z1 := cap_nonneg hP₁.le
  have z2 := cap_nonneg hP₂.le
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · -- a = 0, b = 0: both private
    refine ⟨hR₁, hR₂, 1, fun _ => 1, fun _ => 0, fun _ => P₁, fun _ => 0, fun _ => P₂,
      fun _ => zero_le_one, by simp, fun _ => ⟨le_rfl, hP₁.le, le_rfl, hP₂.le⟩, by simp, by simp, ?_⟩
    simp only [Fin.sum_univ_one, one_mul, mul_zero, add_zero, zero_add, div_one, zero_div,
      log2_one', sq_zero', zero_mul]
    try simp only [add_assoc] at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · -- a = 0, b >= 1: user 1 common, user 2 private
    have s := sb hb
    have g := cap_mono hP₁.le (gain hb hP₁.le)
    refine ⟨hR₁, hR₂, 1, fun _ => 1, fun _ => P₁, fun _ => 0, fun _ => 0, fun _ => P₂,
      fun _ => zero_le_one, by simp, fun _ => ⟨hP₁.le, le_rfl, le_rfl, hP₂.le⟩, by simp, by simp, ?_⟩
    simp only [Fin.sum_univ_one, one_mul, mul_zero, add_zero, zero_add, div_one, zero_div,
      log2_one', sq_zero', zero_mul]
    try simp only [add_assoc] at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · -- a >= 1, b = 0: user 1 private, user 2 common
    have s := sa ha
    have g := cap_mono hP₂.le (gain ha hP₂.le)
    refine ⟨hR₁, hR₂, 1, fun _ => 1, fun _ => 0, fun _ => P₁, fun _ => P₂, fun _ => 0,
      fun _ => zero_le_one, by simp, fun _ => ⟨le_rfl, hP₁.le, hP₂.le, le_rfl⟩, by simp, by simp, ?_⟩
    simp only [Fin.sum_univ_one, one_mul, mul_zero, add_zero, zero_add, div_one, zero_div,
      log2_one', sq_zero', zero_mul]
    try simp only [add_assoc] at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · -- a >= 1, b >= 1: both common
    have s1 := sa ha
    have s2 := sb hb
    have g1 := cap_mono hP₁.le (gain hb hP₁.le)
    have g2 := cap_mono hP₂.le (gain ha hP₂.le)
    refine ⟨hR₁, hR₂, 1, fun _ => 1, fun _ => P₁, fun _ => 0, fun _ => P₂, fun _ => 0,
      fun _ => zero_le_one, by simp, fun _ => ⟨hP₁.le, le_rfl, hP₂.le, le_rfl⟩, by simp, by simp, ?_⟩
    simp only [Fin.sum_univ_one, one_mul, mul_zero, add_zero, zero_add, div_one, zero_div,
      log2_one', sq_zero', zero_mul]
    try simp only [add_assoc] at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
