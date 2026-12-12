import OMAStatements.S_mo_140203
import Mathlib
open OMA.S_mo_140203 in
/-- Every item is a direct rational identity or inequality, checked by unfolding and field arithmetic. -/
theorem OMA.solution : type_of% @OMA.S_mo_140203.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro n hn; omega
  · intro u v; simp only [omega2]; constructor <;> ring
  · intro u v; simp only [omega4]; constructor <;> ring
  · intro g; simp only [dot2, sympJ]; ring
  · intro g hg
    simp only [sqNorm2, dot2] at hg
    have hne : g.1 ^ 2 + g.2 ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
    simp only [dot2, dualNormal, sqNorm2, gelfandLeray, omega2, sympJ]
    constructor
    · field_simp
    · field_simp; ring
  · intro dS dE nm c hn hc
    have : nm ≠ 0 := ne_of_gt hn
    have : c ≠ 0 := ne_of_gt hc
    constructor
    · field_simp
    · field_simp
  · intro a b q p ha hb hqp
    have hpos : 0 < a * q * (a * q) + b * p * (b * p) := by
      rcases hqp with h | h
      · have : 0 < a * q * (a * q) := mul_self_pos.mpr (mul_ne_zero (ne_of_gt ha) h)
        nlinarith [mul_self_nonneg (b * p)]
      · have : 0 < b * p * (b * p) := mul_self_pos.mpr (mul_ne_zero (ne_of_gt hb) h)
        nlinarith [mul_self_nonneg (a * q)]
    have hne : a ^ 2 * q ^ 2 + b ^ 2 * p ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
    simp only [oscGrad, sqNorm2, dot2, gelfandLeray, omega2, dualNormal, sympJ]
    refine ⟨hpos, by ring, ?_⟩
    field_simp; ring
  · simp only [oscH, sqNorm2, dot2, oscGrad, gelfandLeray, omega2, dualNormal, sympJ]
    norm_num
