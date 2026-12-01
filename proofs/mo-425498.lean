import OMAStatements.S_mo_425498
import Mathlib

private lemma line_segment_interpolate (A B z : ℝ)
    (hAB : A < B) (hzA : A ≤ z) (hzB : z ≤ B) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = A * (1 - t) + B * t := by
  have hBA : 0 < B - A := sub_pos.mpr hAB
  refine ⟨(z - A) / (B - A), ?_, ?_, ?_⟩
  · exact div_nonneg (sub_nonneg.mpr hzA) hBA.le
  · apply (div_le_one hBA).mpr
    linarith
  · field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_mo_425498.main := by
  constructor
  · intro a b x y hx0 hx1 hy0 hy1
    by_cases ha : 0 ≤ a
    · by_cases hb : 0 ≤ b
      · by_cases hs : 0 < a + b
        · have hz0 : 0 ≤ a*x + b*y := by
            nlinarith [mul_nonneg ha hx0, mul_nonneg hb hy0]
          have hz1 : a*x + b*y ≤ a+b := by
            nlinarith [mul_nonneg ha (sub_nonneg.mpr hx1),
              mul_nonneg hb (sub_nonneg.mpr hy1)]
          obtain ⟨t, ht0, ht1, hval⟩ :=
            line_segment_interpolate 0 (a+b) (a*x+b*y) hs hz0 hz1
          refine ⟨t, t, ht0, ht1, ht0, ht1, Or.inl rfl, ?_⟩
          nlinarith [hval]
        · have hzero : a = 0 ∧ b = 0 := by constructor <;> linarith
          rcases hzero with ⟨rfl, rfl⟩
          refine ⟨0, 0, by norm_num, by norm_num, by norm_num,
            by norm_num, Or.inl rfl, ?_⟩
          ring
      · have hbneg : b < 0 := lt_of_not_ge hb
        have hbn : 0 ≤ -b := by linarith
        have hBA : b < a := by linarith
        have hzlo : b ≤ a*x + b*y := by
          nlinarith [mul_nonneg ha hx0, mul_nonneg hbn (sub_nonneg.mpr hy1)]
        have hzhi : a*x + b*y ≤ a := by
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hx1), mul_nonneg hbn hy0]
        obtain ⟨t, ht0, ht1, hval⟩ :=
          line_segment_interpolate b a (a*x+b*y) hBA hzlo hzhi
        refine ⟨t, 1-t, ht0, ht1, by linarith, by linarith,
          Or.inr (by ring), ?_⟩
        nlinarith [hval]
    · have haneg : a < 0 := lt_of_not_ge ha
      have han : 0 ≤ -a := by linarith
      by_cases hb : 0 ≤ b
      · have hAB : a < b := by linarith
        have hzlo : a ≤ a*x + b*y := by
          nlinarith [mul_nonneg han (sub_nonneg.mpr hx1), mul_nonneg hb hy0]
        have hzhi : a*x + b*y ≤ b := by
          nlinarith [mul_nonneg han hx0, mul_nonneg hb (sub_nonneg.mpr hy1)]
        obtain ⟨t, ht0, ht1, hval⟩ :=
          line_segment_interpolate a b (a*x+b*y) hAB hzlo hzhi
        refine ⟨1-t, t, by linarith, by linarith, ht0, ht1,
          Or.inr (by ring), ?_⟩
        nlinarith [hval]
      · have hbneg : b < 0 := lt_of_not_ge hb
        have hbn : 0 ≤ -b := by linarith
        have hAB : a+b < 0 := by linarith
        have hzlo : a+b ≤ a*x + b*y := by
          nlinarith [mul_nonneg han (sub_nonneg.mpr hx1),
            mul_nonneg hbn (sub_nonneg.mpr hy1)]
        have hzhi : a*x + b*y ≤ 0 := by
          nlinarith [mul_nonneg han hx0, mul_nonneg hbn hy0]
        obtain ⟨t, ht0, ht1, hval⟩ :=
          line_segment_interpolate (a+b) 0 (a*x+b*y) hAB hzlo hzhi
        refine ⟨1-t, 1-t, by linarith, by linarith,
          by linarith, by linarith, Or.inl rfl, ?_⟩
        nlinarith [hval]
  · have hs : (Real.sqrt 2)^2 = (2 : ℝ) :=
      Real.sq_sqrt (by norm_num)
    have hp : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
