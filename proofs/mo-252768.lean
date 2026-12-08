import OMAStatements.S_mo_252768
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_252768.main := by
  have hdef : ∀ d, OMA.S_mo_252768.height d = Real.sqrt (1 - d^2/4) := fun d => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hd2 x y
    have hnn : 0 ≤ 1 - d^2/4 := by nlinarith
    constructor
    · rintro ⟨h1, h2, hy⟩
      have hx : x = d/2 := by
        have : d * (2 * x - d) = 0 := by linear_combination h1 - h2
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · linarith
      refine ⟨hx, ?_⟩
      rw [hdef, ← Real.sqrt_sq hy]
      congr 1
      rw [hx] at h1; linarith
    · rintro ⟨hx, hy⟩
      rw [hdef] at hy
      have hy2 : y^2 = 1 - d^2/4 := by rw [hy, Real.sq_sqrt hnn]
      refine ⟨?_, ?_, ?_⟩
      · rw [hx, hy2]; ring
      · rw [hx, hy2]; ring
      · rw [hy]; exact Real.sqrt_nonneg _
  · intro d hd hd2
    set s := (2 + d) / 2 with hs
    set m := 1 - s^2/4 with hm
    have hm0 : 0 < m := by rw [hm, hs]; nlinarith
    have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
    refine ⟨(2 - d)/2, 1 / (2 * Real.sqrt m), by linarith, by positivity, ?_⟩
    intro a b ha ha2 hb hb2 hra hrb
    have hA : m ≤ 1 - a^2/4 := by
      have : a < s := by rw [hs]; have := (abs_lt.mp hra).2; linarith
      rw [hm]; nlinarith
    have hB : m ≤ 1 - b^2/4 := by
      have : b < s := by rw [hs]; have := (abs_lt.mp hrb).2; linarith
      rw [hm]; nlinarith
    rw [hdef, hdef]
    set A := 1 - a^2/4 with hAdef
    set B := 1 - b^2/4 with hBdef
    have sA : Real.sqrt m ≤ Real.sqrt A := Real.sqrt_le_sqrt hA
    have sB : Real.sqrt m ≤ Real.sqrt B := Real.sqrt_le_sqrt hB
    have hpos : 0 < Real.sqrt A + Real.sqrt B := by linarith
    have key : |Real.sqrt A - Real.sqrt B| * (Real.sqrt A + Real.sqrt B) = |A - B| := by
      rw [← abs_of_pos hpos, ← abs_mul]
      congr 1
      have e1 := Real.sq_sqrt (show 0 ≤ A by linarith)
      have e2 := Real.sq_sqrt (show 0 ≤ B by linarith)
      nlinarith [e1, e2]
    have hAB : |A - B| ≤ |a - b| := by
      rw [hAdef, hBdef]
      have : 1 - a^2/4 - (1 - b^2/4) = (b - a) * (b + a) / 4 := by ring
      rw [this, abs_div, abs_mul, abs_sub_comm b a]
      have h4 : |b + a| ≤ 4 := by rw [abs_le]; constructor <;> linarith
      rw [abs_of_pos (by norm_num : (0:ℝ) < 4)]
      nlinarith [abs_nonneg (a - b)]
    have h1 : |Real.sqrt A - Real.sqrt B| * (2 * Real.sqrt m) ≤ |a - b| := by
      calc |Real.sqrt A - Real.sqrt B| * (2 * Real.sqrt m)
          ≤ |Real.sqrt A - Real.sqrt B| * (Real.sqrt A + Real.sqrt B) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _); linarith
        _ = |A - B| := key
        _ ≤ |a - b| := hAB
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · intro r C hr hC
    set t := min (r/2) (min 1 (1 / (4 * (C+1)^2))) with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have htr : t ≤ r/2 := min_le_left _ _
    have htC : t ≤ 1 / (4 * (C+1)^2) := le_trans (min_le_right _ _) (min_le_right _ _)
    refine ⟨2 - t, by linarith, by linarith, ?_, ?_⟩
    · rw [show 2 - t - 2 = -t by ring, abs_neg, abs_of_pos ht0]; linarith
    · rw [show 2 - t - 2 = -t by ring, abs_neg, abs_of_pos ht0, hdef, hdef]
      have h0 : (1:ℝ) - 2^2/4 = 0 := by norm_num
      rw [h0, Real.sqrt_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [Real.lt_sqrt (by positivity)]
      have hCt : C^2 * t ≤ 1/4 := by
        have h4 : 0 < 4 * (C+1)^2 := by positivity
        have : C^2 * t ≤ C^2 * (1 / (4 * (C+1)^2)) := mul_le_mul_of_nonneg_left htC (sq_nonneg C)
        have h5 : C^2 * (1 / (4 * (C+1)^2)) ≤ 1/4 := by
          rw [mul_one_div, div_le_iff₀ h4]; nlinarith
        linarith
      nlinarith
  · intro f g A B ⟨hA, hB⟩ hf hg x y
    calc |g (f x) - g (f y)| ≤ B * |f x - f y| := hg _ _
      _ ≤ B * (A * |x - y|) := mul_le_mul_of_nonneg_left (hf x y) hB
      _ = (B * A) * |x - y| := by ring
