import OMAStatements.S_arxiv_2205_14416
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace D7Resolvent2205

lemma stronger_six (q : ℝ) (a b : ℂ) (hq : 0 < q)
    (hqa : q ≤ a.re) (hqb : q ≤ b.re) (hab : ‖a - b‖ ≤ q) :
    (a⁻¹).re ≤ 6 * (b⁻¹).re := by
  have ha : 0 < a.re := lt_of_lt_of_le hq hqa
  have hb : 0 < b.re := lt_of_lt_of_le hq hqb
  have hA : a.re ^ 2 ≤ Complex.normSq a := by
    simp only [Complex.normSq_apply]
    nlinarith [sq_nonneg a.im]
  have hB : b.re ^ 2 ≤ Complex.normSq b := by
    simp only [Complex.normSq_apply]
    nlinarith [sq_nonneg b.im]
  have hApos : 0 < Complex.normSq a := by nlinarith
  have hBpos : 0 < Complex.normSq b := by nlinarith
  have hre : a.re ≤ 2 * b.re := by
    have hh := (Complex.re_le_norm (a - b)).trans hab
    simp only [Complex.sub_re] at hh
    linarith
  have hn : ‖b‖ ≤ ‖a‖ + q := by
    calc
      ‖b‖ = ‖a + (b - a)‖ := by congr 1; abel
      _ ≤ ‖a‖ + ‖b - a‖ := norm_add_le _ _
      _ ≤ ‖a‖ + q := by rw [norm_sub_rev]; exact add_le_add le_rfl hab
  have hBs : Complex.normSq b ≤ 2 * Complex.normSq a + 2 * q ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖a‖ - q), norm_nonneg a, norm_nonneg b]
  have hqprod : q ^ 2 ≤ b.re * a.re := by
    calc
      q ^ 2 = q * q := by ring
      _ ≤ b.re * q := mul_le_mul_of_nonneg_right hqb hq.le
      _ ≤ b.re * a.re := mul_le_mul_of_nonneg_left hqa hb.le
  have hsmall : a.re * q ^ 2 ≤ b.re * Complex.normSq a := by
    calc
      a.re * q ^ 2 ≤ a.re * (b.re * a.re) :=
        mul_le_mul_of_nonneg_left hqprod ha.le
      _ = b.re * a.re ^ 2 := by ring
      _ ≤ b.re * Complex.normSq a := mul_le_mul_of_nonneg_left hA hb.le
  have hlarge : a.re * Complex.normSq b ≤ 6 * b.re * Complex.normSq a := by
    have h₁ := mul_le_mul_of_nonneg_left hBs ha.le
    have h₂ := mul_le_mul_of_nonneg_right hre hApos.le
    nlinarith
  rw [Complex.inv_re, Complex.inv_re]
  rw [show 6 * (b.re / Complex.normSq b) = (6 * b.re) / Complex.normSq b by ring]
  exact (div_le_div_iff₀ hApos hBpos).mpr hlarge

lemma root : ∀ (q : ℝ) (z w : ℂ), 0 < q → 0 ≤ z.re → 0 ≤ w.re → ‖z - w‖ ≤ q →
    (1 / ((q : ℂ) + z)).re ≤ 8 * (1 / ((q : ℂ) + w)).re := by
  intro q z w hq hz hw hd
  have hqa : q ≤ ((q : ℂ) + z).re := by simpa using hz
  have hqb : q ≤ ((q : ℂ) + w).re := by simpa using hw
  have hh := stronger_six q ((q : ℂ) + z) ((q : ℂ) + w) hq hqa hqb
    (by simpa only [add_sub_add_left_eq_sub] using hd)
  have hn : 0 ≤ (((q : ℂ) + w)⁻¹).re := by
    rw [Complex.inv_re]
    exact div_nonneg (by simpa using add_nonneg hq.le hw) (Complex.normSq_nonneg _)
  simpa only [one_div] using (le_trans hh (by linarith :
    6 * (((q : ℂ) + w)⁻¹).re ≤ 8 * (((q : ℂ) + w)⁻¹).re))

end D7Resolvent2205

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_14416.main := D7Resolvent2205.root
