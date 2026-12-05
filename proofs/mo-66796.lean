import OMAStatements.S_mo_66796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_66796.main := by
  intro α β γ θ₁ θ₂ A Q u v p q hα hβ hγ hu hQ h1 h2 hq1 hqQ h3 h4
  by_contra hcon
  rw [ge_iff_le, not_le] at hcon
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hQ2 : (0 : ℝ) < Q ^ 2 := by positivity
  have hT : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  have hβ' : 0 < |β| := abs_pos.mpr hβ
  have hU : (0 : ℝ) ≤ |(u : ℝ)| := abs_nonneg _
  have hE1 : |(u : ℝ) * (α / β) + v + γ / β| < 1 / Q ^ 2 := by
    have e : (u : ℝ) * α + v * β + γ = β * ((u : ℝ) * (α / β) + v + γ / β) := by
      field_simp
    rw [e, abs_mul] at hcon
    have h5 : |β| * |(u : ℝ) * (α / β) + v + γ / β| < |β| * (1 / Q ^ 2) := by
      rw [mul_one_div]; exact hcon
    exact lt_of_mul_lt_mul_left h5 hβ'.le
  have hid : (q : ℝ) * θ₂ - ((-(u * p + q * v) : ℤ) : ℝ) =
      q * (((u : ℝ) * (α / β) + v + γ / β) + u * (θ₁ - α / β) + (θ₂ - γ / β))
        + (-(u * (q * (θ₁ - (p : ℝ) / q)))) := by
    push_cast; field_simp; ring
  have hr := round_le ((q : ℝ) * θ₂) (-(u * p + q * v))
  rw [hid] at hr
  generalize (u : ℝ) * (α / β) + v + γ / β = e1 at hE1 hr
  generalize θ₁ - α / β = e2 at h1 hr
  generalize θ₂ - γ / β = e3 at h2 hr
  generalize θ₁ - (p : ℝ) / q = e4 at h3 hr
  have hs : (q : ℝ) ^ 2 * (1 / Q ^ 2) ≤ 1 := by
    rw [mul_one_div, div_le_one hQ2]
    exact pow_le_pow_left₀ hq0.le hqQ 2
  have b1 : (q : ℝ) ^ 2 * |e1| < 1 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hE1 hT) hs
  have b3 : (q : ℝ) ^ 2 * |e3| < 1 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left h2 hT) hs
  have b2 : (q : ℝ) ^ 2 * |e2| ≤ 1 / 100 := by
    have h6 : (1 : ℝ) / (100 * Q ^ 2) = (1 / Q ^ 2) / 100 := by field_simp
    rw [h6] at h1
    have h7 := mul_lt_mul_of_pos_left h1 hT
    linarith
  have b4 : (q : ℝ) ^ 2 * |e4| ≤ 1 := by
    have h7 := mul_lt_mul_of_pos_left h3 hT
    rw [mul_one_div, div_self hT.ne'] at h7
    exact h7.le
  have habs : |(q : ℝ) * (e1 + u * e2 + e3) + (-(u * (q * e4)))| ≤
      q * (|e1| + |(u : ℝ)| * |e2| + |e3|) + |(u : ℝ)| * (q * |e4|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos hq0]
    have h8 := abs_add_three e1 (u * e2) e3
    rw [abs_mul] at h8
    have h9 := mul_le_mul_of_nonneg_left h8 hq0.le
    linarith
  have hfin : (q : ℝ) * |(q : ℝ) * θ₂ - round ((q : ℝ) * θ₂)| < 1.01 * A + 2 := by
    have h10 := mul_le_mul_of_nonneg_left (hr.trans habs) hq0.le
    have h11 : |(u : ℝ)| * ((q : ℝ) ^ 2 * |e2|) ≤ A * (1 / 100) :=
      mul_le_mul hu b2 (by positivity) (hU.trans hu)
    have h12 : |(u : ℝ)| * ((q : ℝ) ^ 2 * |e4|) ≤ A * 1 :=
      mul_le_mul hu b4 (by positivity) (hU.trans hu)
    nlinarith
  linarith
