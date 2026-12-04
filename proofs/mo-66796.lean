import OMAStatements.S_mo_66796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_66796.main := by
  intro α β γ θ₁ θ₂ A Q u v p q hα hβ hγ hu hQ h1 h2 hq1 hqQ hp hround
  have hq : (0 : ℝ) < q := by exact_mod_cast hq1
  have hA : 0 ≤ A := le_trans (abs_nonneg _) hu
  set d1 := α / β - θ₁ with hd1
  set d2 := γ / β - θ₂ with hd2
  set s := (u : ℝ) * θ₁ + u * d1 + v + θ₂ + d2 with hs
  have hΛ : (u : ℝ) * α + v * β + γ = β * s := by
    simp only [hs, hd1, hd2]
    field_simp
    ring
  have key : |(q : ℝ) * θ₂ - round ((q : ℝ) * θ₂)| ≤
      |(q : ℝ) * θ₂ - ((-(u * p + (q : ℤ) * v) : ℤ) : ℝ)| := round_le _ _
  have expand : (q : ℝ) * θ₂ - ((-(u * p + (q : ℤ) * v) : ℤ) : ℝ) =
      q * s - (u * (q * θ₁ - p) + u * q * d1 + q * d2) := by
    push_cast
    simp only [hs]
    ring
  rw [expand] at key
  -- the three error terms
  have e1 : (q : ℝ) * |(q : ℝ) * θ₁ - p| < 1 := by
    have : (q : ℝ) * θ₁ - p = q * (θ₁ - p / q) := by field_simp
    rw [this, abs_mul, abs_of_pos hq, ← mul_assoc]
    have h := mul_lt_mul_of_pos_left hp (by positivity : (0 : ℝ) < q * q)
    have hq2 : (q : ℝ) * q * (1 / (q : ℝ) ^ 2) = 1 := by field_simp
    linarith
  have hqQ2 : (q : ℝ) ^ 2 ≤ Q ^ 2 := by
    have : (0 : ℝ) ≤ q := hq.le
    nlinarith
  have hQ2 : 0 < Q ^ 2 := by positivity
  have e2 : (q : ℝ) ^ 2 * |d1| ≤ 1 / 100 := by
    have hd : |d1| < 1 / (100 * Q ^ 2) := by
      rw [hd1, abs_sub_comm]; exact h1
    have : (q : ℝ) ^ 2 * |d1| ≤ Q ^ 2 * (1 / (100 * Q ^ 2)) := by
      apply mul_le_mul hqQ2 hd.le (abs_nonneg _) hQ2.le
    have h3 : Q ^ 2 * (1 / (100 * Q ^ 2)) = 1 / 100 := by field_simp
    linarith
  have e3 : (q : ℝ) ^ 2 * |d2| ≤ 1 := by
    have hd : |d2| < 1 / Q ^ 2 := by
      rw [hd2, abs_sub_comm]; exact h2
    have : (q : ℝ) ^ 2 * |d2| ≤ Q ^ 2 * (1 / Q ^ 2) := by
      apply mul_le_mul hqQ2 hd.le (abs_nonneg _) hQ2.le
    have h3 : Q ^ 2 * (1 / Q ^ 2) = 1 := by field_simp
    linarith
  -- triangle inequality
  have tri : |(q : ℝ) * s - (u * (q * θ₁ - p) + u * q * d1 + q * d2)| ≤
      q * |s| + |(u : ℝ)| * |(q : ℝ) * θ₁ - p| + |(u : ℝ)| * q * |d1| + q * |d2| := by
    have := abs_sub (q * s) (u * (q * θ₁ - p) + u * q * d1 + q * d2)
    have h4 := abs_add_three ((u : ℝ) * (q * θ₁ - p)) (u * q * d1) (q * d2)
    simp only [abs_mul, abs_of_pos hq] at this h4
    linarith
  have hsum : 1.01 * A + 2 ≤ (q : ℝ) ^ 2 * |s| + A + A / 100 + 1 := by
    have m1 : (q : ℝ) * (|(u : ℝ)| * |(q : ℝ) * θ₁ - p|) ≤ A := by
      have : (q : ℝ) * (|(u : ℝ)| * |(q : ℝ) * θ₁ - p|) = |(u : ℝ)| * (q * |(q : ℝ) * θ₁ - p|) := by ring
      rw [this]
      calc |(u : ℝ)| * (q * |(q : ℝ) * θ₁ - p|) ≤ A * 1 :=
            mul_le_mul hu e1.le (by positivity) hA
        _ = A := by ring
    have m2 : (q : ℝ) * (|(u : ℝ)| * q * |d1|) ≤ A / 100 := by
      have : (q : ℝ) * (|(u : ℝ)| * q * |d1|) = |(u : ℝ)| * ((q : ℝ) ^ 2 * |d1|) := by ring
      rw [this]
      calc |(u : ℝ)| * ((q : ℝ) ^ 2 * |d1|) ≤ A * (1 / 100) :=
            mul_le_mul hu e2 (by positivity) hA
        _ = A / 100 := by ring
    have m3 : (q : ℝ) * (q * |d2|) ≤ 1 := by
      have : (q : ℝ) * (q * |d2|) = (q : ℝ) ^ 2 * |d2| := by ring
      rw [this]; exact e3
    have hk := mul_le_mul_of_nonneg_left (key.trans tri) hq.le
    have : (q : ℝ) * (q * |s| + |(u : ℝ)| * |(q : ℝ) * θ₁ - p| + |(u : ℝ)| * q * |d1| + q * |d2|)
        = (q : ℝ) ^ 2 * |s| + q * (|(u : ℝ)| * |(q : ℝ) * θ₁ - p|) + q * (|(u : ℝ)| * q * |d1|)
          + q * (q * |d2|) := by ring
    rw [this] at hk
    linarith
  have hs1 : 1 ≤ (q : ℝ) ^ 2 * |s| := by linarith
  have hs2 : 1 ≤ Q ^ 2 * |s| := le_trans hs1 (mul_le_mul_of_nonneg_right hqQ2 (abs_nonneg _))
  rw [hΛ, abs_mul, ge_iff_le, div_le_iff₀ hQ2]
  have hb : 0 ≤ |β| := abs_nonneg _
  nlinarith
