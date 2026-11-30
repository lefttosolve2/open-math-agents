import OMAStatements.S_mo_66796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_66796.main := by
  intro α β γ θ₁ θ₂ A Q u v p q hα hβ hγ hu hQ h1 h2 hq1 hqQ h3 hdist
  by_contra hcon
  have hΛ : |(u : ℝ) * α + (v : ℝ) * β + γ| < |β| / Q ^ 2 := lt_of_not_ge hcon
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  have hβpos : 0 < |β| := abs_pos.mpr hβ
  have hQ2 : 0 < Q ^ 2 := by positivity
  have hA : 0 ≤ A := le_trans (abs_nonneg _) hu
  set Λ := (u : ℝ) * α + (v : ℝ) * β + γ with hΛdef
  have hL : |Λ / β| < 1 / Q ^ 2 := by
    rw [abs_div, div_lt_iff₀ hβpos]
    calc |Λ| < |β| / Q ^ 2 := hΛ
      _ = 1 / Q ^ 2 * |β| := by ring
  have hid : (q : ℝ) * θ₂ - ((-(u * p + q * v) : ℤ) : ℝ)
      = (q : ℝ) * (Λ / β) + (u : ℝ) * q * (θ₁ - α / β) - (u : ℝ) * q * (θ₁ - (p : ℝ) / q)
        - (q : ℝ) * (γ / β - θ₂) := by
    rw [hΛdef]
    push_cast
    field_simp
    ring
  have hround := round_le ((q : ℝ) * θ₂) (-(u * p + q * v))
  rw [hid] at hround
  have ha : |(q : ℝ) * (Λ / β)| ≤ q * (1 / Q ^ 2) := by
    rw [abs_mul, abs_of_pos hqpos]
    exact mul_le_mul_of_nonneg_left hL.le hqpos.le
  have ha' : |(q : ℝ) * (Λ / β)| < q * (1 / Q ^ 2) := by
    rw [abs_mul, abs_of_pos hqpos]
    exact mul_lt_mul_of_pos_left hL hqpos
  have hb : |(u : ℝ) * q * (θ₁ - α / β)| ≤ A * q * (1 / (100 * Q ^ 2)) := by
    rw [abs_mul, abs_mul, abs_of_pos hqpos]
    gcongr
  have hc : |(u : ℝ) * q * (θ₁ - (p : ℝ) / q)| ≤ A * q * (1 / (q : ℝ) ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos hqpos]
    gcongr
  have hd : |(q : ℝ) * (γ / β - θ₂)| ≤ q * (1 / Q ^ 2) := by
    rw [abs_mul, abs_of_pos hqpos, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left h2.le hqpos.le
  have tri : |(q : ℝ) * (Λ / β) + (u : ℝ) * q * (θ₁ - α / β) - (u : ℝ) * q * (θ₁ - (p : ℝ) / q)
        - (q : ℝ) * (γ / β - θ₂)| ≤ |(q : ℝ) * (Λ / β)| + |(u : ℝ) * q * (θ₁ - α / β)|
          + |(u : ℝ) * q * (θ₁ - (p : ℝ) / q)| + |(q : ℝ) * (γ / β - θ₂)| := by
    have e1 := abs_sub ((q : ℝ) * (Λ / β) + (u : ℝ) * q * (θ₁ - α / β) - (u : ℝ) * q * (θ₁ - (p : ℝ) / q))
      ((q : ℝ) * (γ / β - θ₂))
    have e2 := abs_sub ((q : ℝ) * (Λ / β) + (u : ℝ) * q * (θ₁ - α / β))
      ((u : ℝ) * q * (θ₁ - (p : ℝ) / q))
    have e3 := abs_add_le ((q : ℝ) * (Λ / β)) ((u : ℝ) * q * (θ₁ - α / β))
    linarith
  set d := |(q : ℝ) * θ₂ - (round ((q : ℝ) * θ₂) : ℝ)| with hd_def
  have hdlt : d < q * (1 / Q ^ 2) + A * q * (1 / (100 * Q ^ 2)) + A * q * (1 / (q : ℝ) ^ 2)
      + q * (1 / Q ^ 2) := by
    linarith
  have hmul : (q : ℝ) * d < q * (q * (1 / Q ^ 2) + A * q * (1 / (100 * Q ^ 2))
      + A * q * (1 / (q : ℝ) ^ 2) + q * (1 / Q ^ 2)) := mul_lt_mul_of_pos_left hdlt hqpos
  set t := (q : ℝ) ^ 2 / Q ^ 2 with ht
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hQ2]
    have : (q : ℝ) ^ 2 ≤ Q ^ 2 := by
      have := hqpos.le
      nlinarith
    exact this
  have ht0 : 0 ≤ t := by positivity
  have heq : (q : ℝ) * (q * (1 / Q ^ 2) + A * q * (1 / (100 * Q ^ 2))
      + A * q * (1 / (q : ℝ) ^ 2) + q * (1 / Q ^ 2)) = 2 * t + A * t / 100 + A := by
    rw [ht]
    field_simp
    ring
  rw [heq] at hmul
  have : A * t ≤ A := by nlinarith
  linarith
