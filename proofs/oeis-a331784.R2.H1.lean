import OMAReductions.R_oeis_a331784_R2
import Mathlib

/-!
Step `oeis-a331784.R2.H1`: the two-sided integer ratio bounds give `b(n)/a(n) → 1`.

For a fixed `m ≥ 1` the integer core says that eventually `a(n) ≥ 1` together with

  `m b(n) ≤ (m+1) a(n)`   and   `m a(n) ≤ (m+1) b(n)`.

Since `a(n), b(n) > 0` in that range, dividing the first by `m a(n)` gives `b/a ≤ 1 + 1/m`, and
dividing the second by `(m+1) a(n)` gives `1 - 1/(m+1) ≤ b/a`.  Hence

  `1 - 1/m ≤ b/a`   and   `b/a - 1 ≤ 1/m`,

so `|b/a - 1| ≤ 1/m`.  Given `ε > 0`, any `m > 1/ε` satisfies `1/m < ε`, which is the claim.
-/

open OMA.S_oeis_a331784

theorem OMA.solution : OMA.R_oeis_a331784_R2.H1 := by
  intro hcore
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt ε⁻¹
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < (m : ℝ) := lt_trans (inv_pos.mpr hε) hm
    exact_mod_cast this
  have hmR : (0 : ℝ) < (m : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) := lt_trans (inv_pos.mpr hε) hm
    exact_mod_cast this
  have hsmall : 1 / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hmR]
    have h1 : (1 : ℝ) < ε * (m : ℝ) := by
      have := mul_lt_mul_of_pos_left hm hε
      rwa [mul_inv_cancel₀ hε.ne'] at this
    linarith
  obtain ⟨N₀, hN⟩ := hcore m hm1
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨ha1, hb1, hb2⟩ := hN n hn
  have haZ : 0 < a n := by omega
  have ha : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast haZ
  have hb : (0 : ℝ) ≤ (b n : ℝ) := Nat.cast_nonneg _
  have hb1R : (m : ℝ) * (b n : ℝ) ≤ ((m : ℝ) + 1) * (a n : ℝ) := by
    have h : ((m * b n : ℕ) : ℝ) ≤ (((m + 1) * a n : ℕ) : ℝ) := by exact_mod_cast hb1
    push_cast at h
    linarith
  have hb2R : (m : ℝ) * (a n : ℝ) ≤ ((m : ℝ) + 1) * (b n : ℝ) := by
    have h : ((m * a n : ℕ) : ℝ) ≤ (((m + 1) * b n : ℕ) : ℝ) := by exact_mod_cast hb2
    push_cast at h
    linarith
  have hm1R : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  -- upper bound on `b/a - 1`
  have hupper : (b n : ℝ) / (a n : ℝ) - 1 ≤ 1 / (m : ℝ) := by
    rw [div_sub_one (ne_of_gt ha), div_le_iff₀ ha]
    have hmeq : (1 / (m : ℝ)) * (a n : ℝ) = (a n : ℝ) / (m : ℝ) := by ring
    rw [hmeq, le_div_iff₀ hmR]
    nlinarith [hb1R]
  -- lower bound on `b/a - 1`
  have hlower : (m : ℝ) / ((m : ℝ) + 1) ≤ (b n : ℝ) / (a n : ℝ) := by
    rw [div_le_div_iff₀ hm1R ha]
    nlinarith [hb2R]
  have hstep : 1 / ((m : ℝ) + 1) ≤ 1 / (m : ℝ) := by
    rw [div_le_div_iff₀ hm1R hmR]
    nlinarith
  have hid : (1 : ℝ) - (m : ℝ) / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) := by
    have hmne : (m : ℝ) + 1 ≠ 0 := ne_of_gt hm1R
    field_simp
    ring
  rw [Real.dist_eq, abs_lt]
  constructor
  · have h1 : (1 : ℝ) - (b n : ℝ) / (a n : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
      linarith [hlower, hid]
    linarith
  · linarith
