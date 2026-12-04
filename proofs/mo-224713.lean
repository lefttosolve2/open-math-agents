import OMAStatements.S_mo_224713
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_224713.main := by
  intro a ha s hs
  have hr0 : 0 < Real.exp (-a) := Real.exp_pos _
  have hr1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  -- Step 1: termwise bound by the geometric series
  have hbound : ∀ n : ℕ,
      ‖(Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)‖ ≤ Real.exp (-a) ^ n := by
    intro n
    have h1 : Real.exp (-a * n) = Real.exp (-a) ^ n := by
      rw [← Real.exp_nat_mul, mul_comm]
    have h2 : ‖((n : ℂ) + 1) ^ (-s)‖ ≤ 1 := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by simp
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      · simp only [Complex.neg_re]
        linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, h1]
    calc Real.exp (-a) ^ n * ‖((n : ℂ) + 1) ^ (-s)‖ ≤ Real.exp (-a) ^ n * 1 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Real.exp (-a) ^ n := mul_one _
  -- Step 2: summability
  have hsum : Summable (fun n : ℕ => (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one hr0.le hr1) hbound
  -- Step 3: split off the n = 0 term, which equals 1
  have hF0 : (Real.exp (-a * ((0 : ℕ) : ℝ)) : ℂ) * (((0 : ℕ) : ℂ) + 1) ^ (-s) = 1 := by
    simp
  have htail : (∑' n : ℕ, (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)) - 1 =
      ∑' n : ℕ, (Real.exp (-a * ((n + 1 : ℕ) : ℝ)) : ℂ) * (((n + 1 : ℕ) : ℂ) + 1) ^ (-s) := by
    rw [hsum.tsum_eq_zero_add, hF0]
    ring
  have hgeo : HasSum (fun n : ℕ => Real.exp (-a) ^ (n + 1))
      (Real.exp (-a) / (1 - Real.exp (-a))) := by
    have h := (hasSum_geometric_of_lt_one hr0.le hr1).mul_left (Real.exp (-a))
    simpa [pow_succ', div_eq_mul_inv] using h
  have hnorm : ‖(∑' n : ℕ, (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)) - 1‖ ≤
      Real.exp (-a) / (1 - Real.exp (-a)) := by
    rw [htail]
    exact tsum_of_norm_bounded hgeo (fun n => hbound (n + 1))
  refine ⟨hsum, hnorm, ?_⟩
  -- Step 4: for a > log 2 the error bound is below 1
  intro hlog hzero
  rw [hzero, zero_sub, norm_neg, norm_one] at hnorm
  have hr2 : Real.exp (-a) < 1 / 2 := by
    have h : Real.exp (-a) < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_neg (Real.log 2), Real.exp_log (by norm_num)] at h
    rw [one_div]
    exact h
  have hlt : Real.exp (-a) / (1 - Real.exp (-a)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith
