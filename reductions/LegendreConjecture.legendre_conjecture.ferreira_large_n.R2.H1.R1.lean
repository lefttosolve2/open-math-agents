import OMAReductions.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R2

-- Credit: @Cameron64
/- A prime sum with truncated Möbius divisor weights.
H1 isolates a uniform approximation on the first half of the square
interval. It follows from a convolution identity with two cutoffs,
floor discrepancies and a bound for the proper prime powers.
H2 asks only for an upper bound relative to an explicit finite center.
Both factors in the remaining sum are above fixed powers of n.
-/

namespace OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R2_H1_R1

open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction

theorem log_eventually : ∀ᶠ n : ℕ in atTop,
    Real.log n + 1 ≤ (n:ℝ)^(1/30:ℝ) := by
  have hr := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/30 by norm_num)).bound
    (show (0:ℝ)<1/2 by norm_num)
  have hs : ∀ᶠ n : ℕ in atTop, ‖Real.log (n:ℝ)‖ ≤
      (1/2:ℝ) * ‖(n:ℝ)^(1/30:ℝ)‖ := tendsto_natCast_atTop_atTop.eventually hr
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/30:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/30 : ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [hs, ht.eventually_ge_atTop 2] with n hn h2
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hn
  linarith [le_abs_self (Real.log n)]

theorem proper_budget : ∀ᶠ n : ℕ in atTop,
    (Nat.log 2 ((n+1)^2) : ℝ) * Real.log (((n+1)^2:ℕ):ℝ) < (n:ℝ)^(9/10:ℝ) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(5/6:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (5/6:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [log_eventually,ht.eventually_gt_atTop 32, eventually_ge_atTop (2:ℕ)] with n hl h32 hn
  let Y := (n+1)^2
  have hy : Y ≤ n^4 := by
    have h : n+1 ≤ n^2 := by nlinarith
    simpa only [← pow_mul] using Nat.pow_le_pow_left h 2
  have hYpos : (1:ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y from Nat.succ_le_of_lt (by unfold Y; positivity))
  have hnp : (0:ℝ) < n := by positivity
  have hYlog : Real.log Y ≤ 4 * (n:ℝ)^(1/30:ℝ) := by
    have h := Real.log_le_log (by linarith : (0:ℝ) < Y) (show (Y:ℝ) ≤ (n:ℝ)^4 by exact_mod_cast hy)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hln := Real.natLog_le_logb Y 2
  simp only [Real.logb, Nat.cast_ofNat] at hln
  have hlog2 : 1/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hle : (Nat.log 2 Y:ℝ) ≤ 8 * (n:ℝ)^(1/30:ℝ) := by
    refine hln.trans ((div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_right hlog2.le (by positivity : 0 ≤ (n:ℝ)^(1/30:ℝ))]
  change (Nat.log 2 Y : ℝ) * Real.log Y < _
  calc
    _ ≤ (8 * (n:ℝ)^(1/30:ℝ)) * (4 * (n:ℝ)^(1/30:ℝ)) :=
      mul_le_mul hle hYlog (Real.log_nonneg hYpos) (by positivity)
    _ = 32 * ((n:ℝ)^(1/30:ℝ) * (n:ℝ)^(1/30:ℝ)) := by ring
    _ < (n:ℝ)^(5/6:ℝ) * ((n:ℝ)^(1/30:ℝ) * (n:ℝ)^(1/30:ℝ)) :=
      mul_lt_mul_of_pos_right h32 (by positivity)
    _ = _ := by rw [← Real.rpow_add hnp, ← Real.rpow_add hnp]; norm_num

/-- Approximation by a prime sum with an explicit error. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop,
  let U := ⌊(n:ℝ)^(2/5:ℝ)⌋₊
  let k := fun d : ℕ => if d ≤ U then (ArithmeticFunction.moebius d : ℝ) else 0
  let C := (n:ℝ) * ∑ d ∈ Icc 1 U, k d / (d:ℝ) *
    (Real.log ((n:ℝ)^2) - Real.log d - ∑ b ∈ Icc 1 n.sqrt, Λ b / (b:ℝ))
  let P := ∑ p ∈ (Ioc n.sqrt ((n^2+n)/(U+1))).filter Nat.Prime,
    Λ p * ∑ a ∈ (Ioc (n^2/p) ((n^2+n)/p)).filter (fun a => U < a),
      ∑ d ∈ a.divisors, k d
  |(∑ q ∈ Ioc (n^2) (n^2+n), Λ q) + P - C| ≤ 4 * (n:ℝ)^(14/15:ℝ)

/-- One-sided bound for primes larger than the square root of n. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop,
  let U := ⌊(n:ℝ)^(2/5:ℝ)⌋₊
  let k := fun d : ℕ => if d ≤ U then (ArithmeticFunction.moebius d : ℝ) else 0
  let C := (n:ℝ) * ∑ d ∈ Icc 1 U, k d / (d:ℝ) *
    (Real.log ((n:ℝ)^2) - Real.log d - ∑ b ∈ Icc 1 n.sqrt, Λ b / (b:ℝ))
  let P := ∑ p ∈ (Ioc n.sqrt ((n^2+n)/(U+1))).filter Nat.Prime,
    Λ p * ∑ a ∈ (Ioc (n^2/p) ((n^2+n)/p)).filter (fun a => U < a),
      ∑ d ∈ a.divisors, k d
  P + 5 * (n:ℝ)^(14/15:ℝ) ≤ C

theorem main : H1 → H2 → OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R2.H1 := by
  intro ha hs
  unfold H1 at ha
  unfold H2 at hs
  filter_upwards [ha, hs, proper_budget, eventually_ge_atTop (1:ℕ)] with n ha hs hb hn
  have hle := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ))
    (show (9/10:ℝ) ≤ 14/15 by norm_num)
  have hsub : Ioc (n^2) (n^2+n) ⊆ Ioo (n^2) ((n+1)^2) := by
    intro m hm
    obtain ⟨lo, hi⟩ := mem_Ioc.mp hm
    exact mem_Ioo.mpr ⟨lo, by nlinarith⟩
  have hmass : (∑ m ∈ Ioc (n^2) (n^2+n), Λ m) ≤ ∑ m ∈ Ioo (n^2) ((n+1)^2), Λ m :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
  dsimp only at ha hs
  linarith [(abs_le.mp ha).1]

end OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R2_H1_R1
