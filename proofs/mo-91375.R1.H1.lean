import OMAReductions.R_mo_91375_R1
import Mathlib

/-!
# Proof of `mo-91375.R1.H1`

Bridge: `Nat.log 2 k ≤ logb 2 k = log k / log 2 ≤ 2 log k`. Given `c > 0` pick `j > 2/c`; eventually
`j L(k) ≤ k Nat.log 2 k ≤ 2 k log k ≤ c j k log k`, so `L(k) ≤ c k log k`.
-/

open Filter in
theorem OMA.solution : OMA.R_mo_91375_R1.H1 := by
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨j, hj⟩ := exists_nat_gt (2 / c)
  have hjR : (0 : ℝ) < j := lt_of_le_of_lt (by positivity) hj
  have hj0 : 0 < j := by exact_mod_cast hjR
  have hcj : 2 ≤ c * j := by
    rw [div_lt_iff₀ hc] at hj
    linarith
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  filter_upwards [h j hj0] with k hk
  have hl : 0 ≤ Real.log k := Real.log_natCast_nonneg _
  have key : ((Nat.log 2 k : ℕ) : ℝ) ≤ 2 * Real.log k := by
    have h1 := Real.natLog_le_logb k 2
    rw [Real.logb] at h1
    push_cast at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hR : (j : ℝ) * (OMA.S_mo_91375.leastTerms k : ℝ) ≤ (k : ℝ) * ((Nat.log 2 k : ℕ) : ℝ) := by
    exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hX : 0 ≤ (k : ℝ) * Real.log k := mul_nonneg hk0 hl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hX]
  have h2 : (j : ℝ) * (OMA.S_mo_91375.leastTerms k : ℝ) ≤ 2 * ((k : ℝ) * Real.log k) := by
    nlinarith [mul_le_mul_of_nonneg_left key hk0]
  nlinarith [mul_le_mul_of_nonneg_right hcj hX]
