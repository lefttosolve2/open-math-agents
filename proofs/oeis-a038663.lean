import OMAStatements.S_oeis_a038663
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

open OMA.S_oeis_a038663 Filter Topology

theorem OMA.solution : type_of% @OMA.S_oeis_a038663.main := by
  let R (k : ℕ) : ℝ := 1 / (Nat.fib (k + 2) : ℝ)
  let S (n k : ℕ) : ℝ := ((n / Nat.fib (k + 2) : ℕ) : ℝ) / n
  have hfib (k : ℕ) : (k + 1) ^ 2 ≤ 4 * Nat.fib (k + 2) := by
    induction k with
    | zero => decide
    | succ k ih =>
      by_cases hs : k < 2
      · interval_cases k <;> decide
      · have := Nat.le_fib_add_one (k + 1); have := Nat.fib_add_two (n := k + 1); nlinarith
  have hfp (k : ℕ) : 0 < (Nat.fib (k + 2) : ℝ) := by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < k + 2)
  have hsum : Summable R := by
    have hs : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ 2) 1).mpr
          (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    refine Summable.of_nonneg_of_le (fun k => by dsimp [R]; positivity) (fun k => ?_) (hs.mul_left 4)
    have hk : ((k : ℝ) + 1) ^ 2 ≤ 4 * (Nat.fib (k + 2) : ℝ) := by exact_mod_cast hfib k
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (hfp k) (by positivity)]
    simpa only [one_mul] using hk
  have hsb (n k : ℕ) (hn : 0 < n) : R k - 1 / (n : ℝ) ≤ S n k ∧ S n k ≤ R k := by
    have hd := hfp k; have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have qr : ((n % Nat.fib (k + 2) : ℕ) : ℝ) + (Nat.fib (k + 2) : ℝ) * ((n / Nat.fib (k + 2) : ℕ) : ℝ) = n := by
      exact_mod_cast Nat.mod_add_div n (Nat.fib (k + 2))
    have sm : ((n % Nat.fib (k + 2) : ℕ) : ℝ) < (Nat.fib (k + 2) : ℝ) := by
      exact_mod_cast Nat.mod_lt n (Nat.fib_pos.mpr (by omega))
    have ps : 0 ≤ ((n % Nat.fib (k + 2) : ℕ) : ℝ) := by positivity
    refine ⟨?_, ?_⟩
    · dsimp [R, S]; rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hd hn']; nlinarith
    · dsimp [R, S]; rw [div_le_div_iff₀ hn' hd]; nlinarith
  have hpt (k : ℕ) : Tendsto (fun n => S n k) atTop (𝓝 (R k)) := by
    have lo : Tendsto (fun n : ℕ => R k - 1 / (n : ℝ)) atTop (𝓝 (R k)) := by
      simpa using (tendsto_const_nhds (x := R k)).sub (tendsto_const_div_atTop_nhds_zero_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn using (hsb n k hn).1
    · filter_upwards [eventually_gt_atTop 0] with n hn using (hsb n k hn).2
  have hlim : Tendsto (fun n : ℕ => value n / n) atTop (𝓝 (∑' k, R k)) := by
    simpa only [S, tsum_div_const, value] using
      tendsto_tsum_of_dominated_convergence (f := S) (g := R) hsum hpt (by
        filter_upwards [eventually_gt_atTop 0] with n hn k
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ S n k by dsimp [S]; positivity)]
        exact (hsb n k hn).2)
  have hid : reciprocalConstant - 1 = ∑' k, R k := by
    have hs : Summable fun k : ℕ => 1 / (Nat.fib (k + 1) : ℝ) := (summable_nat_add_iff 1).mp hsum
    dsimp [reciprocalConstant]; rw [hs.tsum_eq_zero_add]; simp [R, Nat.add_assoc]
  have pos : 0 < ∑' k, R k := hsum.tsum_pos (fun k => by dsimp [R]; positivity) 0 (by norm_num [R, Nat.fib])
  have h := hlim.div_const (∑' k, R k)
  rw [div_self pos.ne'] at h
  simpa only [hid, div_div, mul_comm] using h
