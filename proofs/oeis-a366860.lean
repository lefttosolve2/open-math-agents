import OMAStatements.S_oeis_a366860
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open Filter Topology
open OMA.S_oeis_a366860

theorem OMA.solution : type_of% @OMA.S_oeis_a366860.main := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
  have hp := Real.sqrt_nonneg 21
  have hc : 0 < slope := by unfold slope; nlinarith
  have hc1 : slope < 1 := by unfold slope; nlinarith
  have heq : slope ^ 2 + 3 * slope = 3 := by unfold slope; nlinarith
  constructor
  · have hpos : ∀ n, 0 ≤ cf n := fun n => by
      induction n with
      | zero => simp [cf]
      | succ n ih => rw [cf]; positivity
    have hbd : ∀ n, |cf n - slope| ≤ (1 / 2 : ℝ) ^ n := fun n => by
      induction n with
      | zero => simpa [cf, abs_of_pos hc] using hc1.le
      | succ n ih =>
        have hx := hpos n
        have hden : 0 < 4 + cf n := by linarith
        have hid : cf (n + 1) - slope = (1 - slope) * (cf n - slope) / (4 + cf n) := by
          rw [cf]; field_simp [show 3 + cf n ≠ 0 by linarith, hden.ne',
            show 1 + 1 / (3 + cf n) ≠ 0 by positivity]
          linear_combination -(3 + cf n + 1) * heq
        rw [hid, abs_div, abs_mul, abs_of_nonneg (sub_nonneg.2 hc1.le), abs_of_pos hden,
          pow_succ, div_le_iff₀ hden]
        nlinarith [abs_nonneg (cf n - slope), pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    exact tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
      (fun n => (Real.dist_eq _ _).trans_le (hbd n))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  · let e (n : ℕ) : ℝ := (value n : ℝ) - slope * n
    have hab : ∀ k, value k ≤ k := fun k => Nat.le_of_lt_succ (bounded k).isLt
    have hb : ∀ n, |e n| ≤ 16 * Real.sqrt n := fun n => by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        cases n with
        | zero => simp [e, value, bounded]
        | succ n =>
          set j := value n / 3
          set r := value n % 3
          have hrec : (value (n + 1) : ℝ) = n + 1 - value j := by
            rw [value, bounded, Nat.cast_sub (by have := hab j; have := hab n; omega)]
            push_cast; rfl
          have herr : e (n + 1) = -e j - slope / 3 * e n + (1 - slope + slope / 3 * r) := by
            simp only [e, hrec]; push_cast
            have : (r : ℝ) + 3 * j = value n := by exact_mod_cast (by omega : r + 3 * j = value n)
            nlinarith
          have hroot : 5 * Real.sqrt j ≤ 3 * Real.sqrt (n + 1) := by
            rw [← sq_le_sq₀ (by positivity) (by positivity)]
            have : 3 * (j : ℝ) ≤ n := by exact_mod_cast (by have := hab n; omega : 3 * j ≤ n)
            nlinarith [Real.sq_sqrt (Nat.cast_nonneg j),
              Real.sq_sqrt (show (0 : ℝ) ≤ n + 1 by positivity)]
          have hnroot : Real.sqrt n ≤ Real.sqrt (n + 1) := Real.sqrt_le_sqrt (by linarith)
          have hone : 1 ≤ Real.sqrt (n + 1) := Real.le_sqrt_of_sq_le (by linarith)
          have hjerr := abs_le.1 (ih j (by have := hab n; omega))
          have hnerr := abs_le.1 (ih n (Nat.lt_succ_self n))
          have hr : (r : ℝ) ≤ 3 := by exact_mod_cast (by omega : r ≤ 3)
          rw [herr, abs_le]; push_cast
          constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) r, Real.sqrt_nonneg n]
    refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      ?_ (by simpa using (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul 16)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.dist_eq, show (value n : ℝ) / n - slope = e n / n by simp [e]; field_simp,
      abs_div, abs_of_pos hn']
    exact (div_le_div_of_nonneg_right (hb n) hn'.le).trans_eq
      (by field_simp; nlinarith [Real.sq_sqrt hn'.le])
