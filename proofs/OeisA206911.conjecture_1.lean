import FormalConjectures.OEIS.«206911»

/-! Following the normalized exponentials in the previous proof by joshuadc11 and Genbox,
use both monotone sequences for Euler's constant to bound the first difference. -/

open OeisA206911 Real in
theorem OMA.solution : type_of% @OeisA206911.conjecture_1 := by
  intro n hn
  by_cases h : n < 5
  · interval_cases n <;> norm_num [diff,a_1,a_2,a_3,a_4,a_5]
  let E (k : ℕ) := exp (harmonic k : ℝ)
  have pos : (0 : ℝ) < n := by positivity
  have low := exp_le_exp.mpr (strictMono_eulerMascheroniSeq.monotone (Nat.zero_le n))
  have inc := exp_le_exp.mpr (strictMono_eulerMascheroniSeq (Nat.lt_succ_self n)).le
  have dec := exp_le_exp.mpr (strictAnti_eulerMascheroniSeq' (Nat.lt_succ_self n)).le
  have top := exp_le_exp.mpr (strictAnti_eulerMascheroniSeq'.antitone (show 5 ≤ n by omega))
  rw [eulerMascheroniSeq_zero,exp_zero] at low
  simp only [eulerMascheroniSeq,eulerMascheroniSeq',if_neg (show n ≠ 0 by omega),
    Nat.succ_ne_zero, Nat.ofNat_pos.ne', if_false, Nat.cast_add_one,
    exp_sub,exp_log (by positivity : (0:ℝ) < n),
    exp_log (by positivity : (0:ℝ) < n+1),exp_log (by positivity : (0:ℝ) < n+1+1)] at *
  norm_num [exp_log (by norm_num : (0:ℝ) < 5)] at top
  have b := a_5
  change 5 + (⌊E 5 - 1⌋).toNat = 13 at b
  have f := Int.floor_le_iff.mp (show ⌊E 5 - 1⌋ ≤ 8 by omega)
  norm_num at f
  field_simp at low inc dec top
  norm_num [E] at f
  have u : E n ≤ 2*n := by unfold E; nlinarith
  have v : E (n+1) ≤ E n + 2 := by
    apply le_of_mul_le_mul_left _ pos
    unfold E at *
    nlinarith
  have lo : ⌊E n - 1⌋ + 1 ≤ ⌊E (n+1) - 1⌋ :=
    Int.le_floor.mpr (by push_cast; unfold E; nlinarith [Int.floor_le (E n - 1)])
  have hi : ⌊E (n+1) - 1⌋ ≤ ⌊E n - 1⌋ + 2 :=
    Int.floor_le_iff.mpr (by push_cast; linarith [Int.lt_floor_add_one (E n - 1)])
  have : 0 ≤ ⌊E n - 1⌋ := Int.floor_nonneg.mpr (by unfold E; linarith)
  unfold diff a
  unfold E at lo hi this
  omega
