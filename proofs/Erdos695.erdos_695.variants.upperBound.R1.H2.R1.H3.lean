import OMAReductions.R_Erdos695_erdos_695_variants_upperBound_R1_H2_R1
import Mathlib

/-! Converting the bound `log q_n ≤ D (n+1) log (n+2)` into the shape
`q_n ≤ exp ((n+1) (log (n+1)) ^ (1 + o(1)))`. The exponent correction is
`o n = log (D log (n+2)) / log (log (n+1)) - 1`, which makes
`(log (n+1)) ^ (1 + o n) = D log (n+2)` exactly for `n ≥ 1`, and gives the
exponent `0` at `n = 0` (so the right side is `exp 1 ≥ 2 = q 0`). -/

namespace Erdos695UpperR1H2R1H3

open Filter Real

lemma one_lt_log_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 < log ((n : ℝ) + 1) := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have h3 : (3 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  linarith [Real.exp_one_lt_d9]

lemma loglog_ne {n : ℕ} (hn : 1 ≤ n) : log (log ((n : ℝ) + 1)) ≠ 0 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have h1 : n = 1 := by omega
    subst h1
    have e : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
    rw [e]
    exact (Real.log_neg (Real.log_pos (by norm_num)) (by linarith [Real.log_two_lt_d9])).ne
  · exact (Real.log_pos (one_lt_log_of_two_le h)).ne'

lemma o_bound (D : ℝ) (hD : 0 < D) {n : ℕ} (hn : 2 ≤ n) :
    ‖log (D * log ((n : ℝ) + 2)) / log (log ((n : ℝ) + 1)) - 1‖ ≤
      (|log D| + log 2) / log (log ((n : ℝ) + 1)) := by
  have hL := one_lt_log_of_two_le hn
  have hLL : 0 < log (log ((n : ℝ) + 1)) := Real.log_pos hL
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hmono : log ((n : ℝ) + 1) ≤ log ((n : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hL2 : 0 < log ((n : ℝ) + 2) := by linarith
  have hup : log ((n : ℝ) + 2) ≤ 2 * log ((n : ℝ) + 1) := by
    have : log (((n : ℝ) + 1) ^ 2) = 2 * log ((n : ℝ) + 1) := by
      rw [Real.log_pow]; norm_num
    rw [← this]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h1 : log (log ((n : ℝ) + 1)) ≤ log (log ((n : ℝ) + 2)) :=
    Real.log_le_log (by linarith) hmono
  have h2 : log (log ((n : ℝ) + 2)) ≤ log 2 + log (log ((n : ℝ) + 1)) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log hL2 hup
  have hB : log (D * log ((n : ℝ) + 2)) = log D + log (log ((n : ℝ) + 2)) :=
    Real.log_mul hD.ne' hL2.ne'
  have e : log (D * log ((n : ℝ) + 2)) / log (log ((n : ℝ) + 1)) - 1 =
      (log D + (log (log ((n : ℝ) + 2)) - log (log ((n : ℝ) + 1)))) /
        log (log ((n : ℝ) + 1)) := by
    rw [hB]; field_simp; ring
  rw [e, Real.norm_eq_abs, abs_div, abs_of_pos hLL]
  apply div_le_div_of_nonneg_right _ hLL.le
  have habs := abs_add_le (log D) (log (log ((n : ℝ) + 2)) - log (log ((n : ℝ) + 1)))
  have : |log (log ((n : ℝ) + 2)) - log (log ((n : ℝ) + 1))| ≤ log 2 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  linarith

lemma tendsto_loglog : Tendsto (fun n : ℕ => log (log ((n : ℝ) + 1))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))

end Erdos695UpperR1H2R1H3

open Erdos695UpperR1H2R1H3 Filter Real in
theorem OMA.solution : OMA.R_Erdos695_erdos_695_variants_upperBound_R1_H2_R1.H3 := by
  intro D hD
  refine ⟨fun n => log (D * log ((n : ℝ) + 2)) / log (log ((n : ℝ) + 1)) - 1, ?_, ?_⟩
  · show _ =o[atTop] (fun _ : ℕ => (1 : ℝ))
    rw [Asymptotics.isLittleO_one_iff ℝ]
    apply squeeze_zero_norm' (a := fun n : ℕ => (|log D| + log 2) / log (log ((n : ℝ) + 1)))
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact o_bound D hD hn
    · exact tendsto_const_nhds.div_atTop tendsto_loglog
  · intro q hq0 hqpos hq n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      have : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simpa [hq0] using this
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hLpos : 0 < log ((n : ℝ) + 1) := Real.log_pos (by linarith)
      have hL2 : 0 < log ((n : ℝ) + 2) := Real.log_pos (by linarith)
      have hB : 0 < D * log ((n : ℝ) + 2) := mul_pos hD hL2
      have hne := loglog_ne hn
      have hpow : log ((n : ℝ) + 1) ^
          (1 + (log (D * log ((n : ℝ) + 2)) / log (log ((n : ℝ) + 1)) - 1)) =
          D * log ((n : ℝ) + 2) := by
        rw [Real.rpow_def_of_pos hLpos]
        have : log (log ((n : ℝ) + 1)) *
            (1 + (log (D * log ((n : ℝ) + 2)) / log (log ((n : ℝ) + 1)) - 1)) =
            log (D * log ((n : ℝ) + 2)) := by
          field_simp; ring
        rw [this, Real.exp_log hB]
      show q n ≤ exp (((n : ℝ) + 1) * log ((n : ℝ) + 1) ^
          (1 + (log (D * log ((n : ℝ) + 2)) / log (log ((n : ℝ) + 1)) - 1)))
      rw [hpow]
      calc q n = exp (log (q n)) := (Real.exp_log (hqpos n)).symm
        _ ≤ exp (D * ((n : ℝ) + 1) * log ((n : ℝ) + 2)) := Real.exp_le_exp.mpr (hq n)
        _ = _ := by ring_nf
