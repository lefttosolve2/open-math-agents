import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R4
import Mathlib

/-!
# A prime multiple q p ≥ N with C q p / (log p)^(1+2ε) ≤ N / (log N)^(1+ε)

Step H2 of reduction R12.H2.R4 of Erdős 142 (reduction by @JustinFleenor): for C, ε > 0 and all
large N there are a prime p ≥ 3 and q ≥ 1 with N ≤ q p and C q p / (log p)^(1+2ε) ≤ N / (log
N)^(1+ε). Elementary, using Bertrand's postulate from Mathlib.

Proof. take q = 1 and a prime p with N < p ≤ 2N (Nat.exists_prime_lt_and_le_two_mul). Then C p /
(log p)^(1+2ε) ≤ 2 C N / (log N)^(1+2ε), which is at most N / (log N)^(1+ε) once (log N)^ε ≥ 2C.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R4.H2 := by
  intro C ε hC hε
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ ε) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hε).comp hlog
  filter_upwards [hpow.eventually (Filter.eventually_ge_atTop (2 * C)),
    Filter.eventually_ge_atTop 3] with N hN hN3
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul N (by omega)
  refine ⟨p, 1, hp, by omega, le_refl 1, by omega, ?_⟩
  have hNR : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hNpos : (0 : ℝ) < N := by linarith
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hpR : (N : ℝ) ≤ p := by exact_mod_cast h1.le
  have hp2 : (p : ℝ) ≤ 2 * N := by exact_mod_cast h2
  have hLp : Real.log (N : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hNpos hpR
  have e : Real.log (N : ℝ) ^ (1 + 2 * ε)
      = Real.log (N : ℝ) ^ (1 + ε) * Real.log (N : ℝ) ^ ε := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  have hden : Real.log (N : ℝ) ^ (1 + 2 * ε) ≤ Real.log (p : ℝ) ^ (1 + 2 * ε) :=
    Real.rpow_le_rpow hL.le hLp (by linarith)
  have hd0 : 0 < Real.log (N : ℝ) ^ (1 + 2 * ε) := Real.rpow_pos_of_pos hL _
  have hd1 : 0 < Real.log (N : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hL _
  have hd2 : 0 < Real.log (N : ℝ) ^ ε := Real.rpow_pos_of_pos hL _
  have hcast : (((1 * p : ℕ)) : ℝ) = p := by
    push_cast
    ring
  rw [hcast]
  calc C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * ε)
      ≤ C * (2 * (N : ℝ)) / Real.log (N : ℝ) ^ (1 + 2 * ε) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hp2 hC.le) hd0 hden
    _ = ((N : ℝ) / Real.log (N : ℝ) ^ (1 + ε)) * (2 * C / Real.log (N : ℝ) ^ ε) := by
        rw [e, div_mul_div_comm]
        congr 1
        ring
    _ ≤ ((N : ℝ) / Real.log (N : ℝ) ^ (1 + ε)) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hd2).mpr hN) (by positivity)
    _ = (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε) := mul_one _
