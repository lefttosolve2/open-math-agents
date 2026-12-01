import OMAReductions.R_oeis_a294647_R1
import Mathlib

/-!
# Proof of `oeis-a294647.R1.H1`

Proves that the integer discrepancy bounds `(k + 1) * |2 * C(n) - n| < 2 * n` imply
`C(n) / n → 1 / 2` for any differential Kolakoski sequence (`OEIS A294647`).
-/

theorem OMA.solution : OMA.R_oeis_a294647_R1.H1 := by
  intro hbound a ha
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hbound a ha k
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hInt := hN n hnN
  let c : ℕ := ((Finset.Icc 1 n).filter (fun i => a i = 1)).card
  have hReal : ((k : ℝ) + 1) * |2 * (c : ℝ) - (n : ℝ)| < 2 * (n : ℝ) := by
    have hcast :
        (((k : ℤ) + 1 : ℤ) : ℝ) *
          (|2 * ((c : ℕ) : ℤ) - 1 * ((n : ℕ) : ℤ)| : ℝ) <
          ((2 * ((n : ℕ) : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hInt
    simpa [Int.cast_abs, one_mul] using hcast
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdist_eq :
      dist ((c : ℝ) / (n : ℝ)) (1 / 2) = |2 * (c : ℝ) - (n : ℝ)| / (2 * (n : ℝ)) := by
    rw [Real.dist_eq]
    have hsub : (c : ℝ) / (n : ℝ) - 1 / 2 = (2 * (c : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) := by
      field_simp [hn_pos.ne']
    rw [hsub, abs_div, abs_of_pos h2n_pos]
  change dist ((c : ℝ) / (n : ℝ)) (1 / 2) < ε
  rw [hdist_eq]
  have hdiv_lt : |2 * (c : ℝ) - (n : ℝ)| / (2 * (n : ℝ)) < 1 / ((k : ℝ) + 1) := by
    rw [div_lt_div_iff₀ h2n_pos hk1_pos]
    linarith
  exact hdiv_lt.trans hk
