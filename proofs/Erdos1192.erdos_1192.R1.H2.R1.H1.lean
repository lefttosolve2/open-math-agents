import OMAReductions.R_Erdos1192_erdos_1192_R1_H2_R1
import Mathlib

/-!
# Dyadic linear bound interpolates to big-O on all cutoffs

If `∑ n ∈ range (2 ^ j + 1), a n ≤ C * 2 ^ j` for all `j ≥ J`, then for every `x ≥ 2 ^ J`
taking `j = Nat.log 2 x + 1` gives `x ≤ 2 ^ j ≤ 2 * x` and `j ≥ J`, hence
`∑ n ∈ range (x + 1), a n ≤ C * 2 ^ j ≤ 2 * C * x`.
-/

open Filter Finset Asymptotics

theorem OMA.solution : OMA.R_Erdos1192_erdos_1192_R1_H2_R1.H1 := by
  intro a C J hdyad
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (C : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (2 ^ J))] with x hx
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxJ : 2 ^ J ≤ x := le_trans (le_max_right _ _) hx
  let j : ℕ := Nat.log 2 x + 1
  have hjJ : J ≤ j := by
    have hlogJ : J ≤ Nat.log 2 x := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hxJ
    omega
  have hx_le : x ≤ 2 ^ j := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le
  have h2j_le : 2 ^ j ≤ 2 * x := by
    have hlo : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
    dsimp only [j]
    rw [pow_succ']
    omega
  have hsum_le : ∑ n ∈ range (x + 1), a n ≤ 2 * C * x := by
    calc ∑ n ∈ range (x + 1), a n
        ≤ ∑ n ∈ range (2 ^ j + 1), a n :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      _ ≤ C * 2 ^ j := hdyad j hjJ
      _ ≤ C * (2 * x) := Nat.mul_le_mul_left C h2j_le
      _ = 2 * C * x := by ring
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg x)]
  have hR : ((∑ n ∈ range (x + 1), a n : ℕ) : ℝ) ≤ ((2 * C * x : ℕ) : ℝ) := by
    exact_mod_cast hsum_le
  push_cast at hR
  linarith
