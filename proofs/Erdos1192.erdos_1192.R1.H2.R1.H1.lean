import OMAReductions.R_Erdos1192_erdos_1192_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1192_erdos_1192_R1_H2_R1.H1 := by
  intro a C J hdyadic
  refine Asymptotics.IsBigO.of_bound (2 * (C : ℝ)) ?_
  refine Filter.eventually_atTop.mpr ⟨max 1 (2 ^ J), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left 1 (2 ^ J)).trans hx
  have hx0 : x ≠ 0 := by omega
  have hxJ : 2 ^ J ≤ x := (le_max_right 1 (2 ^ J)).trans hx
  let k : ℕ := Nat.log 2 x
  have hJk : J ≤ k := by
    by_contra hlt
    have hlt' : k < J := by omega
    have hpow := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hx0).mp hlt'
    omega
  have hlt_succ : x < 2 ^ (k + 1) :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hx0).mp (Nat.lt_succ_self k)
  have hpow_le : 2 ^ k ≤ x := Nat.pow_log_le_self 2 hx0
  have hsub : Finset.range (x + 1) ⊆ Finset.range (2 ^ (k + 1) + 1) :=
    Finset.range_mono (by omega)
  have hsum_nat : (∑ n ∈ Finset.range (x + 1), a n) ≤ 2 * C * x := by
    calc
      (∑ n ∈ Finset.range (x + 1), a n)
        ≤ ∑ n ∈ Finset.range (2 ^ (k + 1) + 1), a n :=
          Finset.sum_le_sum_of_subset (f := a) hsub
      _ ≤ C * 2 ^ (k + 1) := hdyadic (k + 1) (by omega)
      _ = 2 * C * 2 ^ k := by rw [pow_succ]; ring
      _ ≤ 2 * C * x := Nat.mul_le_mul_left (2 * C) hpow_le
  have hsum_real : (∑ n ∈ Finset.range (x + 1), (a n : ℝ)) ≤ 2 * (C : ℝ) * (x : ℝ) := by
    exact_mod_cast hsum_nat
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg x)]
  exact hsum_real
