import OMAStatements.S_mo_343200
import Mathlib

/-!
# Proof of mo-343200: Eventual nonvanishing of twisted Euler characteristic

Rewriting the linear functional of the truncated exponential sum as a degree-`d` polynomial in `n`
with strictly positive leading coefficient `integral (u * c^d) / d!`, we show it becomes
strictly positive for sufficiently large `n`.
-/

namespace OMA.P_mo_343200

theorem main_proof : type_of% @OMA.S_mo_343200.main := by
  intro A _ _ d r c u integral h hrpos hcpos htop heuler
  let a : ℕ → ℚ := fun j => integral (u * c ^ j) / (j.factorial : ℚ)
  have hpoly : ∀ n : ℕ, (∑ k ∈ Finset.range (d + 1), (-1 : ℚ) ^ k * h n k) =
      a d * (n : ℚ) ^ d + ∑ j ∈ Finset.range d, a j * (n : ℚ) ^ j := by
    intro n
    rw [heuler n, map_sum]
    have hterm : ∀ j : ℕ, integral (((n : ℚ) ^ j / (j.factorial : ℚ)) • (u * c ^ j)) =
        a j * (n : ℚ) ^ j := fun j => by
      rw [map_smul, smul_eq_mul]
      dsimp [a]
      ring
    simp_rw [hterm, Finset.sum_range_succ, add_comm]
  have ha_pos : 0 < a d := by
    dsimp [a]
    rw [htop]
    have hr0 : (0 : ℚ) < r := Nat.cast_pos.mpr hrpos
    have hfac : (0 : ℚ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
    positivity
  rcases d with _ | m
  · refine ⟨0, fun n _ => ?_⟩
    rw [hpoly n]
    simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, add_zero]
    exact ha_pos.ne'
  · let M : ℚ := ∑ j ∈ Finset.range (m + 1), |a j|
    obtain ⟨K, hK⟩ := exists_nat_gt (M / a (m + 1))
    refine ⟨max 1 K, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 K) hn
    have hnK : K ≤ n := le_trans (le_max_right 1 K) hn
    have hn_pos : (0 : ℚ) < n := by exact_mod_cast hn1
    have h1n : (1 : ℚ) ≤ n := by exact_mod_cast hn1
    have hlead : M < a (m + 1) * (n : ℚ) := by
      have hKn : (K : ℚ) ≤ n := by exact_mod_cast hnK
      have hdiv : M / a (m + 1) < n := lt_of_lt_of_le hK hKn
      rw [mul_comm]
      exact (div_lt_iff₀ ha_pos).mp hdiv
    have htail : -(M * (n : ℚ) ^ m) ≤ ∑ j ∈ Finset.range (m + 1), a j * (n : ℚ) ^ j := by
      have hterm_ge : ∀ j ∈ Finset.range (m + 1), -(|a j| * (n : ℚ) ^ m) ≤ a j * (n : ℚ) ^ j := by
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpow_le : (n : ℚ) ^ j ≤ (n : ℚ) ^ m := pow_le_pow_right₀ h1n hjm
        have hpow_nn : 0 ≤ (n : ℚ) ^ j := pow_nonneg hn_pos.le j
        have h1 : -|a j| * (n : ℚ) ^ j ≤ a j * (n : ℚ) ^ j :=
          mul_le_mul_of_nonneg_right (neg_abs_le (a j)) hpow_nn
        have h2 : -(|a j| * (n : ℚ) ^ m) ≤ -|a j| * (n : ℚ) ^ j := by
          have := mul_le_mul_of_nonneg_left hpow_le (abs_nonneg (a j))
          linarith
        linarith
      calc -(M * (n : ℚ) ^ m)
          = -((∑ j ∈ Finset.range (m + 1), |a j|) * (n : ℚ) ^ m) := rfl
        _ = ∑ j ∈ Finset.range (m + 1), -(|a j| * (n : ℚ) ^ m) := by
            rw [Finset.sum_mul, Finset.sum_neg_distrib]
        _ ≤ ∑ j ∈ Finset.range (m + 1), a j * (n : ℚ) ^ j := Finset.sum_le_sum hterm_ge
    have hpowm_pos : (0 : ℚ) < (n : ℚ) ^ m := pow_pos hn_pos m
    have hpos_val : 0 < a (m + 1) * (n : ℚ) ^ (m + 1) +
        ∑ j ∈ Finset.range (m + 1), a j * (n : ℚ) ^ j := by
      have hdiff : 0 < (a (m + 1) * (n : ℚ) - M) * (n : ℚ) ^ m :=
        mul_pos (sub_pos.mpr hlead) hpowm_pos
      have heq : (a (m + 1) * (n : ℚ) - M) * (n : ℚ) ^ m =
          a (m + 1) * (n : ℚ) ^ (m + 1) - M * (n : ℚ) ^ m := by
        rw [pow_succ]
        ring
      linarith
    rw [hpoly n]
    exact hpos_val.ne'

end OMA.P_mo_343200

theorem OMA.solution : type_of% @OMA.S_mo_343200.main := OMA.P_mo_343200.main_proof
