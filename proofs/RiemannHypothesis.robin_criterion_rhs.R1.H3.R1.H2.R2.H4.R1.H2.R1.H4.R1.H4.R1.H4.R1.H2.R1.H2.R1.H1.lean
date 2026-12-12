import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `RiemannHypothesis.robin_criterion_rhs...H2.R1.H2.R1.H1` (`0 sorryAx`)

Proves the exact discrete Abel summation identity for `∑_{p ≤ N} 1 / p` in terms of `Chebyshev.theta`
for all `N ≥ 2` by induction on `N`.
-/

namespace AuxRobinAbelTheta

open Real Finset
open scoped BigOperators

lemma theta_succ_sub (n : ℕ) :
    Chebyshev.theta ((n + 1 : ℕ) : ℝ) - Chebyshev.theta (n : ℝ) =
      if (n + 1).Prime then Real.log ((n + 1 : ℕ) : ℝ) else 0 := by
  rw [Chebyshev.theta_eq_sum_primesLE_log (n + 1), Chebyshev.theta_eq_sum_primesLE_log n,
    Nat.primesLE_succ n]
  split_ifs with hp
  · rw [Finset.sum_insert (Nat.notMem_primesLE n)]
    ring
  · ring

lemma sum_recip_primesLE_succ (n : ℕ) :
    (∑ p ∈ Nat.primesLE (n + 1), 1 / (p : ℝ)) =
      (∑ p ∈ Nat.primesLE n, 1 / (p : ℝ)) + if (n + 1).Prime then 1 / ((n + 1 : ℕ) : ℝ) else 0 := by
  rw [Nat.primesLE_succ n]
  split_ifs with hp
  · rw [Finset.sum_insert (Nat.notMem_primesLE n)]
    ring
  · simp

lemma primesLE_two_eq : Nat.primesLE 2 = ({2} : Finset ℕ) := by decide

end AuxRobinAbelTheta

open Real Finset AuxRobinAbelTheta in
open scoped BigOperators in
theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    have hi2 : Finset.Icc 2 (2 - 1) = ∅ := by decide
    rw [hi2, Chebyshev.theta_eq_sum_primesLE_log 2, primesLE_two_eq]
    simp only [Finset.sum_singleton, Finset.sum_empty, add_zero]
    have hl2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hl2]
  | succ n hn ih =>
    rw [sum_recip_primesLE_succ n, ih]
    have hsub_eq : n + 1 - 1 = n := rfl
    rw [hsub_eq]
    have hsplit : Finset.Icc 2 n = insert n (Finset.Icc 2 (n - 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n ∉ Finset.Icc 2 (n - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot]
    have hstep :
        (if (n + 1).Prime then 1 / ((n + 1 : ℕ) : ℝ) else 0) =
          (Chebyshev.theta ((n + 1 : ℕ) : ℝ) - Chebyshev.theta (n : ℝ)) /
            (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
      rw [theta_succ_sub n]
      split_ifs with hp
      · have hn1_gt1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
          have : 2 < n + 1 := by omega
          exact_mod_cast (by omega : 1 < n + 1)
        have hlog_ne : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 := (Real.log_pos hn1_gt1).ne'
        have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hlog_ne, hn1_ne]
      · simp
    rw [hstep]
    ring
