import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Unconditional Proof of `TernaryGoldbachConjecture...H4.R1.H1` (`0 sorryAx`, Binary von Mangoldt Bridge)

Proves unconditionally via `Chebyshev.psi_sub_theta_eq_sum_not_prime` and `Chebyshev.psi_sub_theta_le`
that if `4 * √n * (log n)² < ∑_{a=1}^n Λ(a) Λ(n - a)`, then `n = p + q` for two primes `p, q`.
-/

namespace AuxGoldbachVonMangoldtBridge

open Finset ArithmeticFunction
open scoped BigOperators

lemma vonMangoldt_le_log_of_le {k n : ℕ} (hn1 : 1 ≤ n) (hk : k ≤ n) :
    vonMangoldt k ≤ Real.log (n : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [ArithmeticFunction.map_zero]
    exact Real.log_nonneg (by exact_mod_cast hn1)
  · have hk1 : 1 ≤ k := by omega
    refine vonMangoldt_le_log.trans ?_
    exact Real.log_le_log (by exact_mod_cast hk1) (by exact_mod_cast hk)

lemma sum_not_prime_vonMangoldt_le {n : ℕ} (hn1 : 1 ≤ n) :
    (∑ a ∈ Finset.Ioc 0 n, if ¬ a.Prime then vonMangoldt a else 0) ≤
      2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  rw [← Finset.sum_filter]
  have hfl : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  have heq : (∑ a ∈ (Finset.Ioc 0 n).filter (fun a => ¬ a.Prime), vonMangoldt a) =
      Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime (n : ℝ), hfl]
  rw [heq]
  exact Chebyshev.psi_sub_theta_le (by exact_mod_cast hn1)

lemma sum_rev_not_prime_le {n : ℕ} :
    (∑ a ∈ Finset.Ioc 0 n, if ¬ (n - a).Prime then vonMangoldt (n - a) else 0) ≤
      ∑ b ∈ Finset.Ioc 0 n, if ¬ b.Prime then vonMangoldt b else 0 := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hsplit : Finset.Ioc 0 n = insert n (Finset.Ioc 0 (n - 1)) := by
      ext a
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hn_zero : (if ¬ (n - n).Prime then vonMangoldt (n - n) else 0) = 0 := by
      simp
    rw [hn_zero, zero_add]
    have hbij : (∑ a ∈ Finset.Ioc 0 (n - 1), if ¬ (n - a).Prime then vonMangoldt (n - a) else 0) =
        ∑ b ∈ Finset.Ioc 0 (n - 1), if ¬ b.Prime then vonMangoldt b else 0 := by
      refine Finset.sum_nbij' (fun a => n - a) (fun b => n - b) ?_ ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Ioc] at ha ⊢; omega
      · intro b hb; rw [Finset.mem_Ioc] at hb ⊢; omega
      · intro a ha; rw [Finset.mem_Ioc] at ha; omega
      · intro b hb; rw [Finset.mem_Ioc] at hb; omega
      · intro a _; rfl
    rw [hbij]
    rw [← hsplit]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro b hb; rw [Finset.mem_Ioc] at hb ⊢; omega
    · intro b _ _
      split_ifs
      · exact le_rfl
      · exact vonMangoldt_nonneg

end AuxGoldbachVonMangoldtBridge

open Finset ArithmeticFunction AuxGoldbachVonMangoldtBridge in
open scoped BigOperators in
theorem OMA.solution : OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro n hn2 hgt
  by_contra hno
  have hn1 : 1 ≤ n := by omega
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hpt : ∀ a ∈ Finset.Ioc 0 n,
      vonMangoldt a * vonMangoldt (n - a) ≤
        (if ¬ a.Prime then vonMangoldt a else 0) * Real.log (n : ℝ) +
        Real.log (n : ℝ) * (if ¬ (n - a).Prime then vonMangoldt (n - a) else 0) := by
    intro a ha
    rw [Finset.mem_Ioc] at ha
    by_cases hap : a.Prime
    · have hbp : ¬ (n - a).Prime := by
        intro hq
        exact hno ⟨a, n - a, hap, hq, by omega⟩
      simp only [hap, not_true_eq_false, ↓reduceIte, zero_mul, zero_add, hbp, not_false_eq_true]
      exact mul_le_mul_of_nonneg_right (vonMangoldt_le_log_of_le hn1 ha.2) vonMangoldt_nonneg
    · simp only [hap, not_false_eq_true, ↓reduceIte]
      have h1 : vonMangoldt a * vonMangoldt (n - a) ≤ vonMangoldt a * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left (vonMangoldt_le_log_of_le hn1 (by omega)) vonMangoldt_nonneg
      have h2 : 0 ≤ Real.log (n : ℝ) * (if ¬ (n - a).Prime then vonMangoldt (n - a) else 0) := by
        refine mul_nonneg hlog_nn ?_
        split_ifs
        · exact le_rfl
        · exact vonMangoldt_nonneg
      linarith
  have hsum_le : (∑ a ∈ Finset.Ioc 0 n, vonMangoldt a * vonMangoldt (n - a)) ≤
      (∑ a ∈ Finset.Ioc 0 n, if ¬ a.Prime then vonMangoldt a else 0) * Real.log (n : ℝ) +
      Real.log (n : ℝ) * (∑ a ∈ Finset.Ioc 0 n, if ¬ (n - a).Prime then vonMangoldt (n - a) else 0) := by
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hb1 := sum_not_prime_vonMangoldt_le hn1
  have hb2 := sum_rev_not_prime_le (n := n)
  have hprod1 : (∑ a ∈ Finset.Ioc 0 n, if ¬ a.Prime then vonMangoldt a else 0) * Real.log (n : ℝ) ≤
      (2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_right hb1 hlog_nn
  have hprod2 : Real.log (n : ℝ) * (∑ a ∈ Finset.Ioc 0 n, if ¬ (n - a).Prime then vonMangoldt (n - a) else 0) ≤
      Real.log (n : ℝ) * (2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (hb2.trans hb1) hlog_nn
  have htot : (2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) * Real.log (n : ℝ) +
      Real.log (n : ℝ) * (2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) =
      4 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring
  linarith
