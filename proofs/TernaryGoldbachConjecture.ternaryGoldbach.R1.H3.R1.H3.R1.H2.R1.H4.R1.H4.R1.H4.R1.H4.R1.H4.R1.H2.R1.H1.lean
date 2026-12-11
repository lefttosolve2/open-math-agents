import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `TernaryGoldbachConjecture...H4.R1.H2.R1.H1` (`0 sorryAx`)

Proves `Chebyshev.psi (x : ℝ) - Chebyshev.psi (y : ℝ) = ∑_{n ∈ Ioc y x} Λ(n)` for all `y ≤ x`.
-/

open Finset ArithmeticFunction in
open scoped BigOperators in
theorem OMA.solution : OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro x y hyx
  have hx : Chebyshev.psi (x : ℝ) = ∑ n ∈ Finset.Ioc 0 x, vonMangoldt n := by
    simp [Chebyshev.psi]
  have hy : Chebyshev.psi (y : ℝ) = ∑ n ∈ Finset.Ioc 0 y, vonMangoldt n := by
    simp [Chebyshev.psi]
  rw [hx, hy]
  have hunion : Finset.Ioc 0 y ∪ Finset.Ioc y x = Finset.Ioc 0 x := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Ioc 0 y) (Finset.Ioc y x) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Ioc] at h1 h2
    omega
  rw [← hunion, Finset.sum_union hdisj]
  ring
