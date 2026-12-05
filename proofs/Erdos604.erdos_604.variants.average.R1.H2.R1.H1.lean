import OMAReductions.R_Erdos604_erdos_604_variants_average_R1_H2_R1

/-!
Bridge step: the squared, integer-constant bound implies the square-root form.
Given naturals `K, N` with `n^2 ≤ K log n D^2` whenever `M^2 log n < n^2`, we take the real
constant `K` and start at `max N 1`. Squaring the hypothesis `M √(log n) < n` gives the
premise, and since `K ≤ K^2` we get `n^2 ≤ (K √(log n) D)^2`, hence `n ≤ K √(log n) D`.
-/

open Finset Erdos604 Filter in
open scoped EuclideanGeometry Classical in
theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_average_R1_H2_R1.H1 := by
  rintro ⟨K, N, hK, hN, h⟩
  refine ⟨(K : ℝ), by exact_mod_cast hK, eventually_atTop.mpr ⟨max N 1, ?_⟩⟩
  intro n hn A hA M hM hlt
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right N 1) hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hsq : (Real.log (n : ℝ)).sqrt ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt hlog
  have hL : 0 ≤ (Real.log (n : ℝ)).sqrt := Real.sqrt_nonneg _
  set L := (Real.log (n : ℝ)).sqrt with hLdef
  set D := ((A.sup (distinctDistancesFrom A) : ℕ) : ℝ) with hDdef
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hD0 : (0 : ℝ) ≤ D := by positivity
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have prem : (M : ℝ) ^ 2 * Real.log (n : ℝ) < (n : ℝ) ^ 2 := by
    rw [← hsq]
    have h0 : 0 ≤ (M : ℝ) * L := mul_nonneg hM0 hL
    nlinarith
  have key := h n (le_trans (le_max_left N 1) hn) A hA hM prem
  rw [← hsq] at key
  have big : (n : ℝ) ^ 2 ≤ ((K : ℝ) * L * D) ^ 2 := by
    have : (K : ℝ) * L ^ 2 * D ^ 2 ≤ (K : ℝ) ^ 2 * L ^ 2 * D ^ 2 := by
      have hKK : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
      have : 0 ≤ L ^ 2 * D ^ 2 := by positivity
      nlinarith
    nlinarith
  have h0 : 0 ≤ (K : ℝ) * L * D := by positivity
  exact le_of_pow_le_pow_left₀ two_ne_zero h0 big
