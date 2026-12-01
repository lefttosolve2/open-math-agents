import OMAReductions.R_GaussCircleProblem_error_isBigO_R1
import Mathlib

/-!
# Proof of `GaussCircleProblem.error_isBigO.R1.H1`

Diagonal bridge: with natural thresholds `t k = ⌈T k⌉`, the monotone `U k = max_{i ≤ k} t i + k`,
and `K(r)` the largest `k ≤ ⌊r⌋` with `U k ≤ ⌊r⌋`, put `o(r) = 1/(K(r)+1)`. Then `K → ∞`, so
`o → 0`, and `r ≥ T (K r)` gives `|E(r)| ≤ r^(1/2 + o(r))` for `r ≥ max (U 0) 1`.
-/

open Filter Topology in
theorem OMA.solution : OMA.R_GaussCircleProblem_error_isBigO_R1.H1 := by
  intro h
  choose T hT using h
  set t : ℕ → ℕ := fun k => ⌈T k⌉₊ with ht
  set U : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup t + k with hU
  have hUt : ∀ k, t k ≤ U k := fun k =>
    (Finset.le_sup (f := t) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (Nat.le_add_right _ _)
  have hUk : ∀ k, k ≤ U k := fun k => Nat.le_add_left _ _
  set K : ℝ → ℕ := fun r => Nat.findGreatest (fun k => U k ≤ ⌊r⌋₊) ⌊r⌋₊ with hK
  refine ⟨fun r => 1 / ((K r : ℝ) + 1), ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k0, hk0⟩ := exists_nat_one_div_lt hε
    refine ⟨(U k0 : ℝ), fun r hr => ?_⟩
    have hr0 : (0:ℝ) ≤ r := le_trans (Nat.cast_nonneg _) hr
    have hfl : U k0 ≤ ⌊r⌋₊ := Nat.le_floor hr
    have hKge : k0 ≤ K r := Nat.le_findGreatest ((hUk k0).trans hfl) hfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    calc 1 / ((K r : ℝ) + 1) ≤ 1 / ((k0 : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          have : (k0 : ℝ) ≤ K r := by exact_mod_cast hKge
          linarith
      _ < ε := hk0
  · apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (max (U 0 : ℝ) 1)] with r hr
    have hr1 : (1:ℝ) ≤ r := le_of_max_le_right hr
    have hfl0 : U 0 ≤ ⌊r⌋₊ := Nat.le_floor (le_of_max_le_left hr)
    have hspec : U (K r) ≤ ⌊r⌋₊ := Nat.findGreatest_spec (P := fun k => U k ≤ ⌊r⌋₊)
      (Nat.zero_le _) hfl0
    have hTr : r ≥ T (K r) := by
      have h1 : T (K r) ≤ (t (K r) : ℝ) := Nat.le_ceil _
      have h2 : (t (K r) : ℝ) ≤ (⌊r⌋₊ : ℝ) := by exact_mod_cast (hUt (K r)).trans hspec
      have h3 : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le (by linarith)
      linarith
    have hb := hT (K r) r hTr
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact hb
