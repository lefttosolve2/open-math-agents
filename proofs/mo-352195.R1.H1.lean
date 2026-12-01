import OMAReductions.R_mo_352195_R1
import Mathlib

/-!
Step `mo-352195.R1.H1`: the integer bounds `(k+1)·|2·#(S ∩ [1,N]) − N| < 2N` for every `k` give the
density `1/2`.

Write `c(N) = #(S ∩ [1,N])`. The core gives, for every natural `k`, a threshold after which
`(k+1)·|2 c(N) − N| < 2N`. The claim is `c(N)/N → 1/2`, i.e. for every `ε > 0` eventually
`|c(N)/N − 1/2| < ε`.

This is an epsilon argument that converts the whole family of integer bounds into a single real
threshold. Take `k = ⌈ε⁻¹⌉`, so `1/(k+1) ≤ ε`. After the core's threshold, divide by `k+1 > 0`:
`|2c(N) − N| < 2N/(k+1)`, and then divide by `2N > 0` (valid for `N ≥ 1`):

  `|c(N)/N − 1/2| = |2c(N) − N| / (2N) < 1/(k+1) ≤ ε`

(the identity by `field_simp` and `abs_div`; the absolute value passes from `ℤ` to `ℝ` by
`push_cast`, and `dist` is this absolute value by `Real.dist_eq`). Both `c(N) ≥ 0` and `N > 0` are
used only through `N ≥ 1`, and no property of the set `S` beyond `c(N) ∈ ℕ` enters.
-/

open Filter Asymptotics

theorem OMA.solution : OMA.R_mo_352195_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ≤ ε := by
    refine ⟨⌈ε⁻¹⌉₊, ?_⟩
    have hc : ε⁻¹ ≤ (⌈ε⁻¹⌉₊ : ℝ) := Nat.le_ceil _
    have hk0 : (0 : ℝ) ≤ (⌈ε⁻¹⌉₊ : ℝ) := Nat.cast_nonneg _
    have hkpos : (0 : ℝ) < (⌈ε⁻¹⌉₊ : ℝ) + 1 := by linarith
    rw [div_le_iff₀ hkpos]
    have h1 : (1 : ℝ) = ε * ε⁻¹ := by field_simp
    nlinarith [hc, hk0, hε, h1]
  obtain ⟨N₀, hN⟩ := h k
  refine ⟨max N₀ 1, fun N hn => ?_⟩
  have hNN : N₀ ≤ N := le_trans (le_max_left N₀ 1) hn
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hn
  have hb := hN N hNN
  have hbR : ((k : ℝ) + 1) * |2 * (((OMA.S_mo_352195.S ∩ Set.Icc 1 N).ncard : ℕ) : ℝ) - (N : ℝ)| < 2 * (N : ℝ) := by
    have h1 : ((((k : ℤ) + 1) * |2 * (((OMA.S_mo_352195.S ∩ Set.Icc 1 N).ncard : ℕ) : ℤ) - 1 * (N : ℤ)| : ℤ) : ℝ)
        < ((2 * (N : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hb
    push_cast at h1
    simpa using h1
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hε2 : |2 * (((OMA.S_mo_352195.S ∩ Set.Icc 1 N).ncard : ℕ) : ℝ) - (N : ℝ)| < 2 * (N : ℝ) / ((k : ℝ) + 1) := by
    refine (lt_div_iff₀ hkpos).mpr ?_
    nlinarith [hbR]
  have hbound : |2 * (((OMA.S_mo_352195.S ∩ Set.Icc 1 N).ncard : ℕ) : ℝ) - (N : ℝ)| < ε * (2 * (N : ℝ)) := by
    have h2 : 2 * (N : ℝ) / ((k : ℝ) + 1) = (1 / ((k : ℝ) + 1)) * (2 * (N : ℝ)) := by ring
    rw [h2] at hε2
    nlinarith [hε2, hk, mul_nonneg (by linarith : (0:ℝ) ≤ 2 * (N:ℝ)) (by linarith : (0:ℝ) ≤ ε)]
  rw [Real.dist_eq]
  have heq : (((OMA.S_mo_352195.S ∩ Set.Icc 1 N).ncard : ℕ) : ℝ) / (N : ℝ) - 1 / 2 =
      (2 * (((OMA.S_mo_352195.S ∩ Set.Icc 1 N).ncard : ℕ) : ℝ) - (N : ℝ)) / (2 * (N : ℝ)) := by
    field_simp
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
  exact hbound
