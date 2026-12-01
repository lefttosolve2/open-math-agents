import OMAReductions.R_oeis_a306220_R1
import Mathlib

/-!
# A306220, step R1.H1: the log-ratio bridge

We are given the integer core: for every `k ≥ 1`, eventually `a(n)^k ≤ n`. We show that this
forces `log a(n) / log n → 0`, i.e. `a(n) = n^(o(1))`.

Fix `ε > 0`. Choose `k ≥ 1` with `1/k < ε/2` (a natural above `2/ε` works, since the natural
numbers are unbounded in `ℝ`). The core supplies a threshold `N` with `a(n)^k ≤ n` for all
`n ≥ N`. From now on take `n ≥ max N 2`, so that `n ≥ 2` and hence `log n > 0`.

There are three cases for `m = a(n)`:

* `m = 0`: `log 0 = 0`, so the ratio is `0`.
* `m = 1`: `log 1 = 0`, so the ratio is `0`.
* `m ≥ 2`: then `log m ≥ 0`. Raising to the `k`-th power is monotone on the positives, so from
  `m^k ≤ n` we get `log (m^k) ≤ log n`, i.e. `k · log m ≤ log n`. Dividing by the positive
  number `k · log n` (equivalently, dividing `log m` by `log n` and comparing with `1/k`) gives
  `0 ≤ log m / log n ≤ 1/k`.

In every case `|log a(n) / log n| ≤ 1/k < ε/2 < ε` for all `n ≥ max N 2`, which is exactly the
`ε`-`N` formulation of `Tendsto (log a(n) / log n) atTop (nhds 0)`.

Note that the hypothesis at `n` is useless when `a(n) = 0`, but the ratio is then literally zero,
so no information is lost.
-/

open Filter
open OMA.S_oeis_a306220

theorem OMA.solution : OMA.R_oeis_a306220_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk1, hkε⟩ : ∃ k : ℕ, 0 < k ∧ (1 : ℝ) / (k : ℝ) < ε / 2 := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) (by linarith : (0 : ℝ) < ε / 2)
    exact ⟨n + 1, Nat.succ_pos n, by push_cast at hn ⊢; exact hn⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h k hk1)
  refine ⟨max N 2, fun n hn => ?_⟩
  have hNn : N ≤ n := le_trans (le_max_left N 2) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  have hb : a n ^ k ≤ n := hN n hNn
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hlogN_pos : 0 < Real.log (n : ℝ) := by
    have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hle : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hnR
    linarith
  rw [Real.dist_eq, sub_zero]
  rcases lt_or_ge (a n) 2 with hlt | hge
  · have hcases : a n = 0 ∨ a n = 1 := by omega
    rcases hcases with h0 | h1
    · rw [h0]
      simp [hε]
    · rw [h1]
      simp [hε]
  · have hge1 : (1 : ℝ) ≤ (a n : ℝ) := by
      have h1 : (1 : ℕ) ≤ a n := by omega
      exact_mod_cast h1
    have hampos : (0 : ℝ) < (a n : ℝ) := by linarith
    have hpow : (a n : ℝ) ^ k ≤ (n : ℝ) := by
      have hc : ((a n ^ k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hb
      simpa [Nat.cast_pow] using hc
    have hlogle : Real.log ((a n : ℝ) ^ k) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (pow_pos hampos k) hpow
    rw [Real.log_pow] at hlogle
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hbound : Real.log (a n : ℝ) / Real.log (n : ℝ) ≤ 1 / (k : ℝ) := by
      rw [div_le_div_iff₀ hlogN_pos hkR]
      nlinarith [hlogle]
    have hnonneg : 0 ≤ Real.log (a n : ℝ) / Real.log (n : ℝ) :=
      div_nonneg (Real.log_nonneg hge1) (le_of_lt hlogN_pos)
    rw [abs_of_nonneg hnonneg]
    linarith
