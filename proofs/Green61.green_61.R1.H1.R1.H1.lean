import OMAReductions.R_Green61_green_61_R1_H1_R1

/-!
# Step `Green61.green_61.R1.H1.R1.H1`: the integer bound gives the real `ε`-bound

Reduction `Green61.green_61.R1.H1.R1` of step `Green61.green_61.R1.H1` (credit: @Oceanswave)
replaces the real exponent `n ^ (1 - ε)` by the exact natural-number inequality
`n ^ (k - 1) ≤ A.card ^ k` for a fixed `k ≥ 2`.  This file proves that bridge, so any proof of
the integer-power step `H1` of the parent reduction yields the required eventual real bound.

Given `ε > 0`, take `k = ⌈1 / ε⌉₊ + 2`, so `2 ≤ k` and `1 / k ≤ ε`.  The integer hypothesis gives
`N` with `n ^ (k - 1) ≤ A.card ^ k` for all `n ≥ N`; casting to `ℝ` and taking the `(1 / k)`-th
power (`Real.rpow_mul`) yields `(n : ℝ) ^ ((k - 1) / k) ≤ A.card`.  Since
`(k - 1) / k = 1 - 1 / k ≥ 1 - ε` and `n ≥ 1`, monotonicity of `Real.rpow` in the exponent
finishes the estimate.  The eventual threshold is `max N 1`.
-/

namespace OMA.Green61BridgeA6

open Filter Pointwise

/-- The step statement, copied verbatim from `reductions/Green61.green_61.R1.H1.R1.lean`. -/
def H1 : Prop :=
  (∀ k : ℕ, 2 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Finset ℕ),
    (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A → n ^ (k - 1) ≤ A.card ^ k) →
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (A : Finset ℕ),
    (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A → ((n : ℝ) ^ (1 - ε)) ≤ A.card)

/-- The bridge: the fixed integer-power bounds for every `k ≥ 2` imply the real
`n ^ (1 - ε)` bound eventually for every `ε > 0`. -/
theorem bridge : H1 := by
  intro h ε hε
  have hε' : (0 : ℝ) < 1 / ε := by positivity
  let k : ℕ := ⌈(1 : ℝ) / ε⌉₊ + 2
  have hk2 : 2 ≤ k := by
    dsimp [k]
    omega
  have hkpos : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hke : (1 : ℝ) / ε ≤ (k : ℝ) := by
    have h1 : (1 : ℝ) / ε ≤ (⌈(1 : ℝ) / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(1 : ℝ) / ε⌉₊ : ℝ) ≤ (k : ℝ) := by
      dsimp [k]
      push_cast
      linarith
    linarith
  have h1k : (1 : ℝ) / (k : ℝ) ≤ ε := by
    rw [div_le_iff₀ hkR]
    have h' : (1 : ℝ) ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp hke
    linarith
  obtain ⟨N, hN⟩ := h k hk2
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, ?_⟩
  intro n hn A hA
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnat : n ^ (k - 1) ≤ A.card ^ k := hN n hnN A hA
  have hcast : (n : ℝ) ^ ((k : ℝ) - 1) ≤ (A.card : ℝ) ^ (k : ℝ) := by
    have h' : (n : ℝ) ^ (k - 1) ≤ (A.card : ℝ) ^ k := by exact_mod_cast hnat
    have hsub : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hsub, Real.rpow_natCast, Real.rpow_natCast]
    exact h'
  have hnnonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hAnonneg : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
  have hroot : (n : ℝ) ^ (((k : ℝ) - 1) / (k : ℝ)) ≤ (A.card : ℝ) := by
    calc
      (n : ℝ) ^ (((k : ℝ) - 1) / (k : ℝ)) = (n : ℝ) ^ (((k : ℝ) - 1) * (1 / (k : ℝ))) := by
        congr 1
        ring
      _ = ((n : ℝ) ^ ((k : ℝ) - 1)) ^ (1 / (k : ℝ)) := Real.rpow_mul hnnonneg _ _
      _ ≤ ((A.card : ℝ) ^ (k : ℝ)) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hnnonneg _) hcast (by positivity)
      _ = (A.card : ℝ) := by
        rw [← Real.rpow_mul hAnonneg, mul_one_div, div_self (ne_of_gt hkR), Real.rpow_one]
  have hexp : 1 - ε ≤ 1 - 1 / (k : ℝ) := by linarith
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hmono : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ (1 - 1 / (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hnR1 hexp
  have heq : (1 : ℝ) - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by
    field_simp [ne_of_gt hkR]
  rw [heq] at hmono
  exact hmono.trans hroot

end OMA.Green61BridgeA6

open OMA.Green61BridgeA6 in
theorem OMA.solution : OMA.R_Green61_green_61_R1_H1_R1.H1 :=
  bridge