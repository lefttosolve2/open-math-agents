import OMAReductions.R_Green86_green_86_R1_H2_R1
import Mathlib

/-! Given `0 < c ≤ 1 / 2`, take `k = ⌈1 / c⌉ ≥ 2`. If `x ^ k ≤ N` with `N ≥ 1` then
`x ≤ N ^ c`: otherwise `x ^ k > (N ^ c) ^ k = N ^ (c k) ≥ N` since `c k ≥ 1`. -/

theorem OMA.solution : OMA.R_Green86_green_86_R1_H2_R1.H1 := by
  intro h c hc hc2
  have h2c : (2 : ℝ) ≤ 1 / c := by rw [le_div_iff₀ hc]; linarith
  have hceil : 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
  have hk2 : 2 ≤ ⌈1 / c⌉₊ := by exact_mod_cast le_trans h2c hceil
  obtain ⟨n₀, hn⟩ := h ⌈1 / c⌉₊ hk2
  refine ⟨max n₀ 1, fun A hA => ?_⟩
  obtain ⟨θ, hθ⟩ := hn A (le_of_max_le_left hA)
  refine ⟨θ, fun t => ?_⟩
  have h1 := hθ t
  have hN1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast le_of_max_le_right hA
  have hck : 1 ≤ c * (⌈1 / c⌉₊ : ℝ) := by
    have := (div_le_iff₀ hc).1 hceil
    linarith
  by_contra hlt
  push Not at hlt
  have e : ((A.card : ℝ) ^ c) ^ (⌈1 / c⌉₊) = (A.card : ℝ) ^ (c * (⌈1 / c⌉₊ : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have hge : (A.card : ℝ) ≤ ((A.card : ℝ) ^ c) ^ (⌈1 / c⌉₊) := by
    rw [e]
    calc (A.card : ℝ) = (A.card : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (A.card : ℝ) ^ (c * (⌈1 / c⌉₊ : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 hck
  have hlt2 : ((A.card : ℝ) ^ c) ^ (⌈1 / c⌉₊) <
      ((Green86.numInInterval A θ t : ℕ) : ℝ) ^ (⌈1 / c⌉₊) :=
    pow_lt_pow_left₀ hlt (by positivity) (by omega)
  have h3 : ((Green86.numInInterval A θ t : ℕ) : ℝ) ^ (⌈1 / c⌉₊) ≤ (A.card : ℝ) := by
    exact_mod_cast h1
  linarith
