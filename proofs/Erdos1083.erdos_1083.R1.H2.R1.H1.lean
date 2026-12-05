import OMAReductions.R_Erdos1083_erdos_1083_R1_H2_R1

/-!
Bridge for distinct distances in dimension `d ≥ 4`: the pure-`ℕ` bounds
`n ^ (2 m - d) ≤ f(n) ^ (m d)` (for every integer `m ≥ d`) imply the real bound
`n ^ (2 / d - ε) ≤ f(n)`. Given `ε > 0`, pick `m ≥ max d (1 / ε)`. If `f(n) < n ^ (2 / d - ε)`,
raising to the power `m d` gives `f(n) ^ (m d) < n ^ (2 m - ε m d) ≤ n ^ (2 m - d)`, a contradiction.
-/

namespace OMABridge1083

open Filter
open scoped EuclideanGeometry

lemma bridge : OMA.R_Erdos1083_erdos_1083_R1_H2_R1.H1 := by
  intro h d hd ε hε
  set m : ℕ := max d ⌈1 / ε⌉₊ with hm
  have hdm : d ≤ m := le_max_left _ _
  have hεm : 1 ≤ ε * m := by
    have h1 : 1 / ε ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right d ⌈1 / ε⌉₊)
    rw [div_le_iff₀ hε] at h1
    linarith
  obtain ⟨N, hN⟩ := h d hd m hdm
  rw [eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hNn : N ≤ n := le_of_max_le_left hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have key := hN n hNn
  have keyR : ((n : ℝ)) ^ (2 * m - d) ≤ (minimalDistinctDistances (ℝ^d) n : ℝ) ^ (m * d) := by
    exact_mod_cast key
  by_contra hlt
  push Not at hlt
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hmd : m * d ≠ 0 := by
    have : 0 < m := by omega
    positivity
  have h1 : (minimalDistinctDistances (ℝ^d) n : ℝ) ^ (m * d)
      < ((n : ℝ) ^ ((2 : ℝ) / d - ε)) ^ (m * d) :=
    pow_lt_pow_left₀ hlt (by positivity) hmd
  rw [← Real.rpow_mul_natCast hn0] at h1
  have h2 : (n : ℝ) ^ (((2 : ℝ) / d - ε) * ((m * d : ℕ) : ℝ))
      ≤ (n : ℝ) ^ (((2 * m - d : ℕ)) : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hn1
    have hsub : ((2 * m - d : ℕ) : ℝ) = 2 * m - d := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hsub]
    push_cast
    have : (2 : ℝ) / d * (m * d) = 2 * m := by
      field_simp
    have hd1 : (d : ℝ) ≤ ε * m * d := by nlinarith
    nlinarith
  rw [Real.rpow_natCast] at h2
  linarith

end OMABridge1083

theorem OMA.solution : OMA.R_Erdos1083_erdos_1083_R1_H2_R1.H1 := OMABridge1083.bridge
