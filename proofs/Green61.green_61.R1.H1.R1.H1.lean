import OMAReductions.R_Green61_green_61_R1_H1_R1
import Mathlib

/-! From `n^(k-1) ≤ |A|^k` for every `k ≥ 2` to `n^(1-ε) ≤ |A|` eventually: take `k ≥ 1/ε`. -/

namespace Green61Bridge

lemma key (n c k : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) (h : n ^ (k - 1) ≤ c ^ k) (ε : ℝ)
    (he : 1 / (k : ℝ) ≤ ε) : (n : ℝ) ^ (1 - ε) ≤ c := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ (1 - 1 / (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  have h2 : ((n : ℝ) ^ (1 - 1 / (k : ℝ))) ^ k = (n : ℝ) ^ (k - 1) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    have : (1 - 1 / (k : ℝ)) * k = ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      field_simp
      ring
    rw [this, Real.rpow_natCast]
  have h3 : ((n : ℝ) ^ (1 - 1 / (k : ℝ))) ^ k ≤ (c : ℝ) ^ k := by
    rw [h2]; exact_mod_cast h
  have h4 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : k ≠ 0)).mp h3
  linarith

end Green61Bridge

theorem OMA.solution : OMA.R_Green61_green_61_R1_H1_R1.H1 := by
  intro h ε hε
  have hk2 : 2 ≤ max 2 ⌈1 / ε⌉₊ := le_max_left _ _
  have hkpos : (0 : ℝ) < (max 2 ⌈1 / ε⌉₊ : ℕ) := by exact_mod_cast (by omega : 0 < max 2 ⌈1 / ε⌉₊)
  have he : 1 / ((max 2 ⌈1 / ε⌉₊ : ℕ) : ℝ) ≤ ε := by
    have : 1 / ε ≤ ((max 2 ⌈1 / ε⌉₊ : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    exact (one_div_le hkpos hε).mpr this
  obtain ⟨N, hN⟩ := h _ hk2
  rw [Filter.eventually_atTop]
  exact ⟨max N 1, fun n hn A hA =>
    Green61Bridge.key n A.card _ hk2 (le_of_max_le_right hn)
      (hN n (le_of_max_le_left hn) A hA) ε he⟩
