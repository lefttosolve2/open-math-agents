import OMAStatements.S_arxiv_1903_03869
import Mathlib

/-!
Compare coefficients. With s the natural representative of r mod 4 and m = (n + s) mod 4,
the n-th coefficient of the left side is (sum over k < 4 of (I ^ m) ^ k / 4) times the n-th
coefficient of f; this sum is 1 when m = 0 and 0 otherwise, by a direct computation with I ^ 2 = -1.
-/

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03869.main := by
  intro f r
  ext n
  have hs' : ((r % 4).toNat : ℤ) = r % 4 := Int.toNat_of_nonneg (Int.emod_nonneg r (by norm_num))
  obtain ⟨s, hs⟩ : ∃ s, s = (r % 4).toNat := ⟨_, rfl⟩
  rw [← hs] at hs' ⊢
  obtain ⟨m, hm⟩ : ∃ m, m = (n + s) % 4 := ⟨_, rfl⟩
  have hc : (((n : ℤ) + r) % 4 = 0) ↔ m = 0 := by
    constructor <;> intro h <;> omega
  have h4 : ∀ a : ℕ, Complex.I ^ a = Complex.I ^ (a % 4) := by
    intro a
    conv_lhs => rw [← Nat.div_add_mod a 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  have key : ∀ k : ℕ, Complex.I ^ (k * s) * (Complex.I ^ k) ^ n = (Complex.I ^ m) ^ k := by
    intro k
    rw [hm, ← h4 (n + s), ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  simp only [map_sum, coeff_C_mul, coeff_rescale, coeff_mk]
  have term : ∀ k ∈ Finset.range 4, Complex.I ^ (k * s) / 4 * ((Complex.I ^ k) ^ n * coeff n f)
      = (Complex.I ^ m) ^ k / 4 * coeff n f := by
    intro k _
    rw [← key k]
    ring
  rw [Finset.sum_congr rfl term]
  have hm4 : m < 4 := by omega
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  interval_cases m
  · rw [if_pos (hc.2 rfl)]
    ring
  · rw [if_neg (fun h => absurd (hc.1 h) (by norm_num))]
    linear_combination (coeff n f / 4 * (1 + Complex.I)) * Complex.I_sq
  · rw [if_neg (fun h => absurd (hc.1 h) (by norm_num))]
    linear_combination (coeff n f / 4 * (1 + Complex.I ^ 4)) * Complex.I_sq
  · rw [if_neg (fun h => absurd (hc.1 h) (by norm_num))]
    linear_combination (coeff n f / 4 * (1 + Complex.I ^ 3) * (1 - Complex.I ^ 2 + Complex.I ^ 4)) *
      Complex.I_sq
