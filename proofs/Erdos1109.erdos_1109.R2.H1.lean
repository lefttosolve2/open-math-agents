import OMAReductions.R_Erdos1109_erdos_1109_R2
import Mathlib

/-! Step H1 of Erdos1109.erdos_1109.R2: from f N ^ k ≤ C ^ k * N for every k, take k with
1 / k ≤ ε; k-th roots give f N ≤ C * N ^ (1 / k) ≤ C * N ^ ε for N ≥ 1. -/

namespace E1109R2H1

lemma bridge (f : ℕ → ℕ)
    (h : ∀ k : ℕ, 0 < k → ∃ C N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → f N ^ k ≤ C ^ k * N)
    (ε : ℝ) (hε : 0 < ε) :
    (fun N : ℕ => (f N : ℝ)) =O[Filter.atTop] (fun N : ℕ => (N : ℝ) ^ ε) := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hk0 : k + 1 ≠ 0 := by omega
  have hkr : ((k + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hk0
  obtain ⟨C, N₀, hC⟩ := h (k + 1) (by omega)
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop N₀, Filter.eventually_ge_atTop 1] with N hN hN1
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hN0 _)]
  have h1 : ((N : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0, div_mul_cancel₀ _ hkr, Real.rpow_one]
  have h2 : ((f N : ℝ)) ^ (k + 1) ≤ ((C : ℝ) * (N : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) := by
    rw [mul_pow, h1]
    exact_mod_cast hC N hN
  have h3 : (0 : ℝ) ≤ (C : ℝ) * (N : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hN0 _)
  have h4 := le_of_pow_le_pow_left₀ hk0 h3 h2
  have h5 : (N : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) ≤ (N : ℝ) ^ ε := by
    apply Real.rpow_le_rpow_of_exponent_le hN1'
    push_cast
    exact hk.le
  exact h4.trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _))

end E1109R2H1

theorem OMA.solution : OMA.R_Erdos1109_erdos_1109_R2.H1 := by
  intro h ε hε
  exact E1109R2H1.bridge Erdos1109.f h ε hε
