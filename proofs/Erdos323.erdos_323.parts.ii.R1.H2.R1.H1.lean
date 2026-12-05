import OMAReductions.R_Erdos323_erdos_323_parts_ii_R1_H2_R1

/-!
Bridge for Erdős 323 (ii), `3 ≤ m < k`: a natural-number bound `x ^ m ≤ C * f k m x ^ k`
for large `x` gives `x ^ (m / k) = O(f k m x)`. Taking `k`-th powers,
`(x ^ (m / k)) ^ k = x ^ m ≤ C * f ^ k ≤ (C * f) ^ k` (as `C ≥ 1`), so `x ^ (m / k) ≤ C * f`.
-/

namespace Erdos323BridgeH2R1H1

open Filter Asymptotics

lemma pointwise (k m C x : ℕ) (hk : k ≠ 0) (hC : 1 ≤ C)
    (h : x ^ m ≤ C * (Erdos323.f k m x) ^ k) :
    (x : ℝ) ^ ((m : ℝ) / (k : ℝ)) ≤ (C : ℝ) * (Erdos323.f k m x : ℝ) := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have hpow : ((x : ℝ) ^ ((m : ℝ) / (k : ℝ))) ^ k = (x : ℝ) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0, div_mul_cancel₀ _ hkR, Real.rpow_natCast]
  have hR : (x : ℝ) ^ m ≤ (C : ℝ) * (Erdos323.f k m x : ℝ) ^ k := by exact_mod_cast h
  have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hCk : (C : ℝ) ≤ (C : ℝ) ^ k := le_self_pow₀ hC1 hk
  have hf0 : (0 : ℝ) ≤ (Erdos323.f k m x : ℝ) ^ k := by positivity
  apply le_of_pow_le_pow_left₀ hk (by positivity)
  rw [hpow, mul_pow]
  calc (x : ℝ) ^ m ≤ (C : ℝ) * (Erdos323.f k m x : ℝ) ^ k := hR
    _ ≤ (C : ℝ) ^ k * (Erdos323.f k m x : ℝ) ^ k := mul_le_mul_of_nonneg_right hCk hf0

end Erdos323BridgeH2R1H1

theorem OMA.solution : OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R1.H1 := by
  intro h k m hm hmk
  obtain ⟨C, X, hC, hX⟩ := h k m hm hmk
  have hk : k ≠ 0 := by omega
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop X] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact Erdos323BridgeH2R1H1.pointwise k m C x hk hC (hX x hx)
