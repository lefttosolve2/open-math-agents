import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H2_R1
import Mathlib

/-!
Step EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R1.H2.R1.H1:
hypothesis H1 of reduction EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R1.H2.R1.

If for every `k ≥ 1` the count `N(H)` of negative twists `-H ≤ d < 0` of rank at least two
eventually satisfies `k * N(H) ≤ H`, then `N(H) / H` tends to `0`.

Proof. A general lemma: if `f : ℕ → ℕ` has `k * f H ≤ H` for all large `H`, for each `k ≥ 1`,
then `f H / H → 0`. Given `ε > 0`, choose `k > 1/ε`; for large `H ≥ 1`,
`f H ≤ H / k < ε * H`.
-/

namespace OMA.GoldfeldTwoLeR1H2R1H1Proof

open Filter Topology

theorem tendsto_of_mul_le (f : ℕ → ℕ)
    (hf : ∀ k : ℕ, 1 ≤ k → ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → k * f H ≤ H) :
    Tendsto (fun H : ℕ => (f H : ℝ) / (H : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by
    have h0 : 0 < k := by exact_mod_cast hkpos
    omega
  have hkε : 1 < ε * k := by
    have h2 := (div_lt_iff₀ hε).mp hk
    linarith
  obtain ⟨H₀, hH₀⟩ := hf k hk1
  refine ⟨max H₀ 1, fun H hH => ?_⟩
  have hH0 : H₀ ≤ H := le_of_max_le_left hH
  have hH1 : 1 ≤ H := le_of_max_le_right hH
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
  have hkf : (k : ℝ) * f H ≤ H := by exact_mod_cast hH₀ H hH0
  have hf0 : (0 : ℝ) ≤ f H := Nat.cast_nonneg _
  simp only [Real.dist_eq, sub_zero]
  rw [abs_of_nonneg (div_nonneg hf0 hHpos.le), div_lt_iff₀ hHpos]
  nlinarith [mul_lt_mul_of_pos_left hkε hHpos, hkpos, hkf]

end OMA.GoldfeldTwoLeR1H2R1H1Proof

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H2_R1.H1 := by
  intro h E
  exact OMA.GoldfeldTwoLeR1H2R1H1Proof.tendsto_of_mul_le _ (h E)
