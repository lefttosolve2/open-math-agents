import OMAReductions.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2_H1_R1

/-
A bound for the number of distinct zeros in a dyadic rectangle suffices for the
multiplicity-weighted density estimate. A logarithmic bound on each multiplicity
costs an arbitrarily small power of the height. The count of distinct zeros
only needs to be estimated at rational abscissae below the desired abscissa.
-/

namespace OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2_H1_R1_H2_R1

/-- Logarithmic pointwise multiplicity bound, as follows by counting zeros
in the unit-height interval ending at the given zero. -/
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 1 → 0 < s.im →
    riemannZeta s = 0 → (analyticOrderNatAt riemannZeta s : ℝ) ≤ A * Real.log (s.im + 3)

/-- Bound for distinct zeros in a dyadic height block at a rational abscissa.
The finite set may contain any subset of the zeros in the rectangle. -/
def H2 : Prop :=
  ∀ q : ℚ, (1 / 2 : ℝ) < (q : ℝ) → (q : ℝ) ≤ (25 / 32 : ℝ) →
    ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ (j : ℕ) (Z : Finset ℂ),
      (∀ s ∈ Z, (q : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧
        (2 : ℝ) ^ j < s.im ∧ s.im ≤ (2 : ℝ) ^ (j + 1) ∧ riemannZeta s = 0) →
      (Z.card : ℝ) ≤ B * ((2 : ℝ) ^ j) ^ (2 * (1 - (q : ℝ)) + ε)

theorem main : H1 → H2 → OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2_H1_R1.H2 := by
  classical
  intro hmul hdistinct σ hσlo hσhi ε hε
  obtain ⟨A, hA, hmul⟩ := hmul
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨q, hqlo, hqσ⟩ := exists_rat_btwn (max_lt hσlo (show σ - δ < σ by linarith))
  have hqhalf : (1 / 2 : ℝ) < (q : ℝ) := (le_max_left _ _).trans_lt hqlo
  obtain ⟨B, hB, hdistinct⟩ := hdistinct q hqhalf (hqσ.le.trans hσhi) δ hδ
  let K : ℝ := A * (5 : ℝ) ^ δ / δ
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K * B, mul_pos hK hB, fun j => ?_⟩
  let t : ℝ := (2 : ℝ) ^ j
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : 1 ≤ t := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  let S : Set ℂ := {s | σ ≤ s.re ∧ s.re ≤ 1 ∧ t < s.im ∧ s.im ≤ (2 : ℝ) ^ (j + 1)}
  let W : Set ℂ := {s ∈ S | riemannZeta s = 0}
  have hW : W.Finite := (DensityHypothesis.zetaZeroSet_finite σ ((2 : ℝ) ^ (j + 1))).subset
    fun s hs => ⟨hs.1.1, hs.1.2.1, ht.trans hs.1.2.2.1, hs.1.2.2.2, hs.2⟩
  let Z := hW.toFinset
  have hZ : (Z : Set ℂ) = W := hW.coe_toFinset
  have hw {s : ℂ} (hs : s ∈ Z) : s ∈ W := by rw [← hZ]; exact hs
  have hcard := hdistinct j Z fun s hs =>
    ⟨hqσ.le.trans (hw hs).1.1, (hw hs).1.2.1, (hw hs).1.2.2.1, (hw hs).1.2.2.2, (hw hs).2⟩
  have hterm (s : ℂ) (hs : s ∈ Z) : (analyticOrderNatAt riemannZeta s : ℝ) ≤ K * t ^ δ := by
    have hsW := hw hs
    have hspos : 0 < s.im := ht.trans hsW.1.2.2.1
    have hheight : s.im ≤ t * 2 := by simpa only [t, pow_succ] using hsW.1.2.2.2
    calc
      (analyticOrderNatAt riemannZeta s : ℝ) ≤ A * Real.log (s.im + 3) :=
        hmul s (hσlo.le.trans hsW.1.1) hsW.1.2.1 hspos hsW.2
      _ ≤ A * Real.log (5 * t) := mul_le_mul_of_nonneg_left
        (Real.log_le_log (by linarith) (by linarith)) hA.le
      _ ≤ A * ((5 * t) ^ δ / δ) :=
        mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (by positivity) hδ) hA.le
      _ = K * t ^ δ := by
        rw [Real.mul_rpow (by norm_num) ht.le]
        dsimp only [K]
        ring
  have hexp : 2 * (1 - (q : ℝ)) + δ + δ ≤ 2 * (1 - σ) + ε := by
    have hqclose : σ - δ < (q : ℝ) := (le_max_right _ _).trans_lt hqlo
    dsimp [δ] at hqclose ⊢
    linarith
  change (Complex.zeroCountOn riemannZeta S : ℝ) ≤ _
  rw [← Complex.zeroCountOn_sep_eq_zero riemannZeta S]
  change ((∑ᶠ s ∈ W, analyticOrderNatAt riemannZeta s : ℕ) : ℝ) ≤ _
  rw [← hZ, finsum_mem_coe_finset, Nat.cast_sum]
  calc
    (∑ s ∈ Z, (analyticOrderNatAt riemannZeta s : ℝ)) ≤ (Z.card : ℝ) * (K * t ^ δ) := by
      simpa using (Finset.sum_le_sum hterm :
        (∑ s ∈ Z, (analyticOrderNatAt riemannZeta s : ℝ)) ≤ ∑ _s ∈ Z, K * t ^ δ)
    _ ≤ (B * t ^ (2 * (1 - (q : ℝ)) + δ)) * (K * t ^ δ) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (K * B) * t ^ (2 * (1 - (q : ℝ)) + δ + δ) := by
      rw [Real.rpow_add ht (2 * (1 - (q : ℝ)) + δ) δ]
      ring
    _ ≤ (K * B) * t ^ (2 * (1 - σ) + ε) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 hexp) (by positivity)

end OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2_H1_R1_H2_R1
