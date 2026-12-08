import OMAReductions.R_oeis_a104977_R1

-- Step oeis-a104977.R1.H2: hypothesis H2 of reduction oeis-a104977.R1
-- Credit: @nunukim
-- H2 := ∀ n m k : ℕ, n ≤ k → PowerSeries.coeff n (cf m k) = PowerSeries.coeff n (cf m n)

open OMA.S_oeis_a104977 PowerSeries

namespace OMA.Helpers

/-- Every convergent has constant term 1. -/
lemma a104977_cc (m k : ℕ) : constantCoeff (cf m k) = 1 := by
  cases k <;> simp [cf]

/-- Convergents of depth `j` and `k ≥ j` agree modulo `X^(j+1)`. -/
lemma a104977_dvd (j : ℕ) : ∀ m k : ℕ, j ≤ k → (X : ℚ⟦X⟧) ^ (j + 1) ∣ cf m k - cf m j := by
  induction j with
  | zero =>
    intro m k _
    cases k with
    | zero => simp
    | succ k => exact ⟨C (b m) * (cf (m + 1) k)⁻¹, by simp only [cf]; ring⟩
  | succ j ih =>
    intro m k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨c, hc⟩ := ih (m + 1) k (by omega)
    have hA := PowerSeries.mul_inv_cancel (cf (m + 1) k) (by rw [a104977_cc]; exact one_ne_zero)
    have hB := PowerSeries.mul_inv_cancel (cf (m + 1) j) (by rw [a104977_cc]; exact one_ne_zero)
    refine ⟨-(C (b m) * (cf (m + 1) k)⁻¹ * (cf (m + 1) j)⁻¹ * c), ?_⟩
    simp only [cf]
    linear_combination (-(C (b m) * X * (cf (m + 1) k)⁻¹ * (cf (m + 1) j)⁻¹)) * hc
      + (C (b m) * X * (cf (m + 1) j)⁻¹) * hA - (C (b m) * X * (cf (m + 1) k)⁻¹) * hB

end OMA.Helpers

theorem OMA.solution : OMA.R_oeis_a104977_R1.H2 := by
  intro n m k hnk
  have h := (PowerSeries.X_pow_dvd_iff.1 (OMA.Helpers.a104977_dvd n m k hnk)) n (Nat.lt_succ_self n)
  rw [map_sub] at h
  exact sub_eq_zero.1 h
