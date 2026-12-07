import OMAReductions.R_oeis_a242241_R1

/-!
Use the prime 2n+1 whenever its first vanishing reciprocal-square sum is at n.
-/

namespace OMA.R_oeis_a242241_R1_H1_R1

open OMA.S_oeis_a242241

private def harmonic (n : ℕ) : ℚ := ∑ i ∈ Finset.Icc 1 n, 1 / (i : ℚ)^2

/-- Every prime greater than three divides the numerator of the sum
of inverse squares up to its half-index. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → (2*n+1).Prime → RatModZero (harmonic n) (2*n+1)

/-- When the natural prime already occurs at an earlier index, find another witness. -/
def H2 : Prop :=
  ∀ n : ℕ, 12 < n → (2*n+1).Prime →
    (∃ k : ℕ, 0 < k ∧ k < n ∧ RatModZero (harmonic k) (2*n+1)) →
    ∃ p : ℕ, p.Prime ∧ RatModZero (harmonic n) p ∧
      ∀ k : ℕ, 0 < k → k < n → ¬ RatModZero (harmonic k) p

theorem main : H1 → H2 → OMA.R_oeis_a242241_R1.H1 := by
  intro half residual n hn hp
  by_cases earlier : ∃ k : ℕ, 0 < k ∧ k < n ∧ RatModZero (harmonic k) (2*n+1)
  · exact residual n hn hp earlier
  · refine ⟨2*n+1, hp, half n (by omega) hp, ?_⟩
    intro k hk hkn hz
    exact earlier ⟨k, hk, hkn, hz⟩

end OMA.R_oeis_a242241_R1_H1_R1
