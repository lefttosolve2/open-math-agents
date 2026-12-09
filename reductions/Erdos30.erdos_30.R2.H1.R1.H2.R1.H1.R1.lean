import OMAReductions.R_Erdos30_erdos_30_R2_H1_R1_H2_R1
import Mathlib.NumberTheory.Chebyshev

/-!
# Baker–Harman–Pintz Prime-Gap Band (`Erdos30.R2.H1.R1.H2.R1.H1`): Chebyshev `θ` Extraction & Huxley–BHP Split

Reduces `OMA.R_Erdos30_erdos_30_R2_H1_R1_H2_R1.H1` (for `21/40 < δ < 1`, eventually every `m`
admits a prime `p ∈ [m - m^δ / 2, m]`) by proving unconditionally:

1. **Chebyshev `θ` strict-growth prime extraction (`exists_prime_of_theta_lt`)**: For any
   `0 ≤ x ≤ y`, if `Chebyshev.theta x < Chebyshev.theta y`, then there exists a prime `p : ℕ`
   with `x < (p : ℝ)` and `(p : ℝ) ≤ y`.
2. **Classical Huxley (`7/12`) vs. sieve Baker–Harman–Pintz (`21/40`) split**:
   - `H1`: Classical zero-density prime-gap regime (`7/12 < δ < 1`, Huxley 1972):
     eventually `Chebyshev.theta ((m : ℝ) - (m : ℝ) ^ δ / 2) < Chebyshev.theta m`.
   - `H2`: Sieve prime-gap regime (`21/40 < δ ≤ 7/12`, Baker–Harman–Pintz 2001):
     eventually `Chebyshev.theta ((m : ℝ) - (m : ℝ) ^ δ / 2) < Chebyshev.theta m`.
-/

namespace OMA.R_Erdos30_erdos_30_R2_H1_R1_H2_R1_H1_R1

/-- Classical Huxley (1972) zero-density regime (`7/12 < δ < 1`): eventually
`Chebyshev.theta (m - m^δ / 2) < Chebyshev.theta m`. -/
def H1 : Prop :=
  ∀ δ : ℝ, (7 : ℝ) / 12 < δ → δ < 1 →
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
      Chebyshev.theta ((m : ℝ) - (m : ℝ) ^ δ / 2) < Chebyshev.theta (m : ℝ)

/-- Baker–Harman–Pintz (2001) sieve regime (`21/40 < δ ≤ 7/12`): eventually
`Chebyshev.theta (m - m^δ / 2) < Chebyshev.theta m`. -/
def H2 : Prop :=
  ∀ δ : ℝ, (21 : ℝ) / 40 < δ → δ ≤ (7 : ℝ) / 12 →
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
      Chebyshev.theta ((m : ℝ) - (m : ℝ) ^ δ / 2) < Chebyshev.theta (m : ℝ)

section Proof

private lemma exists_prime_of_theta_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hlt : Chebyshev.theta x < Chebyshev.theta y) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  by_contra hno
  push Not at hno
  have hsub : (Finset.Iic ⌊y⌋₊).filter Nat.Prime ⊆ (Finset.Iic ⌊x⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp ⊢
    refine ⟨?_, hp.2⟩
    have hpy : (p : ℝ) ≤ y := (Nat.cast_le.mpr hp.1).trans (Nat.floor_le (hx.trans hxy))
    have hpx : (p : ℝ) ≤ x := by
      by_contra hgt
      push Not at hgt
      exact absurd hpy (not_le.mpr (hno p hp.2 hgt))
    exact Nat.le_floor hpx
  have hle : Chebyshev.theta y ≤ Chebyshev.theta x := by
    unfold Chebyshev.theta
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_le
    exact Real.log_nonneg hp1
  linarith

private lemma prime_gap_of_theta_growth {δ : ℝ} (hδ1 : δ < 1)
    (hθ : ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
      Chebyshev.theta ((m : ℝ) - (m : ℝ) ^ δ / 2) < Chebyshev.theta (m : ℝ)) :
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
      ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ (m : ℝ) - (m : ℝ) ^ δ / 2 ≤ (p : ℝ) := by
  obtain ⟨K, hK⟩ := hθ
  refine ⟨max K 1, fun m hm => ?_⟩
  have hmK : K ≤ m := (le_max_left K 1).trans hm
  have hm1 : 1 ≤ m := (le_max_right K 1).trans hm
  have hmR1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hpow_le : (m : ℝ) ^ δ ≤ (m : ℝ) := by
    calc (m : ℝ) ^ δ ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hmR1 hδ1.le
      _ = (m : ℝ) := Real.rpow_one _
  have hx : (0 : ℝ) ≤ (m : ℝ) - (m : ℝ) ^ δ / 2 := by linarith
  have hxy : (m : ℝ) - (m : ℝ) ^ δ / 2 ≤ (m : ℝ) := by
    have : (0 : ℝ) ≤ (m : ℝ) ^ δ := by positivity
    linarith
  obtain ⟨p, hp, hpx, hpy⟩ := exists_prime_of_theta_lt hx hxy (hK m hmK)
  exact ⟨p, hp, by exact_mod_cast hpy, hpx.le⟩

end Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H1_R1_H2_R1.H1 := by
  intro hhux hbhp δ hδ_lo hδ_hi
  by_cases h712 : (7 : ℝ) / 12 < δ
  · exact prime_gap_of_theta_growth hδ_hi (hhux δ h712 hδ_hi)
  · push Not at h712
    exact prime_gap_of_theta_growth hδ_hi (hbhp δ hδ_lo h712)

end OMA.R_Erdos30_erdos_30_R2_H1_R1_H2_R1_H1_R1
