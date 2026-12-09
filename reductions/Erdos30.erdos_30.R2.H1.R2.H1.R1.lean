import OMAReductions.R_Erdos30_erdos_30_R2_H1_R2
import Mathlib.NumberTheory.Chebyshev

/-!
# Baker–Harman–Pintz Prime-Gap Band (`Erdos30.R2.H1.R2.H1`): Chebyshev `θ` Prime Extraction & PNT/BHP Split

Reduces `OMA.R_Erdos30_erdos_30_R2_H1_R2.H1` (for `21/40 < δ ≤ 1`, eventually every `n` admits a
prime `p ∈ [n - n^δ / 12, n]`) by proving unconditionally:

1. **Chebyshev `θ` strict-growth prime extraction (`exists_prime_of_theta_lt`)**: For any
   `0 ≤ x ≤ y`, if `Chebyshev.theta x < Chebyshev.theta y`, then there exists a prime `p : ℕ`
   with `x < (p : ℝ)` and `(p : ℝ) ≤ y`.
2. **Regime split at `δ = 1`**:
   - `H1`: Linear-interval Chebyshev growth (`δ = 1`, immediate from the Prime Number Theorem
     `θ(x) ~ x`): eventually `Chebyshev.theta ((11 / 12 : ℝ) * n) < Chebyshev.theta n`.
   - `H2`: Baker–Harman–Pintz (2001) short-interval Chebyshev growth (`21/40 < δ < 1`):
     eventually `Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ δ / 12) < Chebyshev.theta n`.
-/

namespace OMA.R_Erdos30_erdos_30_R2_H1_R2_H1_R1

/-- Linear-interval Chebyshev growth (`δ = 1`, consequence of PNT): eventually
`Chebyshev.theta ((11 / 12) * n) < Chebyshev.theta n`. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, K ≤ n → Chebyshev.theta ((11 / 12 : ℝ) * (n : ℝ)) < Chebyshev.theta (n : ℝ)

/-- Baker–Harman–Pintz (2001) short-interval Chebyshev growth (`21/40 < δ < 1`): eventually
`Chebyshev.theta (n - n^δ / 12) < Chebyshev.theta n`. -/
def H2 : Prop :=
  ∀ δ : ℝ, (21 : ℝ) / 40 < δ → δ < 1 →
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
      Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ δ / 12) < Chebyshev.theta (n : ℝ)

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

end Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H1_R2.H1 := by
  intro hpnt hbhp δ hδ_lo hδ_hi
  rcases eq_or_lt_of_le hδ_hi with rfl | hδ_lt
  · obtain ⟨K, hK⟩ := hpnt
    refine ⟨max K 1, fun n hn => ?_⟩
    have hnK : K ≤ n := (le_max_left K 1).trans hn
    have hlt := hK n hnK
    have hx : (0 : ℝ) ≤ (11 / 12 : ℝ) * (n : ℝ) := by positivity
    have hxy : (11 / 12 : ℝ) * (n : ℝ) ≤ (n : ℝ) := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    obtain ⟨p, hp, hpx, hpy⟩ := exists_prime_of_theta_lt hx hxy hlt
    refine ⟨p, hp, by exact_mod_cast hpy, ?_⟩
    rw [Real.rpow_one]
    linarith
  · obtain ⟨K, hK⟩ := hbhp δ hδ_lo hδ_lt
    refine ⟨max K 1, fun n hn => ?_⟩
    have hnK : K ≤ n := (le_max_left K 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right K 1).trans hn
    have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hpow_le : (n : ℝ) ^ δ ≤ (n : ℝ) := by
      calc (n : ℝ) ^ δ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnR1 hδ_lt.le
        _ = (n : ℝ) := Real.rpow_one _
    have hx : (0 : ℝ) ≤ (n : ℝ) - (n : ℝ) ^ δ / 12 := by linarith
    have hxy : (n : ℝ) - (n : ℝ) ^ δ / 12 ≤ (n : ℝ) := by
      have : (0 : ℝ) ≤ (n : ℝ) ^ δ := by positivity
      linarith
    obtain ⟨p, hp, hpx, hpy⟩ := exists_prime_of_theta_lt hx hxy (hK n hnK)
    exact ⟨p, hp, by exact_mod_cast hpy, hpx.le⟩

end OMA.R_Erdos30_erdos_30_R2_H1_R2_H1_R1
