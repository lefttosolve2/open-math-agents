import OMAReductions.R_Erdos30_erdos_30_R3_H1_R2
import Mathlib.NumberTheory.Chebyshev

/-!
# Lower Sign at Doubled Squares (`Erdos30.R3.H1.R2.H2`): Bose–Bertrand `δ ≥ 1` Closure & Chebyshev–BHP Split

Reduces `OMA.R_Erdos30_erdos_30_R3_H1_R2.H2` (for every `δ > 0`, eventually
`(2 * m : ℝ) - (m : ℝ) ^ δ ≤ Erdos30.h ((2 * m) ^ 2)`) by proving unconditionally:

1. **Unconditional closure of `1 ≤ δ` (`lower_of_ge_one`)**: Combining Bertrand's postulate
   (`Nat.exists_prime_lt_and_le_two_mul m`) with Bose's Sidon construction
   (`OMA.R_Erdos30_erdos_30_R3.bose_sidon`) and `h_mono` yields `m ≤ Erdos30.h ((2 * m) ^ 2)` for
   all `m ≥ 1`, closing every `δ ≥ 1` unconditionally.
2. **Chebyshev `θ` prime extraction + Bose transfer (`lower_of_theta_growth`)**: Any `m ≥ 1` with
   `Chebyshev.theta (2 * m - m^δ) < Chebyshev.theta (2 * m)` admits a prime `p ∈ [2*m - m^δ, 2*m]`,
   and Bose's construction immediately gives `(2 * m : ℝ) - (m : ℝ) ^ δ ≤ Erdos30.h ((2 * m) ^ 2)`.
3. **Baker–Harman–Pintz (`21/40`) split**:
   - `H1`: Baker–Harman–Pintz short-interval Chebyshev growth (`21/40 < δ < 1`, eliminating
     `Erdos30.h` completely).
   - `H2`: Open sub-BHP Sidon lower-bound core at doubled squares (`0 < δ ≤ 21/40`).
-/

namespace OMA.R_Erdos30_erdos_30_R3_H1_R2_H2_R1

/-- Baker–Harman–Pintz short-interval Chebyshev growth (`21/40 < δ < 1`): eventually
`Chebyshev.theta (2 * m - m^δ) < Chebyshev.theta (2 * m)`. -/
def H1 : Prop :=
  ∀ δ : ℝ, (21 : ℝ) / 40 < δ → δ < 1 →
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
      Chebyshev.theta ((2 * m : ℝ) - (m : ℝ) ^ δ) < Chebyshev.theta (2 * m : ℝ)

/-- Open sub-BHP Sidon lower bound at doubled squares (`0 < δ ≤ 21/40`). -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ (21 : ℝ) / 40 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    (2 * m : ℝ) - (m : ℝ) ^ δ ≤ (Erdos30.h ((2 * m) ^ 2) : ℝ)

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

private lemma prime_le_h_sq {p M : ℕ} (hp : p.Prime) (hpM : p ≤ M) :
    (p : ℝ) ≤ (Erdos30.h (M ^ 2) : ℝ) := by
  have hbose : p ≤ Erdos30.h (p ^ 2 - 1) :=
    OMA.R_Erdos30_erdos_30_R3.bose_sidon hp.isPrimePow
  have hmono : Erdos30.h (p ^ 2 - 1) ≤ Erdos30.h (M ^ 2) :=
    OMA.R_Erdos30_erdos_30_R3.h_mono ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left hpM 2))
  exact_mod_cast (hbose.trans hmono)

private lemma lower_of_ge_one {δ : ℝ} (hδ : 1 ≤ δ) :
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m → (2 * m : ℝ) - (m : ℝ) ^ δ ≤ (Erdos30.h ((2 * m) ^ 2) : ℝ) := by
  refine ⟨1, fun m hm => ?_⟩
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hp_h : (p : ℝ) ≤ (Erdos30.h ((2 * m) ^ 2) : ℝ) := prime_le_h_sq hp hle
  have hm_le_p : (m : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt.le
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_le_pow : (m : ℝ) ≤ (m : ℝ) ^ δ := by
    calc (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (m : ℝ) ^ δ := Real.rpow_le_rpow_of_exponent_le hm1 hδ
  linarith

private lemma lower_of_theta_growth {δ : ℝ} (hδ1 : δ < 1)
    (hθ : ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
      Chebyshev.theta ((2 * m : ℝ) - (m : ℝ) ^ δ) < Chebyshev.theta (2 * m : ℝ)) :
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m → (2 * m : ℝ) - (m : ℝ) ^ δ ≤ (Erdos30.h ((2 * m) ^ 2) : ℝ) := by
  obtain ⟨K, hK⟩ := hθ
  refine ⟨max K 1, fun m hm => ?_⟩
  have hmK : K ≤ m := (le_max_left K 1).trans hm
  have hm1 : 1 ≤ m := (le_max_right K 1).trans hm
  have hmR1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hpow_le : (m : ℝ) ^ δ ≤ (m : ℝ) := by
    calc (m : ℝ) ^ δ ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hmR1 hδ1.le
      _ = (m : ℝ) := Real.rpow_one _
  have hx : (0 : ℝ) ≤ (2 * m : ℝ) - (m : ℝ) ^ δ := by linarith
  have hxy : (2 * m : ℝ) - (m : ℝ) ^ δ ≤ (2 * m : ℝ) := by
    have : (0 : ℝ) ≤ (m : ℝ) ^ δ := by positivity
    linarith
  obtain ⟨p, hp, hpx, hpy⟩ := exists_prime_of_theta_lt hx hxy (hK m hmK)
  have hp_le : p ≤ 2 * m := by exact_mod_cast hpy
  exact hpx.le.trans (prime_le_h_sq hp hp_le)

end Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R3_H1_R2.H2 := by
  intro hbhp hopen δ hδ
  by_cases h1 : 1 ≤ δ
  · exact lower_of_ge_one h1
  · push Not at h1
    by_cases h21 : (21 : ℝ) / 40 < δ
    · exact lower_of_theta_growth h1 (hbhp δ h21 h1)
    · push Not at h21
      exact hopen δ hδ h21

end OMA.R_Erdos30_erdos_30_R3_H1_R2_H2_R1
