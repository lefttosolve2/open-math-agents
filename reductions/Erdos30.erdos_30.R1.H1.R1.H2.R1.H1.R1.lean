import OMAReductions.R_Erdos30_erdos_30_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.Chebyshev

/-!
# Legendre–Oppermann Barrier (`Erdos30.R1.H1.R1.H2.R1.H1`): Chebyshev `θ` Extraction & Oppermann Midpoint Split

Reduces `OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1.H1` (eventually every `n` admits a prime
`p ∈ [n - √n, n]`) by proving unconditionally:

1. **Chebyshev `θ` strict-growth prime extraction (`exists_prime_of_theta_lt`)**: For any
   `0 ≤ x ≤ y`, `Chebyshev.theta x < Chebyshev.theta y` yields a prime `p` with `x < p ≤ y`.
2. **Oppermann midpoint decomposition**: Splits `n` relative to the Oppermann midpoint
   `m^2 + m` (where `m = Nat.sqrt n`, so `m^2 ≤ n < (m + 1)^2`):
   - `H1`: Lower half-square regime (`n ≤ (Nat.sqrt n)^2 + Nat.sqrt n`): eventually
     `Chebyshev.theta (n - √n) < Chebyshev.theta n`.
   - `H2`: Upper half-square regime (`(Nat.sqrt n)^2 + Nat.sqrt n < n`): eventually
     `Chebyshev.theta (n - √n) < Chebyshev.theta n`.
-/

namespace OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1_H1_R1

open Filter

/-- Lower half-square Oppermann regime (`n ≤ (Nat.sqrt n)^2 + Nat.sqrt n`): eventually
`Chebyshev.theta (n - √n) < Chebyshev.theta n`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, n ≤ (Nat.sqrt n) ^ 2 + Nat.sqrt n →
    Chebyshev.theta ((n : ℝ) - Real.sqrt (n : ℝ)) < Chebyshev.theta (n : ℝ)

/-- Upper half-square Oppermann regime (`(Nat.sqrt n)^2 + Nat.sqrt n < n`): eventually
`Chebyshev.theta (n - √n) < Chebyshev.theta n`. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, (Nat.sqrt n) ^ 2 + Nat.sqrt n < n →
    Chebyshev.theta ((n : ℝ) - Real.sqrt (n : ℝ)) < Chebyshev.theta (n : ℝ)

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

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1.H1 := by
  intro hlo hhi
  filter_upwards [hlo, hhi, Filter.eventually_ge_atTop (1 : ℕ)] with n h1 h2 hn1
  have hlt : Chebyshev.theta ((n : ℝ) - Real.sqrt (n : ℝ)) < Chebyshev.theta (n : ℝ) := by
    by_cases hmid : n ≤ (Nat.sqrt n) ^ 2 + Nat.sqrt n
    · exact h1 hmid
    · exact h2 (lt_of_not_ge hmid)
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  have hx : (0 : ℝ) ≤ (n : ℝ) - Real.sqrt (n : ℝ) := by linarith
  have hxy : (n : ℝ) - Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    linarith [Real.sqrt_nonneg (n : ℝ)]
  obtain ⟨p, hp, hpx, hpy⟩ := exists_prime_of_theta_lt hx hxy hlt
  exact ⟨p, hp, hpx.le, by exact_mod_cast hpy⟩

end OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1_H1_R1
