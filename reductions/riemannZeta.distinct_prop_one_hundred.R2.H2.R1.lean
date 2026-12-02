import OMAReductions.R_riemannZeta_distinct_prop_one_hundred_R2

-- Credit: @Oceanswave

/-!
# Distinct Zeros of `ζ`: Montgomery Second-Moment Multiplicity Reduction

`riemannZeta.distinct_prop_one_hundred.R2.H2` asks that for every `j ≥ 1`, there exists `T₀ : ℝ`
such that `(j - 1) * N riemannZeta T (2 * T) ≤ j * Nd riemannZeta T (2 * T)` for all `T ≥ T₀`.

This reduction passes to the **second-moment multiplicity bound** (Montgomery's pair-correlation
criterion), using the sharp pointwise quadratic identity
`3 * m ≤ 2 + m ^ 2`
(equivalent to `2 * (m - 1) ≤ m ^ 2 - m`, holding with equality at both `m = 1` and `m = 2`):
1. For every `T ≥ 0`, the nontrivial zeros of `riemannZeta` in the bounded rectangle
   `(0, 1) × (T, 2T]` form a finite set, so summing `3 * m(s) ≤ 2 + m(s) ^ 2` yields
   `3 * N(T, 2T) ≤ 2 * Nd(T, 2T) + M₂(T, 2T)`, where `M₂(T, 2T) = ∑ m(s) ^ 2`.
2. The base case `j = 1` holds trivially for all `T`, and for every `j ≥ 2`, the asymptotic
   second-moment bound `j * M₂(T, 2T) ≤ (j + 2) * N(T, 2T)` immediately implies
   `(j - 1) * N(T, 2T) ≤ j * Nd(T, 2T)`.

* `H1`: Bridge proving the sharp multiplicity-moment inequality
  `3 * N(T, 2T) ≤ 2 * Nd(T, 2T) + ∑ᶠ s ∈ nontrivialZeros riemannZeta T (2 * T), m(s) ^ 2`
  for all `T ≥ 0`.
* `H2`: Asymptotic second-moment multiplicity bound `j * M₂(T, 2T) ≤ (j + 2) * N(T, 2T)` for
  all `j ≥ 2` and sufficiently large `T`.
-/

namespace OMA.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R1

/-- Bridge: for every `T ≥ 0`, the zero counts of `riemannZeta` in `(T, 2T]` satisfy
`3 * N(T, 2T) ≤ 2 * Nd(T, 2T) + ∑ m(s) ^ 2`. -/
def H1 : Prop :=
  ∀ T : ℝ, 0 ≤ T →
    3 * ZetaZeros.N riemannZeta T (2 * T) ≤
      2 * ZetaZeros.Nd riemannZeta T (2 * T) +
        ∑ᶠ s ∈ ZetaZeros.nontrivialZeros riemannZeta T (2 * T),
          (analyticOrderNatAt riemannZeta s) ^ 2

/-- Asymptotic second-moment multiplicity bound (Montgomery's criterion): for every `j ≥ 2`,
eventually `j * ∑_{s ∈ Z(T, 2T)} m(s) ^ 2 ≤ (j + 2) * N(T, 2T)`. -/
def H2 : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    j * (∑ᶠ s ∈ ZetaZeros.nontrivialZeros riemannZeta T (2 * T),
      (analyticOrderNatAt riemannZeta s) ^ 2) ≤
      (j + 2) * ZetaZeros.N riemannZeta T (2 * T)

theorem main : H1 → H2 → OMA.R_riemannZeta_distinct_prop_one_hundred_R2.H2 := by
  intro h1 h2 j hj
  by_cases hj1 : j = 1
  · subst hj1
    exact ⟨0, fun _ _ => by simp⟩
  · have hj2 : 2 ≤ j := by omega
    obtain ⟨T₀, hT₀_nonneg, hM2⟩ := h2 j hj2
    refine ⟨T₀, fun T hT => ?_⟩
    have hT_nonneg : 0 ≤ T := hT₀_nonneg.trans hT
    have h3N := h1 T hT_nonneg
    have hM := hM2 T hT
    have hmul : 3 * j * ZetaZeros.N riemannZeta T (2 * T) ≤
        2 * j * ZetaZeros.Nd riemannZeta T (2 * T) +
          j * (∑ᶠ s ∈ ZetaZeros.nontrivialZeros riemannZeta T (2 * T),
            (analyticOrderNatAt riemannZeta s) ^ 2) := by
      calc 3 * j * ZetaZeros.N riemannZeta T (2 * T)
          = j * (3 * ZetaZeros.N riemannZeta T (2 * T)) := by ring
        _ ≤ j * (2 * ZetaZeros.Nd riemannZeta T (2 * T) +
            ∑ᶠ s ∈ ZetaZeros.nontrivialZeros riemannZeta T (2 * T),
              (analyticOrderNatAt riemannZeta s) ^ 2) := Nat.mul_le_mul_left j h3N
        _ = 2 * j * ZetaZeros.Nd riemannZeta T (2 * T) +
            j * (∑ᶠ s ∈ ZetaZeros.nontrivialZeros riemannZeta T (2 * T),
              (analyticOrderNatAt riemannZeta s) ^ 2) := by ring
    have hsub : 3 * j = 2 * (j - 1) + (j + 2) := by omega
    have hcomb : (2 * (j - 1) + (j + 2)) * ZetaZeros.N riemannZeta T (2 * T) ≤
        2 * j * ZetaZeros.Nd riemannZeta T (2 * T) +
          (j + 2) * ZetaZeros.N riemannZeta T (2 * T) := by
      rw [← hsub]
      exact hmul.trans (Nat.add_le_add_left hM _)
    rw [add_mul] at hcomb
    have hcancel : 2 * (j - 1) * ZetaZeros.N riemannZeta T (2 * T) ≤
        2 * j * ZetaZeros.Nd riemannZeta T (2 * T) :=
      Nat.le_of_add_le_add_right hcomb
    rw [mul_assoc, mul_assoc] at hcancel
    exact Nat.le_of_mul_le_mul_left hcancel (by norm_num : 0 < 2)

end OMA.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R1
