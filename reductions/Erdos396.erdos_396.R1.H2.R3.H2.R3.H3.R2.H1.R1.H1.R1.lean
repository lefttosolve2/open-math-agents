import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1

/-!
# Splitting the smooth-block supply into a marginal density and a correlation bound

Hypothesis H1 of the parent reduction asks, for every `k ≥ 6` and every `D`, for some
`y ≥ max (2 * k + 1) Y` and arbitrarily large `X`, more than `(D / y) * X` values `t < X`
for which every number `n - i = (y!)² (t + 1) - (i + 1)`, `i ≤ k`, has no prime divisor
`p > y` with `p ^ 2 > 2 * n`, where `n = (y!)² (t + 1) - 1`.  Writing `n - i = (i + 1) * m_i`
with `m_i = ((y!)² / (i + 1)) (t + 1) - 1`, each `m_i` is coprime to every prime at most `y`,
and for `p > y` the divisor conditions on `n - i` and on `m_i` coincide, so the condition says
that every `m_i` is `sqrt (2 * n)`-smooth.  Heuristically each single shift holds with density
tending to `1 - log 2 ≈ 0.307` and the joint density is about `(1 - log 2) ^ (k + 1) > 0`, so
`y` times the joint density is unbounded and H1 should hold.  What is missing is the joint
large-prime-factor law of `k + 1` shifts of one variable: Balog-Wooley gives only a thin set
(the `D = 0` case) and Matthiesen-Wang needs pairwise independent linear parts.

This reduction splits H1 into two independent inputs, both of which are used:
* `H1`, the marginals: for every `y ≥ 2 * k + 1` and every shift `i ≤ k` the single-shift
  condition holds for at least a quarter of all `t < X` once `X` is large (de Bruijn-type
  counting of `sqrt (2 * n)`-smooth values of one linear form in the residue class
  `-(i + 1)` mod `(y!)²`; the smoothness cutoff only involves primes above `y`, so the
  residue class costs nothing).
* `H2`, the correlation: the product of the `k + 1` marginal counts is at most
  `c * X ^ k` times the joint count, the joint-Dickman-type input.  Neither hypothesis
  implies the other: `H2` alone is vacuous when the marginals vanish, and `H1` alone says
  nothing about the intersection.
The assembly is bookkeeping: the joint count is then at least `X / (c * 4 ^ (k + 1))` for
all large `X`, and `y = max (max (2 * k + 1) Y) (D * c * 4 ^ (k + 1) + 1)` gives
`D * X < y * joint`.
-/

-- Reduction Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R2.H1.R1.H1.R1 of step Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R2.H1.R1.H1
-- Credit: @whiteblueman

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1_H1_R1

open Finset
open scoped Classical

/-- Marginal supply: for every `k ≥ 6`, every `y ≥ 2 * k + 1` and every shift `i ≤ k`,
the single-shift smoothness condition holds for at least a quarter of all `t < X` once
`X` is large.  (De Bruijn-type: `sqrt (2 * n)`-smooth values of the linear form
`(y!)² (t + 1) - (i + 1)` in the residue class `-(i + 1)` mod `(y!)²`; the cutoff
`sqrt (2 * n)` only involves primes above `y`, so the residue class costs nothing.) -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ y : ℕ, 2 * k + 1 ≤ y → ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ i ≤ k,
    X ≤ 4 * ((range X).filter fun t =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n).card

/-- Correlation: the product of the `k + 1` marginal counts is at most `c * X ^ k` times
the joint count.  Together with the marginals this forces the joint count to be at least
`X / (c * 4 ^ (k + 1))`: positive joint density, with the constant measuring how far the
`k + 1` shifts deviate from independence.  This is the joint large-prime-factor input. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ c : ℕ, 0 < c ∧ ∀ y : ℕ, 2 * k + 1 ≤ y → ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∏ i ∈ range (k + 1),
      ((range X).filter fun t =>
        let n := y.factorial ^ 2 * (t + 1) - 1
        ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n).card) ≤
      c * ((range X).filter fun t =>
        let n := y.factorial ^ 2 * (t + 1) - 1
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n).card * X ^ k

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1.H1 := by
  intro hmarg hcorr k hk D Y
  obtain ⟨c, hc, hcorr⟩ := hcorr k hk
  obtain ⟨y, hy, hyk, hyD⟩ :
      ∃ y, max (2 * k + 1) Y ≤ y ∧ 2 * k + 1 ≤ y ∧ D * c * 4 ^ (k + 1) + 1 ≤ y :=
    ⟨max (max (2 * k + 1) Y) (D * c * 4 ^ (k + 1) + 1), le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_left _ _), le_max_right _ _⟩
  refine ⟨y, hy, fun B => ?_⟩
  obtain ⟨X₀m, hmarg⟩ := hmarg k hk y hyk
  obtain ⟨X₀c, hcorr⟩ := hcorr y hyk
  obtain ⟨X, hXB, hXm, hXc, hX1⟩ :
      ∃ X, B ≤ X ∧ X₀m ≤ X ∧ X₀c ≤ X ∧ 1 ≤ X :=
    ⟨max (max (max B X₀m) X₀c) (c * 4 ^ (k + 1)) + 1, by omega, by omega, by omega,
      by omega⟩
  refine ⟨X, hXB, ?_⟩
  show D * X < y * ((range X).filter fun t =>
    let n := y.factorial ^ 2 * (t + 1) - 1
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n).card
  obtain hcorrX := hcorr X hXc
  set smooth := (range X).filter fun t =>
    let n := y.factorial ^ 2 * (t + 1) - 1
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n with hsmoothdef
  -- each marginal count is at least a quarter of `X`
  have key : ∀ i ≤ k, X ≤ 4 * ((range X).filter fun t =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n).card :=
    fun i hi => hmarg X hXm i hi
  -- hence the product of the marginal counts dominates `X ^ (k + 1) / 4 ^ (k + 1)`
  have hprod : X ^ (k + 1) ≤ 4 ^ (k + 1) * (∏ i ∈ range (k + 1),
      ((range X).filter fun t =>
        let n := y.factorial ^ 2 * (t + 1) - 1
        ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n).card) := by
    calc X ^ (k + 1) = ∏ i ∈ range (k + 1), X := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ range (k + 1), 4 * ((range X).filter fun t =>
            let n := y.factorial ^ 2 * (t + 1) - 1
            ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n).card :=
          Finset.prod_le_prod' fun i hi =>
            key i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      _ = 4 ^ (k + 1) * (∏ i ∈ range (k + 1),
            ((range X).filter fun t =>
              let n := y.factorial ^ 2 * (t + 1) - 1
              ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n).card) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  -- the correlation input turns the product into a joint lower bound
  have hXk : 0 < X ^ k := pow_pos (by omega) k
  have hjoint : X ≤ 4 ^ (k + 1) * (c * smooth.card) := by
    have h1 : X * X ^ k ≤ 4 ^ (k + 1) * (c * smooth.card) * X ^ k := by
      rw [← Nat.pow_succ']
      calc X ^ (k + 1) ≤ 4 ^ (k + 1) * (∏ i ∈ range (k + 1),
            ((range X).filter fun t =>
              let n := y.factorial ^ 2 * (t + 1) - 1
              ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n).card) := hprod
        _ ≤ 4 ^ (k + 1) * (c * smooth.card * X ^ k) := Nat.mul_le_mul_left _ hcorrX
        _ = 4 ^ (k + 1) * (c * smooth.card) * X ^ k := by ring
    exact Nat.le_of_mul_le_mul_right h1 hXk
  have hpos : 0 < smooth.card := by
    by_contra h0
    have h0' : smooth.card = 0 := by omega
    rw [h0', Nat.mul_zero, Nat.mul_zero] at hjoint
    omega
  -- the chosen `y` beats any `D`
  have hfinal : D * X + 1 ≤ y * smooth.card := by
    have h1 : (D * c * 4 ^ (k + 1) + 1) * smooth.card ≤ y * smooth.card :=
      Nat.mul_le_mul_right _ hyD
    have h2 : D * X ≤ D * (4 ^ (k + 1) * (c * smooth.card)) :=
      Nat.mul_le_mul_left D hjoint
    calc D * X + 1 ≤ D * (4 ^ (k + 1) * (c * smooth.card)) + smooth.card := by omega
      _ = (D * c * 4 ^ (k + 1) + 1) * smooth.card := by ring
      _ ≤ y * smooth.card := h1
  omega

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1_H1_R1
