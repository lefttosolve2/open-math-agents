import OMAReductions.R_GoldbachConjecture_goldbach_R2_H3_R1
import Mathlib

/-!
# Möbius-Inversion Annihilation of Large Prime Factors `q > D` in the Parity Barrier (`R2.H3.R1.H2`)

Reduces `GoldbachConjecture.goldbach.R2.H3.R1.H2` (`50,000 < n`, `Even n`) to:
* `H1`: Unconditional Möbius-inversion theorem (`moebius_mul_coe_zeta`) proving for ALL `m ≥ 1`:
  every prime factor `q > D` in `∑_{d ∣ m, D < d, Squarefree d} ∑_{q ∈ d.primeFactors} μ(d / q) log q`
  annihilates identically (`= 0`) whenever `¬ IsPrimePow m`, and equals `+ log(m.minFac)` when
  `IsPrimePow m ∧ D < m.minFac`,
* `H2`: Short-prime (`q ≤ D` ONLY!) Buchstab sum balanced against explicit Goldbach prime pairs
  `n - x = q > D`:
  `- (∑_{x} log x * ∑_{d ∣ n - x, D < d, Squarefree d} ∑_{q ∈ d.primeFactors, q ≤ D} μ(d / q) log q)
   - (∑_{x : (n - x).Prime ∧ D < n - x} log x * log(n - x)) ≤ n / 2`.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H3_R1_H2_R1

open Finset ArithmeticFunction
open scoped BigOperators

def H1 : Prop :=
  ∀ (m D : ℕ), 1 ≤ m →
    (∑ d ∈ m.divisors.filter (fun d => D < d ∧ Squarefree d),
      ∑ q ∈ d.primeFactors, (moebius (d / q) : ℝ) * Real.log (q : ℝ)) =
    (∑ d ∈ m.divisors.filter (fun d => D < d ∧ Squarefree d),
      ∑ q ∈ d.primeFactors.filter (fun q => q ≤ D), (moebius (d / q) : ℝ) * Real.log (q : ℝ)) +
    if IsPrimePow m ∧ D < m.minFac then Real.log (m.minFac : ℝ) else 0

def H2 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    - (∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n),
        Real.log (x : ℝ) *
          ∑ d ∈ (n - x).divisors.filter
              (fun d => Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) < d ∧ Squarefree d),
            ∑ q ∈ d.primeFactors.filter (fun q => q ≤ Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))),
              (moebius (d / q) : ℝ) * Real.log (q : ℝ)) -
      (∑ x ∈ (Finset.Icc 1 (n - 2)).filter
          (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ Nat.Prime (n - x) ∧
            Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) < n - x),
        Real.log (x : ℝ) * Real.log ((n - x : ℕ) : ℝ)) ≤
      (1 : ℝ) / 2 * n

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H3_R1.H2 := by
  intro hmoeb hshort n hn he
  set D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  set X := (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n)
  have hrew :
      (∑ x ∈ X, Real.log (x : ℝ) *
        ∑ d ∈ (n - x).divisors.filter (fun d => D < d ∧ Squarefree d),
          ∑ q ∈ d.primeFactors, (moebius (d / q) : ℝ) * Real.log (q : ℝ)) =
      (∑ x ∈ X, Real.log (x : ℝ) *
        ∑ d ∈ (n - x).divisors.filter (fun d => D < d ∧ Squarefree d),
          ∑ q ∈ d.primeFactors.filter (fun q => q ≤ D), (moebius (d / q) : ℝ) * Real.log (q : ℝ)) +
      ∑ x ∈ X, Real.log (x : ℝ) *
        (if IsPrimePow (n - x) ∧ D < (n - x).minFac then Real.log (((n - x).minFac : ℕ) : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [X, Finset.mem_filter, Finset.mem_Icc] at hx
    rw [hmoeb (n - x) D (by omega), mul_add]
  change - (∑ x ∈ X, _) ≤ _
  rw [hrew]
  have hpr_le :
      (∑ x ∈ (Finset.Icc 1 (n - 2)).filter
          (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ Nat.Prime (n - x) ∧ D < n - x),
        Real.log (x : ℝ) * Real.log ((n - x : ℕ) : ℝ)) ≤
      ∑ x ∈ X, Real.log (x : ℝ) *
        (if IsPrimePow (n - x) ∧ D < (n - x).minFac then Real.log (((n - x).minFac : ℕ) : ℝ) else 0) := by
    have hf : (Finset.Icc 1 (n - 2)).filter
        (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ Nat.Prime (n - x) ∧ D < n - x) =
        X.filter (fun x => Nat.Prime (n - x) ∧ D < n - x) := by
      ext x; simp only [X, Finset.mem_filter]; tauto
    rw [hf, Finset.sum_filter (s := X)]
    refine Finset.sum_le_sum fun x hx => ?_
    simp only [X, Finset.mem_filter, Finset.mem_Icc] at hx
    have hlx : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
    split_ifs with h1 h2
    · rw [h1.1.minFac_eq]
    · exfalso
      exact h2 ⟨h1.1.isPrimePow, by rw [h1.1.minFac_eq]; exact h1.2⟩
    · exact mul_nonneg hlx (Real.log_natCast_nonneg _)
    · simp
  have hs := hshort n hn he
  linarith

end OMA.R_GoldbachConjecture_goldbach_R2_H3_R1_H2_R1
