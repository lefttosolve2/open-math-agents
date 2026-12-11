import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Gauss–Ramanujan Reduced-Residue Invariance & AP Main-Term Factorization (`10 ^ 27 ≤ n`)

Reduces `TernaryGoldbachConjecture...H2.R1.H2.R1.H2.R1.H2` to:
* `H1`: Unconditional Gauss–Ramanujan reduced-residue invariance via Euler's totient theorem
  `Nat.ModEq.pow_totient`: for any `q ≥ 1` and `gcd(r₀, q) = 1`,
  `∑_{r ∈ (ℤ/qℤ)^×} e(r r₀ / q) = ∑_{s ∈ (ℤ/qℤ)^×} e(s / q)` (completely independent of `r₀`),
  and exact decomposition of `∑_{r ∈ (ℤ/qℤ)^×} e(r r₀ / q) AP(r, β)` into `(∑_{s ∈ (ℤ/qℤ)^×} e(s / q)) * M(β)`
  plus the AP fluctuation `∑_{r ∈ (ℤ/qℤ)^×} e(r r₀ / q) (AP(r, β) - M(β))`,
* `H2`: Prime-supported minor-arc `L^∞` bound and Ramanujan-factored major-arc lower bound.
-/

namespace OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset MeasureTheory ArithmeticFunction
open scoped BigOperators

def H1 : Prop :=
  ∀ (q r0 : ℕ) (f : ℕ → ℂ) (M : ℂ), 1 ≤ q → Nat.Coprime r0 q →
    (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      fourier (T := (1 : ℝ)) (r : ℤ) (((r0 : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) * f r) =
    (∑ s ∈ (Finset.range q).filter (fun s => Nat.Coprime s q),
      fourier (T := (1 : ℝ)) (s : ℤ) (((1 : ℝ) / q : ℝ) : AddCircle (1 : ℝ))) * M +
    ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      fourier (T := (1 : ℝ)) (r : ℤ) (((r0 : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) * (f r - M)

def H2 : Prop :=
  ∀ n : ℕ, 10 ^ 27 ≤ n → Odd n →
    ∃ (Q : ℕ) (δ : ℝ) (w : ℕ → ℂ) (Mw : ℕ → ℝ → ℂ),
      1 ≤ Q ∧ 0 ≤ δ ∧ 2 * (Q : ℝ) ^ 2 * δ < 1 ∧
      (∀ a, ‖w a‖ ≤ vonMangoldt a) ∧
      (∀ a, (a ≤ Q ∨ ¬ a.Prime) → w a = 0) ∧
      (∀ x : AddCircle (1 : ℝ),
        x ∉ (⋃ qa ∈ ((Icc 1 Q ×ˢ range Q).filter (fun qa : ℕ × ℕ => qa.2 < qa.1 ∧ Nat.Coprime qa.2 qa.1)),
          ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc ((qa.2 : ℝ) / qa.1 - δ) ((qa.2 : ℝ) / qa.1 + δ)) →
        ‖∑ a ∈ Ioc 0 n, w a * fourier (a : ℤ) x‖ ≤ (n : ℝ) / (60000 * Real.log (n : ℝ))) ∧
      (n : ℝ) ^ 2 / 5000 ≤
        ‖∑ qa ∈ ((Icc 1 Q ×ˢ range Q).filter (fun qa : ℕ × ℕ => qa.2 < qa.1 ∧ Nat.Coprime qa.2 qa.1)),
          ∫ β in (-δ)..δ,
            (fourier (-(n : ℤ)) ((((qa.2 : ℝ) / qa.1 + β : ℝ) : AddCircle (1 : ℝ)))) •
              (((∑ s ∈ (range qa.1).filter (fun s => Nat.Coprime s qa.1),
                   fourier (s : ℤ) (((1 : ℝ) / qa.1 : ℝ) : AddCircle (1 : ℝ))) * Mw qa.1 β +
                 ∑ r ∈ (range qa.1).filter (fun r => Nat.Coprime r qa.1),
                   fourier (r : ℤ) (((qa.2 : ℝ) / qa.1 : ℝ) : AddCircle (1 : ℝ)) *
                     ((∑ a ∈ (Ioc 0 n).filter (fun a => a % qa.1 = r),
                         w a * fourier (a : ℤ) (β : AddCircle (1 : ℝ))) - Mw qa.1 β)) ^ 3)‖

theorem main : H1 → H2 → OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hram harcs n hn ho
  obtain ⟨Q, δ, w, Mw, hQ, hδ0, hδQ, hw, hws, hminor, hmajor⟩ := harcs n hn ho
  refine ⟨Q, δ, w, w, w, hQ, hδ0, hδQ, hw, hw, hw, hws, hws, hws, hminor, ?_⟩
  refine hmajor.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun qa hqa => ?_
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hqa
  rcases hqa with ⟨⟨⟨hq_lo, _⟩, _⟩, _, hcop⟩
  refine intervalIntegral.integral_congr fun β _ => ?_
  rw [← hram qa.1 qa.2 (fun r => ∑ a ∈ (Ioc 0 n).filter (fun a => a % qa.1 = r), w a * fourier (a : ℤ) (β : AddCircle (1 : ℝ))) (Mw qa.1 β) hq_lo hcop]
  congr 1
  ring

end OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
