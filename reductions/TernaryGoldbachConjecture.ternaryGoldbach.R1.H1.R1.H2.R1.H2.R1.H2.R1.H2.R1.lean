import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Residue-Class Arithmetic-Progression Decomposition on Farey Major Arcs (`10 ^ 27 ≤ n`)

Reduces `TernaryGoldbachConjecture.ternaryGoldbach.R1.H1.R1.H2.R1.H2.R1.H2` to:
* `H1`: Unconditional residue-class factorization of `∑_{a=1}^n (w(a) e(a r₀ / q)) e(a β)` into
  `∑_{res < q} e(res · r₀ / q) · ∑_{a ≤ n, a ≡ res (mod q)} w(a) e(a β)` for all `q ≥ 1`,
* `H2`: Minor-arc `L^∞` bound and Siegel–Walfisz / Gauss-sum major-arc lower bound `≥ n² / 5000`
  in residue-factored form.
-/

namespace OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset MeasureTheory ArithmeticFunction
open scoped BigOperators

def H1 : Prop :=
  ∀ (q r0 n : ℕ) (w : ℕ → ℂ) (β : ℝ), 1 ≤ q →
    (∑ a ∈ Finset.Ioc 0 n,
      (w a * fourier (T := (1 : ℝ)) (a : ℤ) (((r0 : ℝ) / q : ℝ) : AddCircle (1 : ℝ))) *
        fourier (T := (1 : ℝ)) (a : ℤ) (β : AddCircle (1 : ℝ))) =
    ∑ res ∈ Finset.range q,
      fourier (T := (1 : ℝ)) (res : ℤ) (((r0 : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) *
        (∑ a ∈ (Finset.Ioc 0 n).filter (fun a => a % q = res),
          w a * fourier (T := (1 : ℝ)) (a : ℤ) (β : AddCircle (1 : ℝ)))

def H2 : Prop :=
  ∀ n : ℕ, 10 ^ 27 ≤ n → Odd n →
    ∃ (Q : ℕ) (δ : ℝ) (u v z : ℕ → ℂ),
      1 ≤ Q ∧ 0 ≤ δ ∧ 2 * (Q : ℝ) ^ 2 * δ < 1 ∧
      (∀ a, ‖u a‖ ≤ vonMangoldt a) ∧
      (∀ b, ‖v b‖ ≤ vonMangoldt b) ∧
      (∀ c, ‖z c‖ ≤ vonMangoldt c) ∧
      (∀ x : AddCircle (1 : ℝ),
        x ∉ (⋃ qa ∈ ((Finset.Icc 1 Q ×ˢ Finset.range Q).filter (fun qa : ℕ × ℕ => qa.2 < qa.1 ∧ Nat.Coprime qa.2 qa.1)),
          ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc ((qa.2 : ℝ) / qa.1 - δ) ((qa.2 : ℝ) / qa.1 + δ)) →
        ‖∑ a ∈ Finset.Ioc 0 n, u a * fourier (a : ℤ) x‖ ≤ (n : ℝ) / (60000 * Real.log (n : ℝ))) ∧
      (n : ℝ) ^ 2 / 5000 ≤
        ‖∑ qa ∈ ((Finset.Icc 1 Q ×ˢ Finset.range Q).filter (fun qa : ℕ × ℕ => qa.2 < qa.1 ∧ Nat.Coprime qa.2 qa.1)),
          ∫ β in (-δ)..δ,
            (fourier (-(n : ℤ)) ((((qa.2 : ℝ) / qa.1 + β : ℝ) : AddCircle (1 : ℝ)))) •
              ((∑ r1 ∈ Finset.range qa.1,
                  fourier (r1 : ℤ) (((qa.2 : ℝ) / qa.1 : ℝ) : AddCircle (1 : ℝ)) *
                    (∑ a ∈ (Finset.Ioc 0 n).filter (fun a => a % qa.1 = r1),
                      u a * fourier (a : ℤ) (β : AddCircle (1 : ℝ)))) *
               (∑ r2 ∈ Finset.range qa.1,
                  fourier (r2 : ℤ) (((qa.2 : ℝ) / qa.1 : ℝ) : AddCircle (1 : ℝ)) *
                    (∑ b ∈ (Finset.Ioc 0 n).filter (fun b => b % qa.1 = r2),
                      v b * fourier (b : ℤ) (β : AddCircle (1 : ℝ)))) *
               (∑ r3 ∈ Finset.range qa.1,
                  fourier (r3 : ℤ) (((qa.2 : ℝ) / qa.1 : ℝ) : AddCircle (1 : ℝ)) *
                    (∑ c ∈ (Finset.Ioc 0 n).filter (fun c => c % qa.1 = r3),
                      z c * fourier (c : ℤ) (β : AddCircle (1 : ℝ)))))‖

theorem main : H1 → H2 → OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hres harcs n hn ho
  obtain ⟨Q, δ, u, v, z, hQ, hδ0, hδQ, hu, hv, hz, hminor, hmajor⟩ := harcs n hn ho
  refine ⟨Q, δ, u, v, z, hQ, hδ0, hδQ, hu, hv, hz, hminor, ?_⟩
  have hsum_eq :
      (∑ qa ∈ ((Finset.Icc 1 Q ×ˢ Finset.range Q).filter (fun qa : ℕ × ℕ => qa.2 < qa.1 ∧ Nat.Coprime qa.2 qa.1)),
        ∫ β in (-δ)..δ,
          (fourier (-(n : ℤ)) ((((qa.2 : ℝ) / qa.1 + β : ℝ) : AddCircle (1 : ℝ)))) •
            ((∑ a ∈ Finset.Ioc 0 n,
                (u a * fourier (a : ℤ) (((qa.2 : ℝ) / qa.1 : ℝ) : AddCircle (1 : ℝ))) *
                  fourier (a : ℤ) (β : AddCircle (1 : ℝ))) *
             (∑ b ∈ Finset.Ioc 0 n,
                (v b * fourier (b : ℤ) (((qa.2 : ℝ) / qa.1 : ℝ) : AddCircle (1 : ℝ))) *
                  fourier (b : ℤ) (β : AddCircle (1 : ℝ))) *
             (∑ c ∈ Finset.Ioc 0 n,
                (z c * fourier (c : ℤ) (((qa.2 : ℝ) / qa.1 : ℝ) : AddCircle (1 : ℝ))) *
                  fourier (c : ℤ) (β : AddCircle (1 : ℝ))))) =
      ∑ qa ∈ ((Finset.Icc 1 Q ×ˢ Finset.range Q).filter (fun qa : ℕ × ℕ => qa.2 < qa.1 ∧ Nat.Coprime qa.2 qa.1)),
        ∫ β in (-δ)..δ,
          (fourier (-(n : ℤ)) ((((qa.2 : ℝ) / qa.1 + β : ℝ) : AddCircle (1 : ℝ)))) •
            ((∑ r1 ∈ Finset.range qa.1,
                fourier (r1 : ℤ) (((qa.2 : ℝ) / qa.1 : ℝ) : AddCircle (1 : ℝ)) *
                  (∑ a ∈ (Finset.Ioc 0 n).filter (fun a => a % qa.1 = r1),
                    u a * fourier (a : ℤ) (β : AddCircle (1 : ℝ)))) *
             (∑ r2 ∈ Finset.range qa.1,
                fourier (r2 : ℤ) (((qa.2 : ℝ) / qa.1 : ℝ) : AddCircle (1 : ℝ)) *
                  (∑ b ∈ (Finset.Ioc 0 n).filter (fun b => b % qa.1 = r2),
                    v b * fourier (b : ℤ) (β : AddCircle (1 : ℝ)))) *
             (∑ r3 ∈ Finset.range qa.1,
                fourier (r3 : ℤ) (((qa.2 : ℝ) / qa.1 : ℝ) : AddCircle (1 : ℝ)) *
                  (∑ c ∈ (Finset.Ioc 0 n).filter (fun c => c % qa.1 = r3),
                    z c * fourier (c : ℤ) (β : AddCircle (1 : ℝ))))) := by
    refine Finset.sum_congr rfl fun qa hqa => ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hqa
    have hq1 : 1 ≤ qa.1 := hqa.1.1.1
    refine intervalIntegral.integral_congr fun β _ => ?_
    rw [hres qa.1 qa.2 n u β hq1, hres qa.1 qa.2 n v β hq1, hres qa.1 qa.2 n z β hq1]
  rw [hsum_eq]
  exact hmajor

end OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
