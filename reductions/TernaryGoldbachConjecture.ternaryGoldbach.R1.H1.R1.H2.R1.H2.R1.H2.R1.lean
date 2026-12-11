import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Flat Lebesgue Pullback & Rational-Center Phase Factorization on Farey Major Arcs (`10 ^ 27 ≤ n`)

Reduces `TernaryGoldbachConjecture.ternaryGoldbach.R1.H1.R1.H2.R1.H2.R1.H2` to:
* `H1`: Unconditional pullback of every Farey major-arc `haarAddCircle` set integral onto the flat
  Lebesgue interval `∫ β in (-δ)..δ` on `ℝ`, plus exact multiplicative factorization of shifted
  Fourier monomials `fourier m (c + β) = fourier m c * fourier m β`,
* `H2`: Minor-arc `L^∞` bound and summed flat interval-integral lower bound `≥ n² / 5000` over
  `β ∈ [-δ, δ]` around reduced rationals `a / q`.
-/

namespace OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Finset MeasureTheory ArithmeticFunction
open scoped BigOperators

private lemma expSum_continuous (n : ℕ) (w : ℕ → ℂ) :
    Continuous (fun x : AddCircle (1 : ℝ) => ∑ a ∈ Finset.Ioc 0 n, w a * fourier (a : ℤ) x) :=
  continuous_finsetSum _ fun a _ => continuous_const.mul (fourier (a : ℤ)).continuous

def H1 : Prop :=
  (∀ (c δ : ℝ), 0 ≤ δ → 2 * δ < 1 → ∀ G : AddCircle (1 : ℝ) → ℂ, Continuous G →
    ∫ x in (((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc (c - δ) (c + δ)), G x ∂AddCircle.haarAddCircle =
      ∫ β in (-δ)..δ, G (((c + β : ℝ) : AddCircle (1 : ℝ)))) ∧
  (∀ (n : ℕ) (w : ℕ → ℂ) (c β : ℝ),
    (∑ a ∈ Finset.Ioc 0 n, w a * fourier (T := (1 : ℝ)) (a : ℤ) (((c + β : ℝ) : AddCircle (1 : ℝ)))) =
      ∑ a ∈ Finset.Ioc 0 n,
        (w a * fourier (T := (1 : ℝ)) (a : ℤ) (c : AddCircle (1 : ℝ))) *
          fourier (T := (1 : ℝ)) (a : ℤ) (β : AddCircle (1 : ℝ)))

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
              ((∑ a ∈ Finset.Ioc 0 n,
                  (u a * fourier (a : ℤ) (((qa.2 : ℝ) / qa.1 : ℝ) : AddCircle (1 : ℝ))) *
                    fourier (a : ℤ) (β : AddCircle (1 : ℝ))) *
               (∑ b ∈ Finset.Ioc 0 n,
                  (v b * fourier (b : ℤ) (((qa.2 : ℝ) / qa.1 : ℝ) : AddCircle (1 : ℝ))) *
                    fourier (b : ℤ) (β : AddCircle (1 : ℝ))) *
               (∑ c ∈ Finset.Ioc 0 n,
                  (z c * fourier (c : ℤ) (((qa.2 : ℝ) / qa.1 : ℝ) : AddCircle (1 : ℝ))) *
                    fourier (c : ℤ) (β : AddCircle (1 : ℝ))))‖

theorem main : H1 → H2 → OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨hpull, hfact⟩ harcs n hn ho
  obtain ⟨Q, δ, u, v, z, hQ, hδ0, hδQ, hu, hv, hz, hminor, hflat⟩ := harcs n hn ho
  have h2δ_lt1 : 2 * δ < 1 := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
      nlinarith
    nlinarith
  set G : AddCircle (1 : ℝ) → ℂ := fun x =>
    (fourier (-(n : ℤ)) x) •
      ((∑ a ∈ Finset.Ioc 0 n, u a * fourier (a : ℤ) x) *
       (∑ b ∈ Finset.Ioc 0 n, v b * fourier (b : ℤ) x) *
       (∑ c ∈ Finset.Ioc 0 n, z c * fourier (c : ℤ) x))
  have hG_cont : Continuous G :=
    (fourier (-(n : ℤ))).continuous.smul
      (((expSum_continuous n u).mul (expSum_continuous n v)).mul (expSum_continuous n z))
  refine ⟨Q, δ, u, v, z, hQ, hδ0, hδQ, hu, hv, hz, hminor, ?_⟩
  have hsum_eq :
      (∑ qa ∈ ((Finset.Icc 1 Q ×ˢ Finset.range Q).filter (fun qa : ℕ × ℕ => qa.2 < qa.1 ∧ Nat.Coprime qa.2 qa.1)),
        ∫ x in (((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc ((qa.2 : ℝ) / qa.1 - δ) ((qa.2 : ℝ) / qa.1 + δ)),
          G x ∂AddCircle.haarAddCircle) =
      ∑ qa ∈ ((Finset.Icc 1 Q ×ˢ Finset.range Q).filter (fun qa : ℕ × ℕ => qa.2 < qa.1 ∧ Nat.Coprime qa.2 qa.1)),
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
                  fourier (c : ℤ) (β : AddCircle (1 : ℝ)))) := by
    refine Finset.sum_congr rfl fun qa _ => ?_
    rw [hpull ((qa.2 : ℝ) / qa.1) δ hδ0 h2δ_lt1 G hG_cont]
    refine intervalIntegral.integral_congr fun β _ => ?_
    dsimp only [G]
    rw [hfact n u ((qa.2 : ℝ) / qa.1) β, hfact n v ((qa.2 : ℝ) / qa.1) β, hfact n z ((qa.2 : ℝ) / qa.1) β]
  change (n : ℝ) ^ 2 / 5000 ≤ ‖∑ qa ∈ _, ∫ x in _, G x ∂AddCircle.haarAddCircle‖
  rw [hsum_eq]
  exact hflat

end OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1_H2_R1
