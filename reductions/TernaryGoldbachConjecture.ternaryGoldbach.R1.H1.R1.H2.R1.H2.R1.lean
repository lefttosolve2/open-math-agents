import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1
import Mathlib

/-!
# Farey Major-Arc Decomposition on `AddCircle (1 : ℝ)` for Large Ternary Goldbach (`10 ^ 27 ≤ n`)

Decomposes `TernaryGoldbachConjecture.ternaryGoldbach.R1.H1.R1.H2.R1.H2` into:
* `H1`: Unconditional Farey major-arc measurability and exact integral additivity on `AddCircle (1 : ℝ)`
  whenever `2 * (Q : ℝ) ^ 2 * δ < 1`,
* `H2`: Vinogradov–Vaughan minor-arc supremum bound outside the Farey major-arc union and
  Siegel–Walfisz summed Farey major-arc lower bound `≥ n² / 5000`.
-/

namespace OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1

open Finset MeasureTheory ArithmeticFunction
open scoped BigOperators

private lemma expSum_continuous (n : ℕ) (w : ℕ → ℂ) :
    Continuous (fun x : AddCircle (1 : ℝ) => ∑ a ∈ Ioc 0 n, w a * fourier (a : ℤ) x) :=
  continuous_finsetSum _ fun a _ => continuous_const.mul (fourier (a : ℤ)).continuous

def H1 : Prop :=
  ∀ (Q : ℕ) (δ : ℝ), 1 ≤ Q → 0 ≤ δ → 2 * (Q : ℝ) ^ 2 * δ < 1 →
    MeasurableSet
      (⋃ qa ∈ ((Icc 1 Q ×ˢ range Q).filter (fun qa : ℕ × ℕ => qa.2 < qa.1 ∧ Nat.Coprime qa.2 qa.1)),
        ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc ((qa.2 : ℝ) / qa.1 - δ) ((qa.2 : ℝ) / qa.1 + δ)) ∧
    ∀ G : AddCircle (1 : ℝ) → ℂ, Continuous G →
      ∫ x in (⋃ qa ∈ ((Icc 1 Q ×ˢ range Q).filter (fun qa : ℕ × ℕ => qa.2 < qa.1 ∧ Nat.Coprime qa.2 qa.1)),
          ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc ((qa.2 : ℝ) / qa.1 - δ) ((qa.2 : ℝ) / qa.1 + δ)),
        G x ∂AddCircle.haarAddCircle =
      ∑ qa ∈ ((Icc 1 Q ×ˢ range Q).filter (fun qa : ℕ × ℕ => qa.2 < qa.1 ∧ Nat.Coprime qa.2 qa.1)),
        ∫ x in (((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc ((qa.2 : ℝ) / qa.1 - δ) ((qa.2 : ℝ) / qa.1 + δ)),
          G x ∂AddCircle.haarAddCircle

def H2 : Prop :=
  ∀ n : ℕ, 10 ^ 27 ≤ n → Odd n →
    ∃ (Q : ℕ) (δ : ℝ) (u v z : ℕ → ℂ),
      1 ≤ Q ∧ 0 ≤ δ ∧ 2 * (Q : ℝ) ^ 2 * δ < 1 ∧
      (∀ a, ‖u a‖ ≤ vonMangoldt a) ∧
      (∀ b, ‖v b‖ ≤ vonMangoldt b) ∧
      (∀ c, ‖z c‖ ≤ vonMangoldt c) ∧
      (∀ x : AddCircle (1 : ℝ),
        x ∉ (⋃ qa ∈ ((Icc 1 Q ×ˢ range Q).filter (fun qa : ℕ × ℕ => qa.2 < qa.1 ∧ Nat.Coprime qa.2 qa.1)),
          ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc ((qa.2 : ℝ) / qa.1 - δ) ((qa.2 : ℝ) / qa.1 + δ)) →
        ‖∑ a ∈ Ioc 0 n, u a * fourier (a : ℤ) x‖ ≤ (n : ℝ) / (60000 * Real.log (n : ℝ))) ∧
      (n : ℝ) ^ 2 / 5000 ≤
        ‖∑ qa ∈ ((Icc 1 Q ×ˢ range Q).filter (fun qa : ℕ × ℕ => qa.2 < qa.1 ∧ Nat.Coprime qa.2 qa.1)),
          ∫ x in (((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc ((qa.2 : ℝ) / qa.1 - δ) ((qa.2 : ℝ) / qa.1 + δ)),
            (fourier (-(n : ℤ)) x) •
              ((∑ a ∈ Ioc 0 n, u a * fourier (a : ℤ) x) *
               (∑ b ∈ Ioc 0 n, v b * fourier (b : ℤ) x) *
               (∑ c ∈ Ioc 0 n, z c * fourier (c : ℤ) x)) ∂AddCircle.haarAddCircle‖

theorem main : H1 → H2 → OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1.H2 := by
  intro hfarey harcs n hn ho
  obtain ⟨Q, δ, u, v, z, hQ, hδ0, hδQ, hu, hv, hz, hminor, hmajor_sum⟩ := harcs n hn ho
  obtain ⟨hmeas, hsum_eq⟩ := hfarey Q δ hQ hδ0 hδQ
  set M := ⋃ qa ∈ ((Icc 1 Q ×ˢ range Q).filter (fun qa : ℕ × ℕ => qa.2 < qa.1 ∧ Nat.Coprime qa.2 qa.1)),
    ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc ((qa.2 : ℝ) / qa.1 - δ) ((qa.2 : ℝ) / qa.1 + δ)
  set G : AddCircle (1 : ℝ) → ℂ := fun x =>
    (fourier (-(n : ℤ)) x) •
      ((∑ a ∈ Ioc 0 n, u a * fourier (a : ℤ) x) *
       (∑ b ∈ Ioc 0 n, v b * fourier (b : ℤ) x) *
       (∑ c ∈ Ioc 0 n, z c * fourier (c : ℤ) x))
  have hG_cont : Continuous G :=
    (fourier (-(n : ℤ))).continuous.smul
      (((expSum_continuous n u).mul (expSum_continuous n v)).mul (expSum_continuous n z))
  refine ⟨u, v, z, M, hmeas, hu, hv, hz, hminor, ?_⟩
  rw [hsum_eq G hG_cont]
  exact hmajor_sum

end OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1
