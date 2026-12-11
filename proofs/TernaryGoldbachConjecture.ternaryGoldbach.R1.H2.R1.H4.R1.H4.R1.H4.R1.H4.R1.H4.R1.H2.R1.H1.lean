import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `TernaryGoldbachConjecture...H4.R1.H2.R1.H1` (`0 sorryAx`)

Proves exact Fourier orthogonality on `AddCircle (1 : ℝ)` for the binary von Mangoldt convolution:
`fourierCoeff (fun x => S_Λ(x) * S_Λ(x)) n = ∑_{a=1}^n Λ(a) Λ(n - a)`.
-/

namespace AuxBinaryCircleFourier

open Finset MeasureTheory ArithmeticFunction
open scoped BigOperators

private lemma coeff_n_sum {ι : Type*} (s : Finset ι) (k : ι → ℤ) (c : ι → ℂ) (m : ℤ) :
    fourierCoeff (T := 1) (fun x => ∑ j ∈ s, c j * fourier (k j) x) m =
      ∑ j ∈ s, if k j = m then c j else 0 := by
  classical
  let f (j : ι) (x : AddCircle (1 : ℝ)) := c j * fourier (k j) x
  have intl (j : ι) : Integrable (f j) AddCircle.haarAddCircle :=
    (continuous_const.mul (fourier (k j)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := congrFun (fourierCoeff.sum s f (fun j _ => intl j)) m
  change fourierCoeff (T := 1) (fun x => ∑ j ∈ s, f j x) m = _
  rw [show (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, f j by ext x; simp]
  rw [h, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [f]
  rw [fourierCoeff.const_mul, fourierCoeff_fourier]
  by_cases he : k j = m <;> simp [he]

end AuxBinaryCircleFourier

open Finset MeasureTheory ArithmeticFunction AuxBinaryCircleFourier in
open scoped BigOperators in
theorem OMA.solution : OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro n
  have hexp : (fun x : AddCircle (1 : ℝ) =>
      (∑ a ∈ Finset.Ioc 0 n, (vonMangoldt a : ℂ) * fourier (a : ℤ) x) *
      (∑ b ∈ Finset.Ioc 0 n, (vonMangoldt b : ℂ) * fourier (b : ℤ) x)) =
      (fun x : AddCircle (1 : ℝ) =>
        ∑ p ∈ Finset.Ioc 0 n ×ˢ Finset.Ioc 0 n,
          ((vonMangoldt p.1 * vonMangoldt p.2 : ℝ) : ℂ) * fourier ((p.1 : ℤ) + (p.2 : ℤ)) x) := by
    ext x
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [fourier_add]
    push_cast
    ring
  rw [hexp, coeff_n_sum, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_Ioc] at ha
  by_cases han : a = n
  · subst han
    simp only [tsub_self, ArithmeticFunction.map_zero, Complex.ofReal_zero, mul_zero]
    symm
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_Ioc] at hb
    have hne : (a : ℤ) + (b : ℤ) ≠ (a : ℤ) := by omega
    simp [hne]
  · have hsub_mem : n - a ∈ Finset.Ioc 0 n := by
      rw [Finset.mem_Ioc]
      omega
    symm
    rw [Finset.sum_eq_single (n - a)]
    · have heq : (a : ℤ) + ((n - a : ℕ) : ℤ) = (n : ℤ) := by omega
      simp [heq]
    · intro b _ hne_b
      have hne : (a : ℤ) + (b : ℤ) ≠ (n : ℤ) := by omega
      simp [hne]
    · intro hnot
      exact absurd hsub_mem hnot
