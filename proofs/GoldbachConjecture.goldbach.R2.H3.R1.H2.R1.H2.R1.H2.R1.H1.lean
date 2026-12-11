import OMAReductions.R_GoldbachConjecture_goldbach_R2_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `GoldbachConjecture.goldbach.R2.H3.R1.H2.R1.H2.R1.H2.R1.H1` (`0 sorryAx`)

Proves the exact AP centering and `φ(q * r) = (q - 1) φ(r)` factorization identity.
-/

namespace AuxParityDispersionSplit

open Finset ArithmeticFunction
open scoped BigOperators

end AuxParityDispersionSplit

open Finset ArithmeticFunction in
open scoped BigOperators in
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn he
  set D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  set X := (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n)
  set Q := (Finset.Icc 3 D).filter (fun q => Nat.Prime q ∧ ¬ q ∣ n)
  set T : ℝ := ∑ x ∈ X, Real.log (x : ℝ)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  simp only [Q, Finset.mem_filter, Finset.mem_Icc] at hq
  rcases hq with ⟨⟨hq3, _⟩, hqp, _⟩
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith
  set Rq := (Finset.Icc (D / q + 1) (n / q)).filter
    (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n)
  rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  simp only [Rq, Finset.mem_filter, Finset.mem_Icc] at hr
  have hcop_qr : Nat.Coprime q r := hr.2.2.1
  have hr1 : 0 < r := Nat.pos_of_ne_zero hr.2.1.ne_zero
  have hphir_pos : (0 : ℝ) < (Nat.totient r : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hr1
  have htot_qr : (Nat.totient (q * r) : ℝ) = ((q : ℝ) - 1) * (Nat.totient r : ℝ) := by
    rw [Nat.totient_mul hcop_qr, Nat.totient_prime hqp, Nat.cast_mul, Nat.cast_sub hqp.one_le,
      Nat.cast_one]
  have hf :
      (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ q * r ∣ n - x) =
      X.filter (fun x => q * r ∣ n - x) := by
    ext x; simp only [X, Finset.mem_filter]; tauto
  rw [hf, htot_qr]
  field_simp [hqm1_pos.ne', hphir_pos.ne']
  ring
