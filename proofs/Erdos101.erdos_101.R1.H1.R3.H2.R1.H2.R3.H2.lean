import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R3
-- Credit: @alecsadl3r-eng

open EuclideanGeometry
open scoped Classical

namespace W3Aux

lemma eval_aeval_line (p₀ v : Fin 2 → ℝ) (t : ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    Polynomial.eval t (MvPolynomial.aeval
      (fun i => Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X) F) =
      MvPolynomial.eval (fun i => p₀ i + t * v i) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, hp, MvPolynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    ring

theorem bezout_line (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) (hF : F.totalDegree ≤ d)
    (p₀ v : Fin 2 → ℝ) (t₀ : ℝ) (h0 : MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0)
    (R : Finset ℝ) :
    (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d := by
  have hG0 : MvPolynomial.aeval
      (fun i => Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X) F ≠ 0 := by
    intro h
    apply h0
    rw [← eval_aeval_line, h, Polynomial.eval_zero]
  have hdeg := MvPolynomial.aeval_natDegree_le F hF
    (fun i => Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X) (n := 1)
    (by intro i; rw [add_comm]; exact Polynomial.natDegree_linear_le)
  have hsub : R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0) ⊆
      (MvPolynomial.aeval
        (fun i => Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X) F).roots.toFinset := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hG0, Polynomial.IsRoot.def, eval_aeval_line]
    exact ht.2
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Multiset.toFinset_card_le _
    _ ≤ _ := Polynomial.card_roots' _
    _ ≤ d := by simpa using hdeg

end W3Aux

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R3.H2 := by
  intro d F hF p₀ v t₀ h0 R
  exact W3Aux.bezout_line d F hF (fun i => p₀ i) (fun i => v i) t₀ h0 R
