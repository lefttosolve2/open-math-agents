import Mathlib

/-!
# Smallest degree of approximating polynomial

Source: https://mathoverflow.net/questions/204138
Credit: @jaredwilder

READING CHOICES:
- The Boolean cube is the finite type of vectors Fin n → Fin 2.
- A real polynomial in n coordinates is represented by MvPolynomial (Fin n) ℝ.
- S0 and S1 are disjoint sets whose union is the full Boolean cube.
- Each direction is universally quantified over the corresponding input polynomial.
- Both endpoint inequalities are inclusive, as in the source question.
- The forward degree bound is constructive: degree at most 2d for any
  positive-error witness d satisfying ε^(2d) < 1 - 1/M.
- The reverse direction establishes the constant upper bound degree ≤ 2.
- The first direction assumes f is nonconstant on S1, per the asker comment.
- The question asks what degree suffices; we prove explicit sufficient degrees,
  without falsely asserting that the conjectured rough estimates are exact.
-/

namespace OMA.S_mo_204138

noncomputable def M (ε : ℝ) : ℝ := ((1 + ε) / (3 * ε - 1)) ^ 2


noncomputable def evalVertex {n : ℕ}
    (f : MvPolynomial (Fin n) ℝ) (v : Fin n → Fin 2) : ℝ :=
  MvPolynomial.eval (fun i => ((v i).val : ℝ)) f


theorem main :
    ∀ ε : ℝ, (1 / 2 : ℝ) ≤ ε → ε < 1 →
    (∀ (n : ℕ) (S0 S1 : Set (Fin n → Fin 2))
       (f : MvPolynomial (Fin n) ℝ),
      S0 ∪ S1 = Set.univ → S0 ∩ S1 = ∅ →
      (∀ v ∈ S0, evalVertex f v = 0) →
      (∀ v ∈ S1,
        1 - ε ≤ evalVertex f v ∧ evalVertex f v ≤ 1 + ε) →
      (∃ v ∈ S1, ∃ w ∈ S1, evalVertex f v ≠ evalVertex f w) →
      ∃ (d : ℕ) (h : Polynomial ℝ),
        ε ^ (2 * d) < 1 - 1 / M ε ∧
        h.natDegree ≤ 2 * d ∧ h.eval 0 = 0 ∧
        (∀ v ∈ S0, h.eval (evalVertex f v) = 0) ∧
        (∀ v ∈ S1, 1 ≤ h.eval (evalVertex f v) ∧
          h.eval (evalVertex f v) ≤ M ε)) ∧
    (∀ (n : ℕ) (S0 S1 : Set (Fin n → Fin 2))
       (f : MvPolynomial (Fin n) ℝ),
      S0 ∪ S1 = Set.univ → S0 ∩ S1 = ∅ →
      (∀ v ∈ S0, evalVertex f v = 0) →
      (∀ v ∈ S1, 1 ≤ evalVertex f v ∧ evalVertex f v ≤ M ε) →
      ∃ h : Polynomial ℝ,
        h.natDegree ≤ 2 ∧ h.eval 0 = 0 ∧
        (∀ v ∈ S0, h.eval (evalVertex f v) = 0) ∧
        (∀ v ∈ S1, 1 - ε ≤ h.eval (evalVertex f v) ∧
          h.eval (evalVertex f v) ≤ 1 + ε)) := by
  sorry

end OMA.S_mo_204138
