import Mathlib

/-!
# The four singular points of the special intersection of two quadrics

Jean-Louis Colliot-Thélène, Alena Pirutka, and Federico Scavia,
*Variétés réelles connexes non stablement rationnelles*, singular-locus
calculation in the proof of Lemma 3.5.
https://arxiv.org/abs/2505.21477

The two defining quadrics and the dependence of their gradient rows give
the projective Jacobian criterion on nonzero complex coordinate tuples.
The two alternatives describe the four projective points, normalized
using the third and sixth coordinates, respectively.
-/

namespace OMA.S_arxiv_2505_21477

def Singular (a b c d e f : ℂ) : Prop :=
  a ^ 2 + b ^ 2 + c ^ 2 - c * d = 0 ∧ e ^ 2 + f ^ 2 - b * d = 0 ∧
    ∃ u v : ℂ, (u ≠ 0 ∨ v ≠ 0) ∧
      u * (2 * a) = 0 ∧ u * (2 * b) - v * d = 0 ∧
      u * (2 * c - d) = 0 ∧ u * c + v * b = 0 ∧
      v * (2 * e) = 0 ∧ v * (2 * f) = 0

theorem main : ∀ a b c d e f : ℂ,
    (a, b, c, d, e, f) ≠ (0, 0, 0, 0, 0, 0) →
    (Singular a b c d e f ↔
      (b = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ c ≠ 0 ∧
        (a = Complex.I * c ∨ a = -Complex.I * c)) ∨
      (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ f ≠ 0 ∧
        (e = Complex.I * f ∨ e = -Complex.I * f))) := by
  sorry

end OMA.S_arxiv_2505_21477
