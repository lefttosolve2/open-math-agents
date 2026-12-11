import Mathlib

/-!
# Recurrence for the even trace moments of the Gaussian orthogonal ensemble

Sources: https://mathoverflow.net/questions/403309 and
https://doi.org/10.1214/08-AIHP184, Ledoux (2009), Theorem 2.
Credit: @mcnutt1414

The entries on and above the diagonal are independent centered real Gaussians,
with variance two on the diagonal and one off it. Reflect these entries to
obtain a symmetric matrix. The moment is the unnormalized expected trace of
its (2p)-th power. The displayed initial values fix the normalization.
-/

namespace OMA.S_mo_403309

open MeasureTheory ProbabilityTheory

abbrev UpperTriangle (N : ℕ) := {ij : Fin N × Fin N // ij.1 ≤ ij.2}

noncomputable def upperLaw (N : ℕ) : Measure (UpperTriangle N → ℝ) :=
  Measure.pi (fun ij : UpperTriangle N =>
    gaussianReal 0 (if ij.val.1 = ij.val.2 then 2 else 1))

def symmetricMatrix {N : ℕ} (z : UpperTriangle N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => z ⟨(min i j, max i j), (min_le_left i j).trans (le_max_left i j)⟩

def tracePower {N : ℕ} (p : ℕ) (z : UpperTriangle N → ℝ) : ℝ :=
  Matrix.trace (symmetricMatrix z ^ (2 * p))

noncomputable def moment (N p : ℕ) : ℝ :=
  ∫ z, tracePower p z ∂(upperLaw N)

theorem main : ∀ N : ℕ, 1 ≤ N →
    let n : ℝ := N
    (∀ p : ℕ, Integrable (tracePower p) (upperLaw N)) ∧
    moment N 0 = n ∧
    moment N 1 = n ^ 2 + n ∧
    moment N 2 = 2 * n ^ 3 + 5 * n ^ 2 + 5 * n ∧
    moment N 3 = 5 * n ^ 4 + 22 * n ^ 3 + 52 * n ^ 2 + 41 * n ∧
    ∀ p : ℕ, 4 ≤ p →
      let k : ℝ := p
      (k + 1) * moment N p =
        (4 * k - 1) * (2 * n - 1) * moment N (p - 1) +
        (2 * k - 3) * (10 * k ^ 2 - 9 * k - 8 * n ^ 2 + 8 * n) * moment N (p - 2) -
        5 * (2 * k - 3) * (2 * k - 4) * (2 * k - 5) * (2 * n - 1) * moment N (p - 3) -
        2 * (2 * k - 3) * (2 * k - 4) * (2 * k - 5) * (2 * k - 6) * (2 * k - 7) *
          moment N (p - 4) := by
  sorry

end OMA.S_mo_403309
