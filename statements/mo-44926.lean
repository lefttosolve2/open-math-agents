import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Mul

/-!
# The difficulty of generating a complex Hadamard matrix

Source: https://mathoverflow.net/questions/44926

For `n > 5`, does there exist a `d × n` complex matrix `F` with `d < n` whose entries all have
modulus `1`, whose rows are pairwise orthogonal (`F * Fᴴ = n • I`), and for which there is no
unimodular vector `x ∈ ℂⁿ` (every coordinate of modulus `1`) orthogonal to all rows of `F`
(`F xᴴ = 0`)?

Note: the source text writes `FF⁺ = dI` in the first bullet, which is a typo for `FF⁺ = nI` since
the diagonal entries of `FF⁺` are `∑ j, |f_{ij}|² = n`. The intended meaning is confirmed by the
equivalent greedy-algorithm formulation at the end of the post (a set `S` of pairwise orthogonal
unimodular vectors in `ℂⁿ` with `|S| < n` that cannot be extended by another unimodular vector).
-/

namespace OMA.S_mo_44926

/-- A vector `x ∈ ℂⁿ` is unit (unimodular) in the sense of the problem if `|x_j| = 1` for all `j`. -/
def IsUnimodularVec {n : ℕ} (x : Fin n → ℂ) : Prop :=
  ∀ j : Fin n, ‖x j‖ = 1

/-- A `d × n` complex matrix `F` has unimodular entries and pairwise orthogonal rows (`F * Fᴴ = n • I`),
and admits no unimodular vector `x ∈ ℂⁿ` satisfying `F xᴴ = 0`. -/
def IsMaximalPartialHadamard {d n : ℕ} (F : Matrix (Fin d) (Fin n) ℂ) : Prop :=
  F * F.conjTranspose = (n : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧
  (∀ i j, ‖F i j‖ = 1) ∧
  ¬ ∃ x : Fin n → ℂ, IsUnimodularVec x ∧ F.mulVec (star x) = 0

/-- For every `n > 5`, there exist `d < n` and a `d × n` complex matrix `F` with unimodular
entries and `F * Fᴴ = n • I` such that no unimodular vector `x ∈ ℂⁿ` satisfies `F xᴴ = 0`. -/
theorem main :
    ∀ n : ℕ, 5 < n →
      ∃ d : ℕ, d < n ∧ ∃ F : Matrix (Fin d) (Fin n) ℂ, IsMaximalPartialHadamard F := by
  sorry

end OMA.S_mo_44926
