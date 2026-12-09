import Mathlib

/-!
# Bound on difference of logarithms of unitary matrices

Source: https://mathoverflow.net/questions/335027 (Bailey)
Credit: @MattGaiser

The asker clarifies in the comments that the branch may be chosen for each pair and asks
for one constant, independent of the dimension, valid for sufficiently small epsilon.
A branch logarithm is specified by its action on every eigenvector: its eigenvalue is
`i` times the unique argument in (t, t + 2π). Unitary matrices have an orthonormal
eigenbasis, so this specifies exactly the usual matrix logarithm. The same t is used for both matrices. The strict interval excludes branch-cut eigenvalues, as required
for a holomorphic branch. The matrix norm is the Euclidean operator norm.
-/

namespace OMA.S_mo_335027

open scoped Matrix.Norms.L2Operator

noncomputable def IsBranchLog {n : ℕ} (t : ℝ)
    (U L : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ a : ℂ → ℝ, ∀ (z : ℂ) (x : Fin n → ℂ),
    x ≠ 0 → U.mulVec x = z • x →
      t < a z ∧ a z < t + 2 * Real.pi ∧
      Complex.exp ((a z : ℂ) * Complex.I) = z ∧
      L.mulVec x = ((a z : ℂ) * Complex.I) • x

theorem main :
    ∃ C : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ (n : ℕ) (U V : Matrix (Fin n) (Fin n) ℂ),
        U ∈ Matrix.unitaryGroup (Fin n) ℂ → V ∈ Matrix.unitaryGroup (Fin n) ℂ →
        ‖U - V‖ < ε →
        ∃ (t : ℝ) (LU LV : Matrix (Fin n) (Fin n) ℂ),
          IsBranchLog t U LU ∧ IsBranchLog t V LV ∧ ‖LU - LV‖ < C * ε := by
  sorry

end OMA.S_mo_335027
