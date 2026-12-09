import Mathlib

/-!
# The iterated logarithms of tetrated coprimality eigenvalues need not converge to Möbius values

Source: https://mathoverflow.net/questions/345963.

A counterexample to the conjectured limit uses `N=2` and `s=-1`, so
`Re (1 / n^s) = n`. The signed iterated logarithm of *every* eigenvalue
is bounded away from the target value for `n=1`, which is `μ(1)=1`.
Hence no choice of ordering of the eigenvalues can yield the conjecture.
-/
namespace OMA.S_mo_345963
open scoped Topology

noncomputable def tower : ℕ → ℝ → ℝ
  | 0, x => x
  | m+1, x => Real.exp (tower m x)

noncomputable def A (m : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![tower m 1, tower m 1; tower m 2, 0]

noncomputable def iterLog : ℕ → ℝ → ℝ
  | 0, x => x
  | m+1, x => iterLog m (Real.log x)

noncomputable def signedValue (m : ℕ) (ev : ℝ) : ℝ :=
  SignType.sign ev * iterLog m |ev|

theorem main : ∀ f : ℕ → ℝ,
    (∀ m, Polynomial.IsRoot (A m).charpoly (f m)) →
    ¬ Filter.Tendsto (fun m => signedValue m (f m)) Filter.atTop (𝓝 1) := by
  sorry

end OMA.S_mo_345963
