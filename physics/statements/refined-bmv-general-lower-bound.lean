import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.OfFn

/-!
General lower bound of the refined Bessis–Moussa–Villani conjecture.
https://lefttosolve.com/physics/p/refined-bmv-general-lower-bound
-/

namespace OMA.Physics.refined_bmv_general_lower_bound

open scoped BigOperators

abbrev CMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Multiply in increasing order of position. The chosen sites carry A. -/
noncomputable def word {d len : ℕ} (A B : CMatrix d) (sites : Finset (Fin len)) :
    CMatrix d :=
  (List.ofFn (fun j : Fin len => if j ∈ sites then A else B)).prod

/-- Each n-element subset chooses one formal word of n copies of A and m of B. -/
noncomputable def averageTrace {d : ℕ} (n m : ℕ) (A B : CMatrix d) : ℝ :=
  (∑ s ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard n,
    ((word A B s).trace).re) / (Nat.choose (n + m) n : ℝ)

theorem main (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) := by
  sorry

end OMA.Physics.refined_bmv_general_lower_bound
