import Mathlib

/-!
# Additive subgroups of ℝ² with many points on a circle

Source: https://mathoverflow.net/questions/511552
Credit: @bufoproover

Let k ≥ 2 be an integer, let π : ℝᵏ → ℝ² be a real-linear map that is
injective on ℤᵏ, and let p be any norm on ℝᵏ. For a real ball radius S,
let M(S) be the maximum, over nonnegative real radii r, of the number of
integer vectors v with p(v) ≤ S and with Euclidean length ‖π(v)‖ equal
to r. The ball is closed, and radius zero is allowed.

Can the limit superior of log M(S) / log S as S tends to positive infinity
be strictly positive for some fixed k, π, and p? The statement gives the
negative answer. The coordinates are indexed by Fin k, from 0 through
k − 1, and integer vectors are embedded by casting each coordinate to ℝ.
The domain norm is represented by a real seminorm that vanishes only at
zero. The supremum of the fiber cardinalities is a maximum because each
ball contains only finitely many integer vectors. The logarithms are
natural, and S tends to infinity through real values.
-/

namespace OMA.S_mo_511552

noncomputable def maxMultiplicity {k : ℕ}
    (π : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (p : Seminorm ℝ (Fin k → ℝ)) (S : ℝ) : ℕ :=
  ⨆ r : NNReal, Set.ncard {v : Fin k → ℤ |
    p (fun i => (v i : ℝ)) ≤ S ∧ ‖π (fun i => (v i : ℝ))‖ = (r : ℝ)}

theorem main :
    ¬ ∃ (k : ℕ) (π : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
        (p : Seminorm ℝ (Fin k → ℝ)),
      2 ≤ k ∧
      Function.Injective (fun v : Fin k → ℤ => π (fun i => (v i : ℝ))) ∧
      (∀ x : Fin k → ℝ, p x = 0 → x = 0) ∧
      0 < Filter.limsup
        (fun S : ℝ => Real.log (maxMultiplicity π p S : ℝ) / Real.log S)
        Filter.atTop := by
  sorry

end OMA.S_mo_511552
