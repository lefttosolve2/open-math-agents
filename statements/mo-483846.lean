import Mathlib

/-!
# Tight upper bound for $m[Q^k - Q^{k+1}]$ for completely positive linear maps

Source: https://mathoverflow.net/questions/483846
Credit: @bry789123-star

In its additional notes the post states the relationship between the spectral norm and the
Frobenius norm of a real `d × d` matrix `A`: `‖A‖ ≤ ‖A‖_F ≤ √d ‖A‖`. That two-sided bound is
what is stated here. The spectral norm is the operator norm of `A` acting on Euclidean space
(`Matrix.toEuclideanCLM`), and the Frobenius norm is written out as the square root of the sum
of the squares of the entries. The post's actual question, the tightest upper bound for
`m[Q^k - Q^{k+1}]`, is not what is stated.
-/

namespace OMA.S_mo_483846

theorem main : ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ),
    ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖ ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) ∧
      Real.sqrt (∑ i, ∑ j, A i j ^ 2) ≤
        Real.sqrt d * ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖ := by
  sorry

end OMA.S_mo_483846
