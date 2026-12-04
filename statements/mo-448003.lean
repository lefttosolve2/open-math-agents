import Mathlib

/-!
# MathOverflow 448003: How many local maxima can $(x_1,\dots,x_r)\mapsto\|x_1A_1+\dots+x_rA_r\|_\infty/\|(x_1,\dots,x_r)\|_2$ have for Hermitian $A_1,\dots,A_r$?

Source: https://mathoverflow.net/questions/448003
Credit: @YevhenDiachenko0

For Hermitian `A_1, ..., A_r` in `M_n(K)` the question asks whether the function
`f([x]) = ‖x_1 A_1 + ... + x_r A_r‖_∞ / ‖x‖_2` on real projective space `RP^(r-1)` has at most `n`
local maxima (`‖·‖_∞` is the spectral norm). Conventions:
* `f` is homogeneous of degree 0, so a local maximum of `f` on `RP^(r-1)` at `[x]` is the same as a
  local maximum at the nonzero vector `x` of the function `ratio A` on `ℝ^r`; local maxima are
  counted as points of projective space (as in the asker's example, where the `n` maxima all have
  value 1), i.e. as nonzero vectors up to real scaling: the claim says that every set `S` of
  pairwise non-proportional nonzero local maximisers has at most `n` elements.
* `K` ranges over `RCLike` fields (`ℝ` and `ℂ`); the spectral norm is the operator norm on
  `EuclideanSpace K (Fin n)`. Real symmetric matrices are also quaternionic Hermitian with the same
  spectral norm, so a real counterexample settles the quaternionic case of the question as well.
-/

namespace OMA.S_mo_448003

/-- The function of the question: `f_A(x) = ‖x_1 A_1 + ... + x_r A_r‖_∞ / ‖x‖_2`, where the numerator
is the spectral (operator) norm on Euclidean space and `x` is a real coefficient vector. It is
homogeneous of degree `0` (and takes the junk value `0` at `x = 0`). -/
noncomputable def ratio {𝕜 : Type} [RCLike 𝕜] {n r : ℕ} (A : Fin r → Matrix (Fin n) (Fin n) 𝕜)
    (x : EuclideanSpace ℝ (Fin r)) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (∑ i, ((x i : ℝ) : 𝕜) • A i)‖ / ‖x‖

theorem main : ∀ (𝕜 : Type) [RCLike 𝕜] (n r : ℕ) (A : Fin r → Matrix (Fin n) (Fin n) 𝕜),
    (∀ i, (A i).IsHermitian) →
    ∀ S : Set (EuclideanSpace ℝ (Fin r)),
      (∀ x ∈ S, x ≠ 0 ∧ IsLocalMax (ratio A) x) →
      (∀ x ∈ S, ∀ y ∈ S, (∃ c : ℝ, y = c • x) → x = y) →
      S.encard ≤ n := by
  sorry

end OMA.S_mo_448003
