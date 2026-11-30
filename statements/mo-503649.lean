import Mathlib

/-!
# A system of T-functions on `(0, ∞)`

Source: https://mathoverflow.net/questions/503649

Let `r > 1` be real and define five functions on `(0, ∞)` by
* `f₁(x) = 1`
* `f₂(x) = (x + 4)^r`
* `f₃(x) = (x + 4)^r (x + 3)^r`
* `f₄(x) = (x + 4)^r (x + 3)^r (x + 2)^r`
* `f₅(x) = (x + 4)^r (x + 3)^r (x + 2)^r (x + 1)^r`

Show that these functions form a T-system (Chebyshev system) on `(0, ∞)`, i.e.,
`det [f_j(x_i)]_{i,j} ≠ 0` for every five mutually distinct positive reals `x₁, ..., x₅`.
-/

namespace OMA.S_mo_503649

/-- The five functions `f₁, ..., f₅` on `ℝ` indexed by `Fin 5`. -/
noncomputable def f (r : ℝ) : Fin 5 → ℝ → ℝ
  | ⟨0, _⟩ => fun _ => 1
  | ⟨1, _⟩ => fun x => (x + 4) ^ r
  | ⟨2, _⟩ => fun x => (x + 4) ^ r * (x + 3) ^ r
  | ⟨3, _⟩ => fun x => (x + 4) ^ r * (x + 3) ^ r * (x + 2) ^ r
  | ⟨4, _⟩ => fun x => (x + 4) ^ r * (x + 3) ^ r * (x + 2) ^ r * (x + 1) ^ r

/-- For every real `r > 1` and every five pairwise distinct positive reals `x₁, ..., x₅`,
the collocation matrix `[f_j(x_i)]` has nonzero determinant. -/
theorem main :
    ∀ r : ℝ, 1 < r →
    ∀ x : Fin 5 → ℝ, (∀ i, 0 < x i) → Function.Injective x →
    (Matrix.of fun i j : Fin 5 => f r j (x i)).det ≠ 0 := by
  sorry

end OMA.S_mo_503649
