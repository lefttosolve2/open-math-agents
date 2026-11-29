import Mathlib

namespace OMA.S_mo_342982

/-- Derivative orders `(i, j)` with `i + j ≤ n`: the operator `D_x^i D_t^j`. There are
`m = 1 + 2 + ⋯ + (n + 1)` of them. -/
abbrev Ord (n : ℕ) := {q : Fin (n + 1) × Fin (n + 1) // q.1.val + q.2.val ≤ n}

/-- The total Wronskian of `f, f^2, ..., f^m` at the point `(x, t)`: the row indexed by
`(i, j)` lists `D_x^i D_t^j (f^k)` for `k = 1, ..., m` (columns listed in some fixed order). -/
noncomputable def totalWronskian (n : ℕ) (f : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  Matrix.det (Matrix.of fun (r c : Ord n) =>
    iteratedDeriv r.1.1.val
      (fun y => iteratedDeriv r.1.2.val
        (fun s => f (y, s) ^ ((Fintype.equivFin (Ord n) c : ℕ) + 1)) t) x)

/-- The question asks whether, for analytic `f` with `f_x f_t ≢ 0`, the total Wronskian of
`f, f^2, ..., f^m` is not identically zero. The answer is no: for every derivative bound
`n ≥ 1` it vanishes identically. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ f : ℝ × ℝ → ℝ, AnalyticOnNhd ℝ f Set.univ →
      (∃ p : ℝ × ℝ, deriv (fun y => f (y, p.2)) p.1 * deriv (fun s => f (p.1, s)) p.2 ≠ 0) →
        ∀ x t : ℝ, totalWronskian n f x t = 0 := by
  sorry

end OMA.S_mo_342982
