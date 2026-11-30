import Mathlib

/-!
# Unboundedness of positive solutions to Δu = (f + g)u on ℝ²
Source: https://mathoverflow.net/questions/132259
Credit: @pankajarm
What is stated: Let `f, g : ℝ × ℝ → ℝ` with `f` nonnegative and not identically zero. Suppose
`Δ u = g u` admits a positive `C²` solution `u : ℝ × ℝ → ℝ`. Then every positive `C²` solution
`v : ℝ × ℝ → ℝ` of `Δ v = (f + g) v` is unbounded (i.e. `¬ Bornology.IsBounded (Set.range v)`).
Reading choices: Classical solutions on `ℝ²` are formalized as `C²` functions (`ContDiff ℝ 2`)
on `ℝ × ℝ` with the standard Cartesian Laplacian `Δ u = ∂²u/∂x² + ∂²u/∂y²`. No prior continuity
hypothesis on `f` or `g` is needed since `f = Δv/v - Δu/u` is automatically continuous.
Asks left out: None; the first statement in the post (`g = 0`) is stated by the asker as already
known, and the theorem formalizes the sole question asked.
How it is settled: Proved. Setting `ψ = v / u` yields the divergence identity
`div(u² ∇ψ) = f u² ψ`. Multiplying by `ψ η²` for a compactly supported `C¹` logarithmic cutoff
`η` on `ℝ²` and completing the square gives `f v² η² ≤ div(ψ η² u² ∇ψ) + v² |∇η|²`. Integrating
over a large square `[-L, L]²` via iterated `intervalIntegral` and Fubini kills the divergence
term, while `∬ |∇η_R|² ≤ C / log R → 0` as `R → ∞` contradicts positivity of `f v²` on a small
square around a point where `f > 0`.
-/

namespace OMA.S_mo_132259

/-- Partial derivative with respect to the first coordinate on `ℝ × ℝ`. -/
noncomputable def partialX (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => u (x, p.2)) p.1

/-- Partial derivative with respect to the second coordinate on `ℝ × ℝ`. -/
noncomputable def partialY (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y => u (p.1, y)) p.2

/-- The standard Laplacian `Δ u = ∂²u/∂x² + ∂²u/∂y²` on `ℝ × ℝ`. -/
noncomputable def laplacian (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialX (partialX u) p + partialY (partialY u) p

theorem main :
    ∀ (f g u v : ℝ × ℝ → ℝ),
      (∀ p, 0 ≤ f p) →
      (∃ p, f p ≠ 0) →
      ContDiff ℝ 2 u →
      (∀ p, 0 < u p) →
      (∀ p, laplacian u p = g p * u p) →
      ContDiff ℝ 2 v →
      (∀ p, 0 < v p) →
      (∀ p, laplacian v p = (f p + g p) * v p) →
      ¬ Bornology.IsBounded (Set.range v) := by
  sorry

end OMA.S_mo_132259
