import Mathlib

/-!
# Is (A + αI)⁻¹ v determined by A⁻¹ v?

Source: https://mathoverflow.net/questions/72143
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question: if `A⁻¹ v = u` is known (A an n×n complex matrix), is there any way to express
`(A + αI)⁻¹ v`?  The accepted-style answer: the data `u, v, α` determine `(A + αI)⁻¹ v` exactly
when `u` is a scalar multiple of `v`.

`main` formalises this: for `v ≠ 0` and a fixed `α ≠ 0` (for `α = 0` the quantity is `u` itself,
so the question is trivial), the value `(A + αI)⁻¹ v` is the same for all invertible `A` with
`A⁻¹ v = u` (written `A u = v`, `det A` a unit) and `A + αI` invertible, if and only if
`u = t • v` for some scalar `t`.  The index type `ι` is an arbitrary finite type (n = card ι).
-/

namespace OMA.S_mo_72143

open Matrix

theorem main : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (α : ℂ), α ≠ 0 → ∀ (v u : ι → ℂ),
    v ≠ 0 →
    ((∀ A B : Matrix ι ι ℂ, IsUnit A.det → IsUnit B.det → A *ᵥ u = v → B *ᵥ u = v →
      IsUnit (A + α • (1 : Matrix ι ι ℂ)).det → IsUnit (B + α • (1 : Matrix ι ι ℂ)).det →
      (A + α • (1 : Matrix ι ι ℂ))⁻¹ *ᵥ v = (B + α • (1 : Matrix ι ι ℂ))⁻¹ *ᵥ v) ↔
    ∃ t : ℂ, u = t • v) := by sorry

end OMA.S_mo_72143
