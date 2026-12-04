import Mathlib

/-!
# MathOverflow 458050: Generalization of Borel functional calculus

Source: https://mathoverflow.net/questions/458050
Credit: @YevhenDiachenko0

The post quotes Lax (Functional Analysis, p. 82): for any compact metric space `Q`, the bidual
`(C(Q))''` is the space of bounded Borel-measurable functions on `Q`, and asks whether Lax is simply
wrong. We formalize the answer yes: it is not true that for every compact metric space `Q` there is
even a bijection between `C(Q)''` and the bounded Borel functions on `Q` (so no identification,
isometric or not, exists in general).
Conventions: real scalars; `C(Q, ℝ)` with Mathlib's topology (for compact `Q` the sup-norm one) and
`StrongDual` the strong (for normed spaces, norm) dual, so the double `StrongDual` is the Banach
bidual; Borel measurability is with respect to `borel Q`; bounded means `|f x| ≤ C` for some `C`.
-/

namespace OMA.S_mo_458050

/-- The bounded Borel-measurable real functions on `Q`. -/
def BoundedBorel (Q : Type) [TopologicalSpace Q] : Type :=
  {f : Q → ℝ // @Measurable Q ℝ (borel Q) _ f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C}

theorem main : ¬ ∀ (Q : Type) [MetricSpace Q] [CompactSpace Q],
    Nonempty (StrongDual ℝ (StrongDual ℝ C(Q, ℝ)) ≃ BoundedBorel Q) := by
  sorry

end OMA.S_mo_458050
