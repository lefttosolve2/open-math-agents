import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# When is an unbounded averaging operator on ℝ → ℝ closed?

Source: https://mathoverflow.net/questions/471145
Author: H A Helfgott

Given a real sequence `a = (a_n)_{n ≥ 1}`, consider the linear translation-averaging operator
`(A f)(x) = ∑_{n=1}^∞ a_n f(x + n) + ∑_{n=1}^∞ a_n f(x - n)` on real `L²(ℝ)`, defined by the
`L²`-limit of its symmetric partial sums `A_N f = ∑_{n=1}^N a_n (T_n f + T_{-n} f)` on all
`f ∈ L²(ℝ)` for which this limit exists. Assuming `a` is not in `ℓ²` (hence not in `ℓ¹`, so `A` is
unbounded), the question asks in particular whether closedness of `ker A` implies closedness of `A`.
-/

namespace OMA.S_mo_471145

/-- Real Hilbert space `L^2(R)` with respect to Lebesgue measure. -/
abbrev RealL2 : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)

/-- Integer translation operator `(T_k f)(x) = f(x + k)` on `L^2(R)`. -/
noncomputable def shiftL2 (k : ℤ) (f : RealL2) : RealL2 :=
  MeasureTheory.Lp.compMeasurePreserving (fun x : ℝ => x + (k : ℝ))
    (MeasureTheory.measurePreserving_add_right MeasureTheory.volume (k : ℝ)) f

/-- Symmetric `N`-th partial sum `(A_N f)(x) = sum_{n=1}^N a_n (f(x + n) + f(x - n))` on `L^2(R)`.
-/
noncomputable def partialSum (a : ℕ → ℝ) (N : ℕ) (f : RealL2) : RealL2 :=
  ∑ n ∈ Finset.Icc 1 N, a n • (shiftL2 (n : ℤ) f + shiftL2 (-(n : ℤ)) f)

/-- Graph of the symmetric translation-averaging operator `A` on `L^2(R)`. -/
def operatorGraph (a : ℕ → ℝ) : Set (RealL2 × RealL2) :=
  {p | Filter.Tendsto (fun N => partialSum a N p.1) Filter.atTop (nhds p.2)}

/-- Domain `{f in L^2(R) : exists  g in L^2(R), A_N f -> g in L^2(R)}` of `A`. -/
def operatorDomain (a : ℕ → ℝ) : Set RealL2 :=
  {f | ∃ g : RealL2, (f, g) ∈ operatorGraph a}

/-- Kernel `{f in L^2(R) : A_N f -> 0 in L^2(R)}` of `A`. -/
def operatorKernel (a : ℕ → ℝ) : Set RealL2 :=
  {f | (f, 0) ∈ operatorGraph a}

/-- Does closedness of `ker A` imply closedness of `A` for every densely defined unbounded
averaging operator `A` with `(a_n)_{n >= 1} not in l^2`? -/
theorem main :
    ∀ a : ℕ → ℝ,
      ¬ Summable (fun n : ℕ => (a (n + 1)) ^ 2) →
      Dense (operatorDomain a) →
      IsClosed (operatorKernel a) →
      IsClosed (operatorGraph a) := by
  sorry

end OMA.S_mo_471145
