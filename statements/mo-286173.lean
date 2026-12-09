import Mathlib

/-!
# About optimizing decay rate of Fourier transforms?

Source: https://mathoverflow.net/questions/286173
Credit: @SirMacke

The source: `f` is a probability density on `ℝ`, `f ∈ C¹(ℝ)`, satisfying the restrictive condition
`|f'| ≤ ε |f|`; its characteristic function `φ_f(x) = ∫ e^{ixt} f(t) dt` satisfies
`φ_f(x) = O(x^{-β})`. The question asks how small the decay exponent `β` can be made, i.e. how
slowly `φ_f` can decay under these conditions.

Reading: the question asks to determine the smallest exponent `β`. We state the sharp answer
`β = 1` for every fixed `ε > 0`:
* every such density has `φ_f(x) = O(|x|^{-1})` as `|x| → ∞`, so the decay is never slower;
* for every `β > 1` there is such a density with `φ_f` not `O(|x|^{-β})`, so no larger exponent
  is forced.
-/

namespace OMA.S_mo_286173

open MeasureTheory Filter Asymptotics

/-- The characteristic function `φ_f(x) = ∫ e^{ixt} f(t) dt` of a density `f`. -/
noncomputable def charFn (f : ℝ → ℝ) (x : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (Complex.I * (x * t)) * (f t : ℂ)

/-- `f` is a `C¹` probability density on `ℝ` with `|f'| ≤ ε |f|`. -/
def Admissible (ε : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ (∀ t, 0 ≤ f t) ∧ Integrable f ∧ ∫ t, f t = 1 ∧
    ∀ t, |deriv f t| ≤ ε * |f t|

theorem main :
    ∀ ε : ℝ, 0 < ε →
      (∀ f : ℝ → ℝ, Admissible ε f →
          charFn f =O[cocompact ℝ] fun x : ℝ => |x| ^ (-1 : ℝ)) ∧
      (∀ β : ℝ, 1 < β → ∃ f : ℝ → ℝ, Admissible ε f ∧
          ¬ charFn f =O[cocompact ℝ] fun x : ℝ => |x| ^ (-β)) := by
  sorry

end OMA.S_mo_286173
