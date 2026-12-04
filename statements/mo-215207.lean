import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Analysis.Complex.Basic

/-!
# Crossed homomorphisms between power series groups

Source: https://mathoverflow.net/questions/215207
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_215207

open PowerSeries

/-- The complex formal power series. -/
abbrev Series : Type := PowerSeries ℂ

/--
The underlying set of the group of formal changes of variable: series with zero constant
term and nonzero linear coefficient.
-/
def ChangeOfVariable : Type :=
  {f : Series // f.constantCoeff = 0 ∧ f.coeff 1 ≠ 0}

/-- Division by `z`, represented coefficientwise. -/
noncomputable def divideByX (f : Series) : Series :=
  PowerSeries.mk fun n ↦ f.coeff (n + 1)

/-- Composition of two formal changes of variable, before re-packaging the result. -/
noncomputable def composeRaw (h₂ h₁ : ChangeOfVariable) : Series :=
  h₂.val.subst h₁.val

/-- The crossed-homomorphism law for the composition action on formal power series. -/
def IsCrossedHom (β : ChangeOfVariable → Series) : Prop :=
  ∀ h₁ h₂ : ChangeOfVariable,
    ∃ h₂₁ : ChangeOfVariable,
      h₂₁.val = composeRaw h₂ h₁ ∧
      β h₂₁ = β h₁ + (β h₂).subst h₁.val

/-- The principal crossed homomorphism determined by `g`. -/
noncomputable def principal (g : Series) (h : ChangeOfVariable) : Series :=
  g.subst h.val - g

/-- The candidate generator `log (h / z)`. -/
noncomputable def logRatio (h : ChangeOfVariable) : Series :=
  PowerSeries.logOf (divideByX h.val)

/--
The source conjecture: the first cohomology is generated, as a complex vector space, by the
class of `log (h / z)`. Equivalently, every crossed homomorphism is a principal one plus a
complex multiple of `log (h / z)`.
-/
theorem main :
    ∀ β : ChangeOfVariable → Series,
      IsCrossedHom β →
        ∃ g : Series, ∃ c : ℂ,
          ∀ h : ChangeOfVariable,
            β h = principal g h + c • logRatio h := by
  sorry

end OMA.S_mo_215207

