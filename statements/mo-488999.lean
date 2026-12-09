import Mathlib

/-!
# Two continuous self-maps of the circle covering it, all long compositions have small image
Source: https://mathoverflow.net/questions/488999

The circle is `AddCircle (1:ℝ)` (circumference 1, metric from the quotient norm).
The asker wants two continuous maps `f₁ f₂` of the circle with `f₁(S) ∪ f₂(S) = S` such that
all sufficiently long compositions have images of small diameter (in particular a composition
of some length n has every image an arc shorter than a quarter of the circle).
Claim: for every `ε > 0` there are continuous `f g : S → S` with `f(S) ∪ g(S) = S` and an
`N ≥ 1` such that every composition of length `N` of `f` and `g` (a word, as a list of Booleans)
has image of diameter `< ε`.  Taking `ε = 1/4` gives the asker's quarter-circle request.
(The maps depend on `ε`; the full question with one pair working for all `ε` is not claimed.)
-/

namespace OMA.S_mo_488999

/-- The composition of `f` and `g` along a word: `true` stands for `f`, `false` for `g`. -/
def compWord (f g : AddCircle (1:ℝ) → AddCircle (1:ℝ)) (w : List Bool) :
    AddCircle (1:ℝ) → AddCircle (1:ℝ) :=
  w.foldr (fun b acc => (if b then f else g) ∘ acc) id

theorem main : ∀ ε : ℝ, 0 < ε → ∃ f g : AddCircle (1:ℝ) → AddCircle (1:ℝ),
    Continuous f ∧ Continuous g ∧ Set.range f ∪ Set.range g = Set.univ ∧
    ∃ N : ℕ, 1 ≤ N ∧ ∀ w : List Bool, w.length = N →
      Metric.diam (Set.range (compWord f g w)) < ε := by
  sorry

end OMA.S_mo_488999
