import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Compositions of x ↦ x + a*x*(1-x), with parameters in [-1,1],
are not uniformly dense in the increasing continuous self-maps of [0,1]
fixing its endpoints. The obstruction is a cross-ratio inequality.

Source: https://mathoverflow.net/questions/150888
-/

namespace OMA.S_mo_150888

def step (a x : ℝ) : ℝ := x + a * x * (1 - x)

def composed : List ℝ → ℝ → ℝ
  | [] => id
  | a :: rest => step a ∘ composed rest

theorem main :
    ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) ∧
      StrictMonoOn f (Set.Icc 0 1) ∧ Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) ∧
      f 0 = 0 ∧ f 1 = 1 ∧
      ∃ ε > (0 : ℝ), ∀ as : List ℝ, (∀ a ∈ as, a ∈ Set.Icc (-1 : ℝ) 1) →
        ∃ x ∈ Set.Icc (0 : ℝ) 1, ε ≤ |composed as x - f x| := by sorry

end OMA.S_mo_150888
