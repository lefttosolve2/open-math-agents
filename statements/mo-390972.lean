import Mathlib

/-!
Source: https://mathoverflow.net/questions/390972
Formalization: AI-generated with Codex, submitted by @Genbox.

Even for compact singletons in the real line, convergence of the sets does not imply pointwise convergence of their indicators: the approaching singletons never contain their limit point.
-/
namespace OMA.S_mo_390972

 theorem main :
    Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) Filter.atTop (nhds 0) ∧
    (∀ n : ℕ, (0 : ℝ) ∉ ({(1 : ℝ) / (n + 1)} : Set ℝ)) ∧
    (0 : ℝ) ∈ ({0} : Set ℝ) := by sorry

end OMA.S_mo_390972