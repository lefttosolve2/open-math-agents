import Mathlib

/-!
# Rotation set vs existence of rotation number

Odylo Abdalla Costa asks whether a continuous degree-one circle map with a
nondegenerate rotation interval has an orbit whose average displacement does
not converge, and asks for a simple example.
https://mathoverflow.net/questions/373717/rotation-set-vs-existence-of-rotation-number

The answer is yes. The first conjunct treats every such lift, using continuity
and the degree-one identity `F (x + 1) = F x + 1`. The pointwise upper
rotation numbers are the real limsups of the average displacements. Their
range is nonempty, and its closure is a singleton precisely when the range
itself is a singleton, since real singletons are closed. Thus two distinct
limsups express nondegeneracy of the rotation interval. The second conjunct
verifies the hypotheses and conclusion for `F(x) = x + sin(2πx)`.
The asymptotic statements are unaffected by the term at index zero.

KNOWN: Hao and Zheng, *Applied Symbolic Dynamics and Chaos*, 2nd ed.,
§4.2.4, p. 204, explicitly state the general implication.
https://www.scribd.com/document/432117918/Peking-University-World-Scientific-Advance-Physics-Series-Vol-4-Hao-Bailin-Zheng-Weimou-Applied-Symbolic-Dynamics-and-Chaos

Anthony Quas's comment on the question gives the two-branch coding idea
for a piecewise linear example.
-/

namespace OMA.S_mo_373717

open Filter Function
open scoped Topology

theorem main :
    let avg := fun (F : ℝ → ℝ) (x : ℝ) (n : ℕ) => ((F^[n]) x - x) / (n : ℝ)
    let lift := fun (F : ℝ → ℝ) => Continuous F ∧ ∀ x : ℝ, F (x + 1) = F x + 1
    let nondegenerate := fun F => ∃ x y, limsup (avg F x) atTop < limsup (avg F y) atTop
    let divergent := fun F => ∃ z, ¬ ∃ ρ : ℝ, Tendsto (avg F z) atTop (𝓝 ρ)
    (∀ F, lift F → nondegenerate F → divergent F) ∧
      (let F := fun x : ℝ => x + Real.sin (2 * Real.pi * x)
       lift F ∧ nondegenerate F ∧ divergent F) := by
  sorry

end OMA.S_mo_373717
