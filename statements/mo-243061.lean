import Mathlib

/-!
# Graded ring structures on group cohomology with arbitrary coefficients

https://mathoverflow.net/questions/243061

The claim asks whether the additive groups of cohomology with coefficients
in any module over a finite group admit a unital graded ring structure.
The multiplication must preserve the cohomological grading and distribute over
the existing addition.
-/

namespace OMA.S_mo_243061

theorem main :
    ∀ (G : Type) [Group G] [Finite G] (A : Rep.{0} ℤ G),
      Nonempty (DirectSum.GRing (fun n : ℕ => ↥(groupCohomology A n))) := by
  sorry

end OMA.S_mo_243061
