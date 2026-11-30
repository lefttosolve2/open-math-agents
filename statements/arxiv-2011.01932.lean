import Mathlib

/-!
# No rebound for the rigid shell without contact

Giovanni Gravina, Sebastian Schwarzacher, Ondřej Souček, and Karel Tůma,
*Contactless rebound of elastic bodies in a viscous incompressible fluid*,
Corollary 2.5.
https://arxiv.org/abs/2011.01932

A solution of the rigid-shell equation (2.9) with positive gap and strictly
negative initial velocity is nonincreasing in time. The drag is normalized
by the positive mass and incorporates the viscosity.
-/

open Set

namespace OMA.S_arxiv_2011_01932

theorem main :
    ∀ (D h v : ℝ → ℝ),
      (∀ x > 0, 0 ≤ D x) →
      (∀ t ∈ Ici 0, 0 < h t) →
      v 0 < 0 →
      (∀ t ∈ Ici 0, HasDerivWithinAt h (v t) (Ici 0) t) →
      (∀ t ∈ Ici 0, HasDerivWithinAt v (-(D (h t)) * v t) (Ici 0) t) →
      AntitoneOn h (Ici 0) := by
  sorry

end OMA.S_arxiv_2011_01932
