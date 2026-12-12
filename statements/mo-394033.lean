import Mathlib

/-!
# Is C^(1,1) necessary for bounded mean curvature?

Lozio
Source https://mathoverflow.net/questions/394033 by Jullienne Franz.
We address the first question, using weak mean curvature as confirmed
by the author in the comment of May 30, 2021.

We state the negative answer by exhibiting the entire boundary graph
z = f(x,y) of an epigraph in three-space. Continuous first partials give
C¹. A first partial fails even the Lipschitz estimate based at the origin.

For weak mean curvature the graph equation is div(∇f / √(1+|∇f|²)) = H
(sum convention, up to orientation). We require the stronger certificate
that each of the two diagonal derivatives of this flux exists everywhere
and is uniformly bounded. Each component is thus uniformly Lipschitz on
its corresponding coordinate lines by the mean value theorem. In
particular these are also weak derivatives by one-dimensional absolute
continuity and Fubini, so their sum represents bounded weak curvature.
-/

namespace OMA.S_mo_394033

noncomputable def flux (a b : ℝ) : ℝ := a / Real.sqrt (1 + a^2 + b^2)

theorem main :
    ∃ (f u v : ℝ → ℝ → ℝ) (K : ℝ),
      Continuous (fun z : ℝ × ℝ => u z.1 z.2) ∧
      Continuous (fun z : ℝ × ℝ => v z.1 z.2) ∧
      (∀ x y : ℝ,
        HasDerivAt (fun t => f t y) (u x y) x ∧
        HasDerivAt (f x) (v x y) y ∧
        ∃ a b : ℝ, |a| ≤ K ∧ |b| ≤ K ∧
          HasDerivAt (fun t => flux (u t y) (v t y)) a x ∧
          HasDerivAt (fun t => flux (v x t) (u x t)) b y) ∧
      (∀ L δ : ℝ, 0 < L → 0 < δ → ∃ y : ℝ, 0 < y ∧ y < δ ∧
        L * y < |u 0 y - u 0 0|) := by
  sorry

end OMA.S_mo_394033

