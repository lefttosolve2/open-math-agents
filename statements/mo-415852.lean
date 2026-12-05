import Mathlib

/-!
# Minimal actions commuting with amenable actions of $\mathbb{F}_2$

Source: https://mathoverflow.net/questions/415852
Credit: @aysms

Question (as posed): for a countable discrete group `G` acting by homeomorphisms on a compact
metrizable space `X`, the action is (topologically) amenable if there are continuous maps
`μ_n : X → Prob(G)` (`Prob(G)` with the `ℓ¹` norm) with
`sup_{x ∈ X} ‖μ_n(g · x) - g · μ_n(x)‖ → 0` as `n → ∞`, for every `g ∈ G`. Let `𝔽₂` be the free
group on two generators. Is there a countable discrete group `H` and commuting actions of `𝔽₂` and
`H` on a compact metrizable space `X` such that the action of `𝔽₂` is amenable and the action of
`H` is minimal?

Conventions.
* `Prob(G)` is the set of probability vectors in `ℓ¹(G)`: `μ_n` is a continuous map
  `X → lp (fun _ : G => ℝ) 1` whose values have nonnegative coordinates summing to `1`. The action
  of `g` on `Prob(G)` is left translation, `(g · μ)(h) = μ(g⁻¹ h)`, so the `ℓ¹` distance in the
  definition is `∑_h |μ_n(g · x)(h) - μ_n(x)(g⁻¹ h)|`.
* `sup_x ‖…‖ → 0` is written as uniform convergence: for every `ε > 0` the distance is `< ε` for
  all `x` once `n` is large.
* Actions are by homeomorphisms (each element acts continuously; the inverse acts continuously
  too). The actions commute: `a • (h • x) = h • (a • x)`. A minimal action is one where every
  orbit is dense (`MulAction.IsMinimal`).
* `X` is required to be nonempty; on the empty space every condition holds vacuously, and the
  source plainly means a nonempty space.
* `𝔽₂` is `FreeGroup (Fin 2)`.
* The statement records the affirmative answer, as the question is posed.
-/

namespace OMA.S_mo_415852

/-- A topologically amenable action of a countable discrete group `G` on a space `X`: continuous
maps `μ n : X → Prob(G) ⊆ ℓ¹(G)` that are asymptotically equivariant, uniformly on `X`. -/
def IsTopAmenable (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] : Prop :=
  ∃ μ : ℕ → X → lp (fun _ : G => ℝ) 1,
    (∀ n, Continuous (μ n)) ∧
    (∀ n x g, 0 ≤ (μ n x : G → ℝ) g) ∧
    (∀ n x, ∑' g, (μ n x : G → ℝ) g = 1) ∧
    ∀ g : G, ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ x : X,
      ∑' h, |(μ n (g • x) : G → ℝ) h - (μ n x : G → ℝ) (g⁻¹ * h)| < ε

theorem main :
    ∃ (H : Type) (_ : Group H) (_ : Countable H)
      (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : TopologicalSpace.MetrizableSpace X) (_ : Nonempty X)
      (_ : MulAction (FreeGroup (Fin 2)) X) (_ : MulAction H X),
      (∀ a : FreeGroup (Fin 2), Continuous fun x : X => a • x) ∧
      (∀ h : H, Continuous fun x : X => h • x) ∧
      (∀ (a : FreeGroup (Fin 2)) (h : H) (x : X), a • (h • x) = h • (a • x)) ∧
      IsTopAmenable (FreeGroup (Fin 2)) X ∧ MulAction.IsMinimal H X := by
  sorry

end OMA.S_mo_415852
