import Mathlib

/-!
# Norm of the projection onto mean-zero functions in l^2(X; Y)
Source: https://mathoverflow.net/questions/243941
The asker considers, for a finite set `X` and a Banach space `Y`, the space `l^2(X; Y)` of
functions `X → Y` (norm `(∑ ‖ζ x‖^2)^(1/2)`) and the projection `Q ζ = ζ - |X|⁻¹ ∑ ζ s` onto the
mean-zero functions, and asks for which `Y` the norm of `Q` equals `1`.

Answer formalized here, for `|X| ≥ 3`: `Q` has norm at most `1` (hence exactly `1`, being a
nonzero projection when `Y ≠ 0`) if and only if the norm of `Y` satisfies the parallelogram law,
i.e. `Y` is a Hilbert space (Jordan-von Neumann, in Mathlib as `InnerProductSpace.ofNorm`).
For `|X| = 2` the norm is `1` for every `Y`, so `|X| ≥ 3` is the interesting case.
The statement is about the squared `l^2` norms, which is equivalent to the norm inequality.
-/

namespace OMA.S_mo_243941

/-- The projection onto mean-zero functions. -/
noncomputable def Q {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {X : Type} [Fintype X]
    (ζ : X → Y) : X → Y :=
  fun x => ζ x - ((Fintype.card X : ℝ)⁻¹) • ∑ s, ζ s

theorem main : ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (X : Type) [Fintype X],
    3 ≤ Fintype.card X →
    ((∀ ζ : X → Y, ∑ x, ‖Q ζ x‖ ^ 2 ≤ ∑ x, ‖ζ x‖ ^ 2) ↔
      (∀ u v : Y, ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2)) := by
  sorry

end OMA.S_mo_243941
