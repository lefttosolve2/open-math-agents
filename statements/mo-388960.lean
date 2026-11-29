import Mathlib

/-!
# Extremal bases in finite-dimensional Banach spaces

Source: https://mathoverflow.net/questions/388960
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

Definition (from the question): a basis `e_1, ..., e_n` of a normed space `X` is extremal if there is
a point `s` of the unit sphere such that for every `i`, the intersection of the line `s + ℝ e_i` with
the closed unit ball lies in the unit sphere.

Problem (Banakh, Lviv Scottish Book): "Has every finite-dimensional Banach space a non-extremal
basis?" `main` formalises exactly this sentence: for every finite-dimensional real normed space `X`
there is a basis (indexed by `Fin (finrank X)`) that is not extremal. Finite-dimensional normed
spaces are automatically Banach. The answer given on MathOverflow is NO: `ℓ_∞^3` has only extremal
bases (a cube vertex avoided by all `2n < 2^n` bad directions), so `main` is false.
-/

namespace OMA.S_mo_388960

/-- A family `e` in a normed space is extremal if some point `s` of the unit sphere is such that,
for each `i`, every point of the line `s + ℝ e_i` lying in the closed unit ball lies on the
unit sphere. -/
def IsExtremal {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type} (e : ι → X) : Prop :=
  ∃ s : X, ‖s‖ = 1 ∧ ∀ i : ι, ∀ t : ℝ, ‖s + t • e i‖ ≤ 1 → ‖s + t • e i‖ = 1

theorem main : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
    ∃ b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X, ¬ IsExtremal b := by sorry

end OMA.S_mo_388960
