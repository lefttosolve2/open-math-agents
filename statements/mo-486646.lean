import Mathlib

/-!
Amenable Discrete Groups Satisfy the Følner Condition

A discrete group `G` is amenable if it admits a left-invariant mean on the space of bounded
real-valued functions on `G`. Every discrete amenable group satisfies the Følner condition:
for every finite subset `S ⊆ G` and every `ε > 0`, there exists a nonempty finite subset
`F ⊆ G` such that `|F Δ gF| < ε |F|` for all `g ∈ S`.

Source: https://mathoverflow.net/questions/486646
Credit: @thechendev-tech
-/

namespace OMA.S_mo_486646

/-- Left translation of a function `f : G → ℝ` by `g : G`. -/
def leftShift {G : Type} [Group G] (g : G) (f : G → ℝ) : G → ℝ :=
  fun x => f (g⁻¹ * x)

/-- Predicate stating that `f : G → ℝ` is bounded. -/
def IsBoundedFun {G : Type} (f : G → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x : G, |f x| ≤ C

/-- Every discrete amenable group satisfies the Følner condition. -/
theorem main :
    ∀ (G : Type) [Group G] [DecidableEq G],
      (∃ m : (G → ℝ) → ℝ,
        (∀ f g, IsBoundedFun f → IsBoundedFun g → m (f + g) = m f + m g) ∧
        (∀ (c : ℝ) f, IsBoundedFun f → m (c • f) = c * m f) ∧
        (∀ f, IsBoundedFun f → (∀ x, 0 ≤ f x) → 0 ≤ m f) ∧
        m (fun _ => 1) = 1 ∧
        (∀ (g : G) f, IsBoundedFun f → m (leftShift g f) = m f)) →
      ∀ (S : Finset G) (ε : ℝ), 0 < ε →
        ∃ F : Finset G, F.Nonempty ∧
          ∀ g ∈ S, ((symmDiff F (F.image (g * ·))).card : ℝ) < ε * (F.card : ℝ) := by
  sorry

end OMA.S_mo_486646
