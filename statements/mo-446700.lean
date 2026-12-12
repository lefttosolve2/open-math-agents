import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Monodromy of G/H → BH → BG
Source: https://mathoverflow.net/questions/446700
Compare the comments on unpointed transport and the bar construction.

Use a right principal bundle P = EG with right action R, and the
associated bundle E with left G-space F = G/H. Here q(p,kH) = pkH
in EG/H. The displayed identities are the projection and quotient
relations. Identify the fiber using p. Choose the convention that a
base loop lifting from p to pg represents the component of g.

Transport by the trivialization along that lifted path gives exactly
left translation, and moving g along a path gives an unbased homotopy.
For x₀ = H the stabilizer is H. We determine exactly when the map
preserves the basepoint, and prove that paths of representatives
inside H give pointed homotopies. Thus π₀H acts by based maps, as
expected from π₁BH. For π₀G one has unpointed transport in general:
on πₙ it transports to the group based at gH. Even when a change of
basepoint path exists there may be ambiguity from π₁ of the fiber.
For instance with H trivial and G discrete nonidentity translations
move even the component of the basepoint.
-/

open MulAction
namespace OMA.S_mo_446700

def translate {G F : Type} [Group G] [TopologicalSpace G]
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] (g : G) : C(F,F) :=
  ⟨fun x => g • x, continuous_const.smul continuous_id⟩

theorem main : ∀ {G F P E B : Type} [Group G] [TopologicalSpace G]
    [TopologicalSpace F] [TopologicalSpace P] [TopologicalSpace E]
    [MulAction G F] [ContinuousSMul G F] (R : P → G → P)
    (q : P → F → E) (π : E → B) (b : P → B) (p : P) (x₀ : F)
    (H : Subgroup G) (g : G),
    Continuous (Function.uncurry q) → Function.Injective (q p) →
    (∀ y x, π (q y x) = b y) → (∀ y k x, q (R y k) x = q y (k • x)) →
    stabilizer G x₀ = H →
    (∀ γ : C(unitInterval,P), γ 0 = p → γ 1 = R p g →
      ∃ L : C(unitInterval × F,E), (∀ x, L (0,x) = q p x) ∧
        (∀ t x, π (L (t,x)) = b (γ t)) ∧
        (∀ x y, L (1,x) = q p y ↔ g • x = y)) ∧
    (translate (F := F) g x₀ = x₀ ↔ g ∈ H) ∧
    ∀ h : G, ∀ δ : C(unitInterval,G), δ 0 = g → δ 1 = h →
      ∃ K : (translate (F := F) g).Homotopy (translate h),
        (∀ t, δ t ∈ H) → ∀ t, K (t,x₀) = x₀ := by
  sorry

end OMA.S_mo_446700
