import Mathlib

/-!
# Strong and plot topologies on compactly supported smooth functions

The question compares the locally finite vector-field version of the strong
topology with the smooth-plot topology. The real line supplies a separating
manifold. With the usual continuous positive tolerance, the plot topology
is strictly finer there. The source displays a positive tolerance without
specifying continuity. If every positive function is allowed, the resulting
strong topology on the real line is discrete.

Source: https://mathoverflow.net/questions/251890/topologies-on-compactly-supported-functions
-/

namespace OMA.S_mo_251890

open Set TopologicalSpace
open scoped ContDiff Distributions

abbrev Tests := 𝓓((⊤ : Opens ℝ), ℝ)
abbrev Time := Icc (0 : ℝ) 1

/-- A word of vector fields on the real line, with each field represented
by its smooth coefficient multiplying the coordinate derivative. -/
noncomputable def act (X : ℕ → ℝ → ℝ) (word : List ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  word.foldr (fun i g x => X i x * deriv g x) f

def Basic (g : Tests) (X : ℕ → ℝ → ℝ) (ε : ℝ → ℝ) : Set Tests :=
  {f | ∀ x word, word.Nodup → |act X word (fun y => f y - g y) x| < ε x}

/-- The literal positive-tolerance convention, or the continuous positive
tolerance convention when `continuousTolerance` holds. -/
def strong (continuousTolerance : Prop) : TopologicalSpace Tests :=
  generateFrom {B | ∃ (g : Tests) (X : ℕ → ℝ → ℝ) (ε : ℝ → ℝ),
    (∀ i, ContDiff ℝ ∞ (X i)) ∧ LocallyFinite (fun i => tsupport (X i)) ∧
    (∀ x, 0 < ε x) ∧ (continuousTolerance → Continuous ε) ∧ B = Basic g X ε}

/-- A smooth adjoint on the time strip, with a common compact set outside
which the plot agrees with its time-zero value. -/
def IsPlot (p : Time → Tests) : Prop :=
  (∃ F : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ F (Icc 0 1 ×ˢ univ) ∧
    ∀ t : Time, ∀ x : ℝ, F (t, x) = p t x) ∧
  ∃ K : Set ℝ, IsCompact K ∧
    ∀ (t : Time) (x : ℝ), x ∉ K → p t x = p ⟨0, le_rfl, zero_le_one⟩ x

def plot : TopologicalSpace Tests where
  IsOpen U := ∀ p, IsPlot p → IsOpen (p ⁻¹' U)
  isOpen_univ := fun _ _ => isOpen_univ
  isOpen_inter := fun _ _ hU hV p hp => (hU p hp).inter (hV p hp)
  isOpen_sUnion := by
    intro S hS p hp
    rw [preimage_sUnion]
    exact isOpen_biUnion (fun U hU => hS U hU p hp)

/-- Lean orders topologies by reverse inclusion of their open sets. -/
theorem main : strong False = ⊥ ∧ plot ≠ ⊥ ∧ plot < strong True := by
  sorry

end OMA.S_mo_251890
