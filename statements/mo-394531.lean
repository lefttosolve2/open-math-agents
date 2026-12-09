import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.PresentedGroup

/-!
# Commutator length of the fundamental group of some grope

Source: https://mathoverflow.net/questions/394531

Let `A` be the 2-dimensional grope built uniformly in stages from compact oriented
surfaces of genus `3` with an open disk removed: `L_0` is a punctured genus-`3` surface
(whose fundamental group is free on its `6` handle curves), and `L_{n+1}` is obtained
from `L_n` by attaching a punctured genus-`3` surface along each handle curve of `L_n`,
identifying its boundary (a product of `3` commutators of the `6` new handle curves)
with that handle curve. By Seifert-van Kampen, the fundamental group `π_1(A)` of the
direct limit `A = colim_n L_n` is presented by the handle curves at all stages subject
to those attaching relations.

We formalize the main question: is there a generating set `S` of `π_1(A)` such that
every element of `S` has commutator length equal to `2`?
-/

namespace OMA.S_mo_394531

open scoped commutatorElement

/-- Product of `3` commutators forming the boundary loop of a punctured compact
oriented surface of genus `3` on `6` handle generators. -/
def genusThreeBoundary {α : Type} (f : Fin 6 → α) : FreeGroup α :=
  ⁅FreeGroup.of (f 0), FreeGroup.of (f 1)⁆ *
    ⁅FreeGroup.of (f 2), FreeGroup.of (f 3)⁆ *
    ⁅FreeGroup.of (f 4), FreeGroup.of (f 5)⁆

/-- Handle curves at stage `n` of the uniform `3`-handle grope `A`: `6` handle curves
at stage `0`, and `6` new handle curves for each stage-`n` handle curve at stage `n + 1`. -/
def StageHandle : ℕ → Type
  | 0 => Fin 6
  | n + 1 => StageHandle n × Fin 6

/-- Seifert-van Kampen attaching relations identifying each stage-`n` handle curve with
the boundary of the punctured genus-`3` surface attached to it at stage `n + 1`. -/
def gropeRelations : Set (FreeGroup (Σ n : ℕ, StageHandle n)) :=
  {r | ∃ (n : ℕ) (w : StageHandle n),
    r = (FreeGroup.of ⟨n, w⟩)⁻¹ * genusThreeBoundary fun i => ⟨n + 1, (w, i)⟩}

/-- The fundamental group `π_1(A)` of the uniform `3`-handle grope `A`, canonically
isomorphic to the direct limit of the free groups `FreeGroup (StageHandle n)`. -/
abbrev GropeGroup : Type :=
  PresentedGroup gropeRelations

/-- `IsCommutatorProduct k g` holds when `g` is a product of `k` commutators in `G`. -/
def IsCommutatorProduct {G : Type*} [Group G] : ℕ → G → Prop
  | 0, g => g = 1
  | k + 1, g => ∃ h x y : G, IsCommutatorProduct k h ∧ g = h * ⁅x, y⁆

/-- An element `g : G` has commutator length `n` when `n` is the least natural number
such that `g` can be expressed as a product of `n` commutators in `G`. -/
def HasCommutatorLength {G : Type*} [Group G] (g : G) (n : ℕ) : Prop :=
  IsCommutatorProduct n g ∧ ∀ m < n, ¬ IsCommutatorProduct m g

theorem main :
    ∃ S : Set GropeGroup,
      Subgroup.closure S = ⊤ ∧ ∀ s ∈ S, HasCommutatorLength s 2 := by
  sorry

end OMA.S_mo_394531
