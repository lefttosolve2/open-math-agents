import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-!
# Classes of countable configurations of signed weighted points

Source: https://mathoverflow.net/questions/235875
Credit: @cesaregardito

A configuration records the signed coefficient at each occupied position.
When finitely many dots merge at a position their weights add, and opposite
weights cancel. A zero coefficient represents an absent dot. Addition
superposes configurations. Every merge used here has just two summands.
-/

namespace OMA.S_mo_235875

open Set

/-- Signed weights on the line with countably many occupied coordinates. -/
def countableWeights : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | (Function.support f).Countable}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change (Function.support f).Countable at hf
    change (Function.support g).Countable at hg
    refine (hf.union hg).mono ?_
    intro x hx
    by_contra! h
    apply hx
    change f x + g x = 0
    simp_all [Function.mem_support]
  smul_mem' := by
    intro r f hf
    change (Function.support f).Countable at hf
    refine hf.mono ?_
    intro x hx hzero
    apply hx
    change r * f x = 0
    simp [hzero]

abbrev Config := ↥countableWeights

/-- Reflection about zero. -/
def mirror (f : Config) : Config :=
  ⟨fun x => f.val (-x), by
    have h : (Function.support f.val).Countable := f.property
    refine (h.image (fun x : ℝ => -x)).mono ?_
    intro x hx
    exact ⟨-x, hx, neg_neg _⟩⟩

/-- One dot of weight `w` at `p`, including a zero coefficient. -/
noncomputable def dot (p w : ℝ) : Config :=
  ⟨fun x => if x = p then w else 0, by
    refine (Set.countable_singleton p).mono ?_
    intro x hx
    by_contra! h
    exact hx (if_neg h)⟩

/-- No coordinate is occupied in both configurations. -/
def Apart (f g : Config) : Prop := ∀ x, f.val x = 0 ∨ g.val x = 0

/-- Rules used in the proof. Reflection of a disjoint subconfiguration can
merge dots at its image; reversing that move is exactly splitting during
reflection. In the contextual rule the background is disjoint at both ends.
The theorem applies also to relations satisfying the source's further moves. -/
structure DotClasses (R : Config → Config → Prop) : Prop where
  equiv : Equivalence R
  reflectPart (f g : Config) : Apart f g → R (f + g) (f + mirror g)
  reweight (f g : Config) (r : ℝ) : Apart f g → R f g → 0 < r →
    R (f + g) (r • f + r⁻¹ • g)
  inContext (f g c : Config) : R f g → Apart c f → Apart c g → R (c + f) (c + g)
  moveDot (p q w : ℝ) : R (dot p w) (dot q w)

/-- All countable signed configurations have the empty configuration as a
canonical representative, which is in particular supported on the
non-negative integers. -/
theorem main : ∀ (R : Config → Config → Prop), DotClasses R → ∀ f : Config,
    R f 0 ∧ ∃ g : Config, R f g ∧ ∀ x : ℝ, g.val x ≠ 0 → ∃ n : ℕ, x = n := by
  sorry

end OMA.S_mo_235875
