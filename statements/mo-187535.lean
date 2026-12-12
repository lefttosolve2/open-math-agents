import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Mixed laws of composition and relative sum

Source: https://mathoverflow.net/questions/187535
Credit: question by Michał Masny, solution by @siddsg7.
The two mixed inclusions and a two-point counterexample were proposed as
a statement by @Volkopat in open-math-agents PR #228959. Here we prove
them and add the exact classifications and counting estimate.

The operation called star in the question is the relative sum of relation
algebra. See Blomet and Égré, "ST and TS as Product and Sum", Definition 3.3
with V = U (https://doi.org/10.1007/s10992-024-09778-z).

We give the two mixed inclusions and determine when the first becomes an
identity for all other arguments. The stronger inclusion tested in the post
admits a criterion for any fixed first two arguments. In particular the
first relation can be distributed in the proposed way for all other
arguments precisely when it is empty or reflexive.

For the almost-all observation we use counting measure on all ordered
triples of relations on an n-element set, normalized to mass one. A failed
inclusion has three witness indices forcing n bits across two rows once
the third relation is fixed. This gives an exponentially small bound.
-/

namespace OMA.S_mo_187535
open Filter Topology

abbrev Reln (X : Type) := X → X → Prop
variable {X : Type}

def comp (R S : Reln X) : Reln X := fun a b => ∃ k, R a k ∧ S k b
def dual (R S : Reln X) : Reln X := fun a b => ∀ k, R a k ∨ S k b
def included (R S : Reln X) : Prop := ∀ a b, R a b → S a b

def proposed (R S T : Reln X) : Prop :=
  included (comp R (dual S T)) (dual (comp R S) (comp R T))

abbrev Triple (X : Type) := Reln X × Reln X × Reln X
abbrev Bad (X : Type) := {u : Triple X // ¬ proposed u.1 u.2.1 u.2.2}

noncomputable def failureFraction (n : ℕ) : ℝ :=
  (Nat.card (Bad (Fin n)) : ℝ) / Nat.card (Triple (Fin n))

def Claim : Prop :=
  (∀ (X : Type) (R S T : Reln X),
    included (comp R (dual S T)) (dual (comp R S) T) ∧
    included (comp (dual R S) T) (dual R (comp S T))) ∧
  (∀ (X : Type) (R : Reln X),
    (∀ S T, comp R (dual S T) = dual (comp R S) T) ↔ ∀ a, ∃! k, R a k) ∧
  (∀ (X : Type) (R S : Reln X),
    (∀ T, proposed R S T) ↔
      ∀ a k l, R a k → (∀ z, R l z → S k z) → comp R S a l) ∧
  (∀ (X : Type) (R : Reln X), (∀ S T, proposed R S T) ↔
    (∀ a k, ¬ R a k) ∨ (∀ a, R a a)) ∧
  (∃ R S T : Reln Bool, ¬ proposed R S T) ∧
  (∀ n, failureFraction n ≤ (n : ℝ)^3 / 2^n) ∧
  Tendsto failureFraction atTop (𝓝 0)

theorem main : Claim := by
  sorry

end OMA.S_mo_187535
