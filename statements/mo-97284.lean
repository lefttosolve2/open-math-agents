import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Analysis.Complex.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.CardEmbedding

/-!
# The octahedral relation on ordered triples

Source: https://mathoverflow.net/questions/97284
Credit: question by Denis Serre, solution by @siddsg7. PR #185412 by @Kay0k1
also proposes the octahedral stabilizer and count as a statement.

Use the nondegenerate six-point configurations specified in the post,
namely Möbius images of the displayed model. This uses the reduction in
G. Zaimi's answer at https://mathoverflow.net/questions/97010, cited by
the question. If one allowed all six points on one generalized circle, closure under
circle intersections would hold vacuously and there would be infinitely
many completions of each triple.

The stabilizer acts transitively on the six vertices, with the stabilizer
of infinity consisting precisely of the four rotations. This describes
all 24 elements. The generators are z ↦ iz and z ↦ (z+1)/(z-1).
Each ordered triple of distinct points belongs to five configurations.
Identify a triple with the unique Möbius transformation taking the
reference frame to it. This makes the relation a Cayley graph because
adjacency depends on the relative transformation alone. The connection
set consists of transformations whose frame completes the reference
frame. Its size is 30, from five choices of configuration and six
orderings of the complementary triple.
-/

namespace OMA.S_mo_97284
open OnePoint Complex
open scoped Matrix Classical
noncomputable section
abbrev P := OnePoint ℂ
abbrev M := Equiv.Perm P
abbrev Frame := Fin 3 ↪ P

def U : Finset ℂ := {1, -1, I, -I}
def pts : Finset ℂ := insert 0 U
def base : Finset P := insert ∞ (pts.image fun z : ℂ => (z : P))

def Mob (f : M) : Prop := ∃ g : GL (Fin 2) ℂ, ∀ x : P, f x = g • x
def Pres (f : M) : Prop := Mob f ∧ ∀ x, f x ∈ base ↔ x ∈ base
def Config (Y : Set P) : Prop := ∃ f : M, Mob f ∧ ∀ x, x ∈ Y ↔ f x ∈ base
abbrev Contains (t : Frame) := {Y : Set P // Config Y ∧ ∀ i, t i ∈ Y}
def Relates (t u : Frame) : Prop := Config (Set.range t ∪ Set.range u) ∧
  ∀ i j, t i ≠ u j
def transport (f : M) (t : Frame) : Frame := t.trans f.toEmbedding

def Claim : Prop :=
  (∀ y ∈ base, ∃ f : M, Pres f ∧ f ∞ = y) ∧
  (∀ f : M, Mob f → f ∞ = ∞ →
    (Pres f ↔ ∃ u ∈ U, ∀ z : ℂ, f z = ↑(u*z))) ∧
  (∃ r t : M, r ∞ = ∞ ∧ (∀ z : ℂ, r z = ↑(I*z)) ∧
    t ∞ = ↑(1:ℂ) ∧ (∀ z : ℂ, t z =
      if z - 1 = 0 then (∞ : P) else ↑((z+1)/(z-1))) ∧
    ∀ f : M, Pres f ↔ f ∈ Subgroup.closure ({r,t} : Set M)) ∧
  Nat.card {f : M // Pres f} = 24 ∧
  (∀ t : Frame, Nat.card (Contains t) = 5) ∧
  (∀ t : Frame, Nat.card {u : Frame // Relates t u} = 30) ∧
  (∀ t u : Frame, ∃! f : M, Mob f ∧ transport f t = u) ∧
  (∀ (t : Frame) (f g : M), Mob f → Mob g →
    (Relates (transport f t) (transport g t) ↔ Relates t (transport (g.trans f.symm) t)))

end
theorem main : Claim := by
  sorry
end OMA.S_mo_97284
