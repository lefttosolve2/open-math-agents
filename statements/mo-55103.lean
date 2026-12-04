import Mathlib

/-!
# Is the derived subgroup of an M-group an M-group?

Source: MathOverflow question 55103, https://mathoverflow.net/questions/55103

A finite group `G` is an M-group (monomial group) if every irreducible complex character of `G`
is induced from a linear character of some subgroup. Nilpotent subgroups and normal Hall
subgroups of M-groups are M-groups, but Dade showed that a normal subgroup of an M-group need
not be one. The question asks which subgroups of M-groups are guaranteed to be M-groups, and in
particular:

Is the derived subgroup `[G, G]` of a finite M-group `G` always an M-group?

In the comments this is described as unknown and one of the open questions in the field; a
computer search in Dade's M-group of order 3584 found no counterexample.

`main` states the positive answer for the derived subgroup; a disproof is a finite M-group whose
derived subgroup is not an M-group.

Formalization.
* Complex representations of `G` are `Representation ℂ G V` on finite dimensional complex vector
  spaces `V`. Irreducible means `V ≠ 0` and the only `G`-invariant subspaces are `⊥` and `⊤`.
* An irreducible representation affords a character induced from a linear character of a
  subgroup exactly when it is monomial: `V` has a basis whose lines are permuted by `G`, i.e.
  every `ρ g` sends each basis vector to a scalar multiple of a basis vector. (Irreducibility
  makes `G` transitive on these lines, and `V` is induced from the character by which the
  stabilizer of one line acts on it; conversely an induced representation has such a basis.)
* `IsMGroup G` says that every irreducible complex representation of `G` is monomial, and the
  derived subgroup is `commutator G`, viewed as a group.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_55103

def IsIrreducibleRep {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  Nontrivial V ∧
    ∀ W : Submodule ℂ V, (∀ (g : G), ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤

def IsMonomialRep {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∃ (ι : Type) (b : Module.Basis ι ℂ V), ∀ (g : G) (i : ι), ∃ (j : ι) (c : ℂ),
    ρ g (b i) = c • b j

def IsMGroup (G : Type) [Group G] : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V), IsIrreducibleRep ρ → IsMonomialRep ρ

theorem main :
    ∀ (G : Type) [Group G] [Finite G], IsMGroup G → IsMGroup (commutator G) := by
  sorry

end OMA.S_mo_55103
