import Mathlib.Data.Complex.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.GroupTheory.PGroup

/-!
# Divisors of the regular character of a finite group

Source: https://mathoverflow.net/questions/315780
Credit: @gawydion

Let `G` be a finite group and `ρ` its regular character (`ρ(1) = |G|` and `ρ(g) = 0` for
`g ≠ 1`). An irreducible complex character `α ∈ Irr(G)` divides `ρ` if there exists a
generalized (virtual) character `β` (an integer linear combination of complex characters of `G`)
such that `α(g) * β(g) = ρ(g)` for all `g ∈ G`. The question asks whether there exists a finite
`p`-group `G` and an irreducible character `α ∈ Irr(G)` that does not divide `ρ`.
-/

namespace OMA.S_mo_315780

open scoped Classical

/-- The regular character of a finite group `G`. -/
noncomputable def regularChar (G : Type) [Group G] [Fintype G] (g : G) : ℂ :=
  if g = 1 then (Fintype.card G : ℂ) else 0

/-- A function `β : G → ℂ` is a generalized (virtual) character if it is an integer linear
combination of characters of finite-dimensional complex representations of `G`. -/
def IsGeneralizedChar (G : Type) [Group G] (β : G → ℂ) : Prop :=
  ∃ (k : ℕ) (c : Fin k → ℤ) (V : Fin k → Type)
    (_ : ∀ i, AddCommGroup (V i)) (_ : ∀ i, Module ℂ (V i))
    (_ : ∀ i, FiniteDimensional ℂ (V i))
    (ρ : ∀ i, Representation ℂ G (V i)),
    ∀ g : G, β g = ∑ i : Fin k, (c i : ℂ) * (ρ i).character g

theorem main :
    ∃ (p : ℕ) (_ : Nat.Prime p) (G : Type) (_ : Group G) (_ : Fintype G) (_ : IsPGroup p G)
      (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ G V),
      ρ.IsIrreducible ∧
      ¬ ∃ β : G → ℂ,
          IsGeneralizedChar G β ∧
          ∀ g : G, ρ.character g * β g = regularChar G g := by
  sorry

end OMA.S_mo_315780
