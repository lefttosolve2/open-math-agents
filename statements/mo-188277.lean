import Mathlib

/-!
# Are epimorphisms (defined via an obvious action) of free Boolean algebras whose set of generators is a group automorphisms?

Source: https://mathoverflow.net/questions/188277

The source (question text, MathOverflow): "Let G be a group. Consider B, the free Boolean algebra with
generating set (I'll call them "variables") G. Let F be some formula (that is, some fixed element of B).
Define an endomorphism ϕ on B by sending the identity element of G to F, and then sending an element g of G
to the formula you get from F by appropriately changing the variables in F. So for example, if F is h ∨ ¬k
then send g to (gh) ∨ ¬(gk). Now assume that ϕ is onto. Is ϕ an automorphism?"

What is stated. For every group G and every F in the free Boolean algebra B on the generators G, if the
endomorphism ϕ_F of B is surjective, then ϕ_F is an automorphism, i.e. it is also injective (a surjective
endomorphism is an automorphism exactly when it is injective).

Why this reading. The endomorphism ϕ_F is the unique Boolean algebra endomorphism of B with
ϕ_F(x_1) = F and ϕ_F(x_g) = F[x_h := x_{gh}] for g ≠ 1; the example in the source (F = h ∨ ¬k gives
g ↦ (gh) ∨ ¬(gk)) fixes the substitution direction x_h ↦ x_{gh}. Mathlib has no free Boolean algebra,
so B is modelled concretely as the Lindenbaum algebra of propositional formulas over the variable set G:
two formulas represent the same element of B iff they agree under every valuation G → Bool (the standard
description of the free Boolean algebra on a set, since Boolean identities are checked in the two-element
algebra). Substitution of formulas for variables induces the endomorphism, and it is well defined on the
quotient because it preserves semantic equivalence. Surjectivity of ϕ_F on B is therefore stated as:
every formula H is equivalent to some ϕ_F(K). Being an automorphism (given surjectivity) is stated as
injectivity on B: ϕ_F(K) ≡ ϕ_F(K') implies K ≡ K'.

Conventions. G is an arbitrary group (no finiteness or countability assumption), the variables are indexed
by all of G, and the formulas use ⊤, ⊥, ¬, ∨, ∧. Multiplication in G is the group law and the identity is 1.

Context (not used in the statement). Under Stone duality ϕ_F corresponds to the cellular automaton
τ(v)(g) = F evaluated at (h ↦ v(g h)) on {0,1}^G; ϕ_F is onto iff τ is injective, and ϕ_F is injective
iff τ is onto. So this is the two-letter-alphabet case of Gottschalk's surjunctivity question (stated
separately, for all finite alphabets, as wp-is-every-group-surjunctive). The answer on the source page
settles only the case where every finitely generated subgroup of G is residually finite.
-/

namespace OMA.S_mo_188277

/-- Propositional formulas in the variables `G`, built from `⊤`, `⊥`, `¬`, `∨`, `∧`. -/
inductive Formula (G : Type) where
  | var : G → Formula G
  | top : Formula G
  | bot : Formula G
  | neg : Formula G → Formula G
  | sup : Formula G → Formula G → Formula G
  | inf : Formula G → Formula G → Formula G

namespace Formula

variable {G : Type}

/-- The truth value of a formula under a valuation `v` of the variables. -/
def eval (v : G → Bool) : Formula G → Bool
  | var g => v g
  | top => true
  | bot => false
  | neg f => !eval v f
  | sup f₁ f₂ => eval v f₁ || eval v f₂
  | inf f₁ f₂ => eval v f₁ && eval v f₂

/-- Two formulas represent the same element of the free Boolean algebra on `G` iff they agree under
every valuation. -/
def Eqv (F H : Formula G) : Prop :=
  ∀ v : G → Bool, eval v F = eval v H

/-- Substitution of a formula for each variable. -/
def substitute (s : G → Formula G) : Formula G → Formula G
  | var g => s g
  | top => top
  | bot => bot
  | neg f => neg (substitute s f)
  | sup f₁ f₂ => sup (substitute s f₁) (substitute s f₂)
  | inf f₁ f₂ => inf (substitute s f₁) (substitute s f₂)

end Formula

open Formula

/-- The image of the variable `g` under the endomorphism attached to `F`: the identity goes to `F`,
and `g ≠ 1` goes to `F` with each variable `x_h` replaced by `x_{g h}`. -/
noncomputable def phiGen {G : Type} [Group G] (F : Formula G) (g : G) : Formula G :=
  open Classical in
  if g = 1 then F else substitute (fun h => var (g * h)) F

/-- The endomorphism of the free Boolean algebra on `G` determined by `F`, applied to a formula `K`. -/
noncomputable def phi {G : Type} [Group G] (F K : Formula G) : Formula G :=
  substitute (phiGen F) K

/-- For every group `G` and every `F` in the free Boolean algebra on `G`: if `ϕ` (determined by `F`) is onto,
then `ϕ` is an automorphism, i.e. it is also injective. -/
theorem main : ∀ (G : Type) [Group G] (F : Formula G),
    (∀ H : Formula G, ∃ K : Formula G, Formula.Eqv (phi F K) H) →
      ∀ K K' : Formula G, Formula.Eqv (phi F K) (phi F K') → Formula.Eqv K K' := by
  sorry

end OMA.S_mo_188277
