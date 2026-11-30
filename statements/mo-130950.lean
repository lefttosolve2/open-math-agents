import Mathlib

/-!
# Groupoids with a group action

Source: https://mathoverflow.net/questions/130950
-- Credit: @max-otc

The claim (answer to Question 1): for every `n ≥ 5`, the pair groupoid `Fin n × Fin n ⇉ Fin n`,
with the standard action of `Γ = A_n` (the alternating group), is not isomorphic, as a
`Γ`-groupoid, to any action `Γ`-groupoid `G ⋉ Y`. Here `G` is a group on which `Γ` acts by
automorphisms, `Γ` acts on `Y`, and the actions are compatible:
`γ • (g • y) = (γ • g) • (γ • y)`.

An isomorphism consists of a `Γ`-equivariant bijection `e` on objects and a bijection `φ` on
arrows, compatible with source, target and composition, and `Γ`-equivariant, where `Γ` acts
on arrows `(y, g, z)` of `G ⋉ Y` componentwise.
-/

namespace OMA.S_mo_130950

/-- The alternating group on `Fin n`, as a type. -/
abbrev Gam (n : ℕ) : Type := alternatingGroup (Fin n)

/-- Arrows `(x, g, y)` of the action groupoid `G ⋉ Y`, with `y = g • x`. -/
def ActionArrow (G Y : Type) [Group G] [MulAction G Y] : Type :=
  {t : Y × G × Y // t.2.2 = t.2.1 • t.1}

theorem main :
    ∀ n : ℕ, 5 ≤ n →
      ¬ ∃ (G : Type) (_ : Group G) (Y : Type) (_ : MulAction G Y)
          (_ : MulDistribMulAction (Gam n) G) (_ : MulAction (Gam n) Y),
        (∀ (γ : Gam n) (g : G) (y : Y), γ • (g • y) = (γ • g) • (γ • y)) ∧
        ∃ (e : Fin n ≃ Y) (φ : (Fin n × Fin n) ≃ ActionArrow G Y),
          (∀ (γ : Gam n) (x : Fin n), e (γ • x) = γ • e x) ∧
          (∀ a, (φ a).1.1 = e a.1) ∧
          (∀ a, (φ a).1.2.2 = e a.2) ∧
          (∀ x y z, (φ (x, z)).1.2.1 = (φ (y, z)).1.2.1 * (φ (x, y)).1.2.1) ∧
          (∀ (γ : Gam n) (a : Fin n × Fin n),
            (φ (γ • a.1, γ • a.2)).1 =
              (γ • (φ a).1.1, γ • (φ a).1.2.1, γ • (φ a).1.2.2)) := by
  sorry

end OMA.S_mo_130950
