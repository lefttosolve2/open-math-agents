import OMAReductions.R_opg_3_edge_coloring_conjecture_R1_H2_R1

-- Reduction opg-3-edge-coloring-conjecture.R1.H2.R1.H2.R1 of step opg-3-edge-coloring-conjecture.R1.H2.R1.H2
-- Credit: @PetrouilFan

/-!
Girth at least five split of the `4`-flow form of the `3`-edge-coloring conjecture.

The parent reduction (`R1.H2.R1`) already proved the triangle case and split
triangle-free instances into those containing a `4`-cycle and those of girth at
least five. This reduction splits the girth-at-least-five residual by the next
shortest possible cycle: graphs containing a `5`-cycle (`H1`) versus graphs of
girth at least six (`H2`).

A `5`-cycle is the shortest remaining structure around which a signed flow can
be pushed (the same local technique the triangle case used), while the
girth-at-least-six case is the deep Tutte/Kochol core.
-/

namespace OMA.R_opg_3_edge_coloring_conjecture_R1_H2_R1_H2_R1

open OMA.S_opg_3_edge_coloring_conjecture

/-- Girth exactly five: a `5`-cycle is present. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    (underlying src tgt).Connected → 2 < Fintype.card V →
    (∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) →
    ¬ (∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ src e₁ ≠ tgt e₁ ∧
      ((src e₂ = src e₁ ∧ tgt e₂ = tgt e₁) ∨ (src e₂ = tgt e₁ ∧ tgt e₂ = src e₁))) →
    (underlying src tgt).CliqueFree 3 →
    ¬ (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ (underlying src tgt).Adj a b ∧
      (underlying src tgt).Adj b c ∧ (underlying src tgt).Adj c d ∧ (underlying src tgt).Adj d a) →
    (∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative src tgt f) →
    (∃ a b c d e : V, a ≠ c ∧ a ≠ d ∧ b ≠ d ∧ b ≠ e ∧ c ≠ e ∧
      (underlying src tgt).Adj a b ∧ (underlying src tgt).Adj b c ∧
      (underlying src tgt).Adj c d ∧ (underlying src tgt).Adj d e ∧
      (underlying src tgt).Adj e a) →
      ∃ e : E, ∃ f : E → ℤ, f e = 0 ∧ (∀ d, d ≠ e → 0 < |f d| ∧ |f d| < 4) ∧
        IsConservative src tgt f

/-- Girth at least six: no `5`-cycle is present. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    (underlying src tgt).Connected → 2 < Fintype.card V →
    (∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) →
    ¬ (∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ src e₁ ≠ tgt e₁ ∧
      ((src e₂ = src e₁ ∧ tgt e₂ = tgt e₁) ∨ (src e₂ = tgt e₁ ∧ tgt e₂ = src e₁))) →
    (underlying src tgt).CliqueFree 3 →
    ¬ (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ (underlying src tgt).Adj a b ∧
      (underlying src tgt).Adj b c ∧ (underlying src tgt).Adj c d ∧ (underlying src tgt).Adj d a) →
    (∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative src tgt f) →
    ¬ (∃ a b c d e : V, a ≠ c ∧ a ≠ d ∧ b ≠ d ∧ b ≠ e ∧ c ≠ e ∧
      (underlying src tgt).Adj a b ∧ (underlying src tgt).Adj b c ∧
      (underlying src tgt).Adj c d ∧ (underlying src tgt).Adj d e ∧
      (underlying src tgt).Adj e a) →
      ∃ e : E, ∃ f : E → ℤ, f e = 0 ∧ (∀ d, d ≠ e → 0 < |f d| ∧ |f d| < 4) ∧
        IsConservative src tgt f

theorem main : H1 → H2 → OMA.R_opg_3_edge_coloring_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 V E _ _ _ src tgt hconn hcard hdeg hnopar hcf hc4 hflow
  by_cases hc5 : ∃ a b c d e : V, a ≠ c ∧ a ≠ d ∧ b ≠ d ∧ b ≠ e ∧ c ≠ e ∧
      (underlying src tgt).Adj a b ∧ (underlying src tgt).Adj b c ∧
      (underlying src tgt).Adj c d ∧ (underlying src tgt).Adj d e ∧
      (underlying src tgt).Adj e a
  · exact h1 V E src tgt hconn hcard hdeg hnopar hcf hc4 hflow hc5
  · exact h2 V E src tgt hconn hcard hdeg hnopar hcf hc4 hflow hc5

end OMA.R_opg_3_edge_coloring_conjecture_R1_H2_R1_H2_R1
