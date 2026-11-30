import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2
import Mathlib

/-!
# Size split of the triangle-free, square-free, octagon-free bridgeless cubic step of Erdos Problem 64

Step Erdos64.erdos_64.R1.H1.R1.H1.R2.H1 concerns connected bridgeless cubic graphs with no triangle, no 4-cycle and
no 8-cycle. Such graphs have girth at least 5. An exhaustive nauty-geng enumeration of connected cubic graphs of girth
at least 5 (geng -c -t -f -d3 -D3) finds 1, 2, 9, 49, 455, 5783, 90938 and 1620479 graphs on 10, 12, ..., 24 vertices
and every one of them contains an 8-cycle. So the step has no instance on at most 24 vertices. This reduction splits by
order:

1. H1 (small orders): every connected cubic graph with no triangle and no 4-cycle on at most 24 vertices contains an
   8-cycle (the enumeration above; bridgelessness is not needed).
2. H2 (the core): the step itself restricted to at least 25 vertices.

`main`: on at most 24 vertices H1 produces an 8-cycle, contradicting the hypothesis; otherwise H2 applies.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1

open SimpleGraph

/-- Connected cubic graphs with no triangle and no 4-cycle on at most 24 vertices contain an 8-cycle. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v = 3) →
    (¬∃ e : Fin 3 ↪ V, ∀ i j, i ≠ j → G.Adj (e i) (e j)) →
    (¬cycleGraph 4 ⊑ G) → Fintype.card V ≤ 24 → cycleGraph 8 ⊑ G

/-- The step on at least 25 vertices. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬G.IsBridge s(a,b)) →
    (¬∃ e : Fin 3 ↪ V, ∀ i j, i ≠ j → G.Adj (e i) (e j)) →
    (¬cycleGraph 4 ⊑ G) → (¬cycleGraph 8 ⊑ G) → 25 ≤ Fintype.card V →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2.H1 := by
  intro h1 h2 V G _ _ hc hd hb h3 h4 h8
  by_cases hsmall : Fintype.card V ≤ 24
  · exact absurd (h1 V G hc hd h3 h4 hsmall) h8
  · exact h2 V G hc hd hb h3 h4 h8 (by omega)

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1
