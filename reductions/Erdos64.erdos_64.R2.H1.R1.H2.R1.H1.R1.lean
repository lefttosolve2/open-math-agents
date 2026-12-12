import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H2_R1
import Mathlib

/-!
# Order floor for the mixed-degree pentagon step (Erdos Problem 64)

Step Erdos64.erdos_64.R2.H1.R1.H2.R1.H1 concerns connected triangle-free graphs on `Fin n` with codegree at most one
(no 4-cycle), minimum degree at least 3, a vertex of degree at least 4, no 8-cycle and further structure, with
`14 ≤ n`. An exhaustive nauty-geng enumeration of connected C4-free graphs of minimum degree at least 3
(geng -c -f -d3) finds 4, 14, 149 and 1621 TRIANGLE-FREE graphs with a vertex of degree at least 4 on 13, 14, 15 and 16
vertices (none below 13), and every one of them contains an 8-cycle. So the step has no instance on at most 16 vertices.

1. H1 (small orders): every connected triangle-free graph on `Fin n` with codegree at most one, minimum degree at least 3
   and a vertex of degree at least 4, with `n ≤ 16`, contains an 8-cycle.
2. H2 (the core): the step with its order floor raised from 14 to 17.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H2_R1_H1_R1

open SimpleGraph Finset Function
open scoped Classical

/-- Connected triangle-free C4-free graphs of minimum degree at least 3 with a vertex of degree at least 4, `n ≤ 16`,
contain an 8-cycle. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    3 ≤ G.minDegree →
    (∃ v, 4 ≤ G.degree v) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    n ≤ 16 → cycleGraph 8 ⊑ G

/-- The step on at least 17 vertices. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    3 ≤ G.minDegree →
    (∃ v, 4 ≤ G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    cycleGraph 5 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    (∀ x : Fin n, 2 + ∑ u ∈ G.neighborFinset x, G.degree u ≤ n) →
    (∀ x : Fin n, 3 * G.degree x + 2 ≤ n) →
    (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
    (∀ C : (G.induce {x : Fin n | G.degree x = 3}).ConnectedComponent, 4 ≤ C.supp.ncard) →
    8 * n ≤ 11 * (univ.filter (fun x => G.degree x = 3)).card →
    11 * (univ.filter (fun x => 4 ≤ G.degree x)).card ≤ 3 * n →
    (8 * n = 11 * (univ.filter (fun x => G.degree x = 3)).card → 22 ≤ n) →
    (∀ c : (cycleGraph 5).Copy G,
      (∃ i : Fin 5, G.degree (c i) = 3 ∧ G.degree (c (i + 1)) = 3) ∧
      ∃ w : Fin 5 ↪ Fin n,
        (∀ i j, c i ≠ w j) ∧
        (∀ i, G.Adj (c i) (w i)) ∧
        (∀ i, ¬ G.Adj (w i) (w (i + 1))) ∧
        (∀ i j : Fin 5, G.Adj (w i) (w (i + 2)) → G.Adj (w j) (w (j + 2)) → i = j) ∧
        (∀ u : Fin n, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
          (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card ≤ 2)) →
    17 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 n G _ hc hmin h4v hadj hcub htri hcd h5 h8 hx hsum hdeg hC hcomp hd1 hd2 heq hcopy h14
  by_cases hs : n ≤ 16
  · exact absurd (h1 n G hc hmin h4v htri hcd hs) h8
  · exact h2 n G hc hmin h4v hadj hcub htri hcd h5 h8 hx hsum hdeg hC hcomp hd1 hd2 heq hcopy (by omega)

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H2_R1_H1_R1
