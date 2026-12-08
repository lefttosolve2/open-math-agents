import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1
import Mathlib

/-!
# Splitting the pentagon branch of Erdős Problem 64 at order twenty-two

The step `H1` of `Erdos64.erdos_64.R2.H1.R1.H1.R1` is the pentagon (`girth = 5`) branch of
Erdős Problem 64: a connected cubic graph of even order `n ≥ 16` with a `5`-cycle, no `3`- or
`4`-cycle, no `8`-cycle, radius at least `3`, and a pentagon collar at every `5`-cycle must
have a cycle whose length is a power of `2`.

This reduction splits that step by order at the computational boundary `22`:

* `H1` is the **finite range** `16 ≤ n ≤ 22` (even `n` leaves only `n = 16, 18, 20, 22`).
  There the branch is a finite verification: exhaustion of the cubic graphs of girth at least
  `5` on at most `22` vertices (`geng -c -d3 -D3 -t` plus an even-cycle test) produces no graph
  with a `5`-cycle and no `8`-cycle, so this side is decided by certified enumeration rather
  than by a structural argument.
* `H2` is the **structural range** `24 ≤ n`, where the pentagon-collar and port-spiral
  arguments apply and where any counterexample has to live.

The case distinction is exhaustive because an even `n ≥ 16` either satisfies `n ≤ 22` or
`24 ≤ n`.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R1

open SimpleGraph Finset

/-- Finite side: the pentagon branch restricted to `16 ≤ n ≤ 22`, i.e. to orders
`n = 16, 18, 20, 22` (the parity hypothesis is inherited from the parent step). -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    cycleGraph 5 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    (∀ c : (cycleGraph 5).Copy G, ∃ w : Fin 5 ↪ Fin n,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i, ¬ G.Adj (w i) (w (i + 1))) ∧
      (∀ i j : Fin 5, G.Adj (w i) (w (i + 2)) → G.Adj (w j) (w (j + 2)) → i = j) ∧
      (∀ u : Fin n, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card ≤ 2)) →
    Even n →
    16 ≤ n →
    n ≤ 22 →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k
/-- Structural side: the pentagon branch restricted to `24 ≤ n`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    cycleGraph 5 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    (∀ c : (cycleGraph 5).Copy G, ∃ w : Fin 5 ↪ Fin n,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i, ¬ G.Adj (w i) (w (i + 1))) ∧
      (∀ i j : Fin 5, G.Adj (w i) (w (i + 2)) → G.Adj (w j) (w (j + 2)) → i = j) ∧
      (∀ u : Fin n, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card ≤ 2)) →
    Even n →
    24 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k
theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 n G _ hconn hdeg htri hpair hc5 hc8 hecc hcollar heven h16
  by_cases hn : n ≤ 22
  · exact h1 n G hconn hdeg htri hpair hc5 hc8 hecc hcollar heven h16 hn
  · exact h2 n G hconn hdeg htri hpair hc5 hc8 hecc hcollar heven (by
      obtain ⟨m, hm⟩ := heven
      omega)

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R1
