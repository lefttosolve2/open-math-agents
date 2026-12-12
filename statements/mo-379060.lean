import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Worst-case complexity of Louvain community detection

Source: AHQ, https://mathoverflow.net/questions/379060
Algorithm: Blondel, Guillaume, Lambiotte and Lefebvre, arXiv:0803.0476, Sec. 2.

The question specifies no machine or weight precision. We count successful moves,
full vertex sweeps and candidate modularity-gain evaluations in sequential Louvain
with exact comparisons, over the entire hierarchy. We give worst-case upper
bounds, including one polynomial for any fixed number of distinct weights.

Use both orientations of each undirected edge, retaining multiplicities. A loop
contributes two arcs. There are m arcs with r possible real weights. Vertices,
supervertices and community names all fit in Fin n. The original arc list stays
fixed: to contract, map both endpoints to their new supervertices. Keeping
parallel arcs has the same effect as summing their weights.
-/

namespace OMA.S_mo_379060

open Finset

abbrev Labels (n : ℕ) := Fin n → Fin n

variable {n m r : ℕ}

/-- W² times ordinary modularity, where W is total arc weight. The first
indicator gives W times internal arc weight. The second gives the sum of the
squares of community volumes, by pairing outgoing arcs. No division is needed. -/
noncomputable def score (u v : Fin m → Fin n) (k : Fin m → Fin r)
    (w : Fin r → ℝ) (c : Labels n) : ℝ :=
  ∑ i, ∑ j, w (k i) * w (k j) *
    ((if c (u i) = c (v i) then 1 else 0) - (if c (u i) = c (u j) then 1 else 0))

/-- Candidate evaluations and accepted moves in one sweep, in visit order.
Communities tested at a visit form a set. Keep every strict improvement,
even allowing non-greedy choices and arbitrary block moves. This relaxation
covers every tie rule and every visit order. Labels describe the induced
partition of the original vertices throughout. -/
inductive Scan (s : Labels n → ℝ) : Labels n → Labels n → ℕ → ℕ → ℕ → Prop where
  | nil (c) : Scan s c c 0 0 0
  | stay {c d h t q} (tests : Finset (Fin n)) :
      Scan s c d h t q → Scan s c d (h+1) t (q + tests.card)
  | move {c e d h t q} (tests : Finset (Fin n)) (target : Fin n) :
      target ∈ tests → s c < s e → Scan s e d h t q →
      Scan s c d (h+1) (t+1) (q + tests.card)

/-- Finite prefixes at sweep boundaries. The flag records whether the current
level has made progress. After a quiet sweep, contract if there was progress
and otherwise terminate. Contraction leaves the original partition unchanged.
The indices count moves, sweeps and gain evaluations, respectively. -/
inductive Run (s : Labels n → ℝ) : Labels n → Bool → ℕ → ℕ → ℕ → Prop where
  | stop (c b) : Run s c b 0 0 0
  | active {c d b h t q x y z} :
      Scan s c d h (t+1) q → h ≤ n → Run s d true x y z →
      Run s c b (t+1+x) (y+1) (q+z)
  | contract {c d h q x y z} :
      Scan s c d h 0 q → h ≤ n → Run s d false x y z →
      Run s c true x (y+1) (q+z)
  | finish {c d h q} :
      Scan s c d h 0 q → h ≤ n → Run s c false 0 1 q

/-- Potential positive contributions above the singleton score, in the
unit-weight case. Loops cannot contribute. When the first arc ends where the second starts, the two indicators agree. -/
def budget (u v : Fin m → Fin n) : ℕ :=
  ∑ i, ∑ j, if u i ≠ v i ∧ v i ≠ u j then 1 else 0

theorem main :
    ∀ (n m r : ℕ) (u v : Fin m → Fin n) (k : Fin m → Fin r)
      (w : Fin r → ℝ) (t p q : ℕ),
      Run (score u v k w) id false t p q →
      t < (2*m^2 + 1)^(r*r) ∧ t < n^n ∧
      p ≤ 2*t + 1 ∧ q ≤ n^2 * p ∧
      ((∀ a, w a = 1) → t ≤ budget u v ∧ budget u v ≤ m^2) := by
  sorry

end OMA.S_mo_379060
