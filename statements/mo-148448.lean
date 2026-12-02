import Mathlib

namespace OMA.S_mo_148448

/-! https://mathoverflow.net/questions/148448
How fast can the expected distance of a recurrent simple random walk grow?
We give the sharp upper speed of one edge per step along a subsequence, for a single
connected locally finite infinite graph. Its consecutive finite layers are joined by
all possible edges, with a single root in layer zero. Thus the level is the distance
and uniform choice among neighbors samples the two neighboring levels in proportion
to their cardinalities. The finite-time hitting probability uses absorption at the
root. Starting it in layer one accounts for the first step of a return to the root.
The question had no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

def size (u : ℕ → ℕ) (k : ℕ) : ℕ := if k = 0 then 1 else u k + 1

abbrev Vertex (u : ℕ → ℕ) := (k : ℕ) × Fin (size u k)

def graph (u : ℕ → ℕ) : SimpleGraph (Vertex u) where
  Adj a b := a.1 + 1 = b.1 ∨ b.1 + 1 = a.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> omega⟩

def base (u : ℕ → ℕ) (k : ℕ) : Vertex u :=
  ⟨k, 0, by simp [size]; split <;> omega⟩

noncomputable def step (u : ℕ → ℕ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 1
  | k + 1 => (size u k * f k + size u (k+2) * f (k+2)) /
      (size u k + size u (k+2))

noncomputable def hit (u : ℕ → ℕ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | _ + 1, 0 => 1
  | t + 1, k + 1 => step u (hit u t) (k+1)

noncomputable def distanceMean (u : ℕ → ℕ) (t : ℕ) : ℝ :=
  ((step u)^[t] (fun k => (k : ℝ))) 0

theorem main : ∃ u : ℕ → ℕ,
    (graph u).Connected ∧
    (∀ v, ((graph u).neighborSet v).Finite) ∧
    (∀ v, (graph u).dist (base u 0) v = v.1) ∧
    Filter.Tendsto (fun t => hit u t 1) Filter.atTop (nhds 1) ∧
    (∀ t, distanceMean u t ≤ t) ∧
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ t ≥ N, (1 - ε) * t ≤ distanceMean u t := by
  sorry

end OMA.S_mo_148448
