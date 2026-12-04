import Mathlib

/-!
# MathOverflow 126440: Ramanujan Digraphs?

Source: https://mathoverflow.net/questions/126440
Credit: @YevhenDiachenko0

For a `d`-regular digraph `G` with adjacency matrix `A` the asker sets
`λ(G) = max_{x ⊥ 1} ‖Ax‖ / ‖x‖` and `Λ(d) = lim_{n→∞} inf_{G ∈ D_d^n} λ(G)`, where `D_d^n` is the
class of `d`-regular digraphs with at least `n` vertices, notes `√d ≤ Λ(d)` (and `Λ(d) ≤ 2√(d-1)`
for some `d`) and asks whether these bounds can be improved. We show the lower bound improves: for
`d ≥ 2`, `Λ(d) ≥ √(2d-1) > √d`. Unpacked: for every `0 ≤ c < √(2d-1)` there is `N` such that every
`d`-regular digraph on `m ≥ N` vertices has a nonzero `x ⊥ 1` with `‖Ax‖² ≥ c² ‖x‖²` (so
`λ(G) ≥ c`); this is equivalent to `Λ(d) ≥ √(2d-1)`.
Conventions: vertices `Fin m`; `(Ax)_v = ∑_{v → w} x_w` (the transposed convention gives the same
`λ` for regular digraphs); no multiple edges, loops allowed (a larger class than loopless digraphs);
`d = 1` is excluded (permutation digraphs have `λ = 1 = √1`).
-/

namespace OMA.S_mo_126440

/-- `adj` is a `d`-regular digraph on `Fin m`: every out-degree and every in-degree equals `d`
(no multiple edges; loops are allowed). -/
def IsRegular (m d : ℕ) (adj : Fin m → Fin m → Prop) [DecidableRel adj] : Prop :=
  (∀ v, (Finset.univ.filter (fun w => adj v w)).card = d) ∧
  (∀ v, (Finset.univ.filter (fun w => adj w v)).card = d)

/-- `(A x)_v = ∑_{v → w} x_w` for the adjacency matrix `A` of `adj`. -/
def adjApply {m : ℕ} (adj : Fin m → Fin m → Prop) [DecidableRel adj] (x : Fin m → ℝ)
    (v : Fin m) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w => adj v w), x w

theorem main : ∀ d : ℕ, 2 ≤ d → Real.sqrt d < Real.sqrt (2 * d - 1) ∧
    ∀ c : ℝ, 0 ≤ c → c < Real.sqrt (2 * d - 1) → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    ∀ (adj : Fin m → Fin m → Prop) [DecidableRel adj], IsRegular m d adj →
    ∃ x : Fin m → ℝ, ∑ i, x i = 0 ∧ x ≠ 0 ∧
      c ^ 2 * ∑ i, x i ^ 2 ≤ ∑ v, adjApply adj x v ^ 2 := by
  sorry

end OMA.S_mo_126440
