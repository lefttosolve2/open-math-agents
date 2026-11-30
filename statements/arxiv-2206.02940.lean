import Mathlib

/-!
# Running time of hypergraph bootstrap percolation, case r = 3, k = 4

Source: https://arxiv.org/abs/2206.02940
-- Credit: @max-otc

Given an `r`-uniform hypergraph `H` on `n` vertices, the `K_k^{(r)}`-bootstrap process adds,
in each time step, every `r`-set `e` that completes a copy of the complete `r`-uniform
hypergraph on `k` vertices, i.e. every `r`-set `e` contained in a `k`-set `S` such that all
other `r`-subsets of `S` are already hyperedges. The running time of `H` is the number of
steps in which the hypergraph still changes, and the maximum running time is the maximum of
this over all `r`-uniform hypergraphs `H` on `n` vertices.

The paper proves the maximum running time is `Θ(n^r)` for `k ≥ r + 2` and `Ω(n^(r-1))`
for `k = r + 1`. It conjectures that for `k = r + 1` the lower bound is optimal up to a
constant factor when `r = 3`. The claim formalized here is that conjecture: for `r = 3`,
`k = 4` the maximum running time is `Θ(n^2)`.

Conventions: hypergraphs are `Finset (Finset (Fin n))` consisting of `r`-subsets of `Fin n`.
The running time is counted as the number of `t < C(n,r) + 1` with
`step^[t+1] H ≠ step^[t] H`. The process is monotone and adds at least one hyperedge at each
non-stable step, so this equals the number of steps until stabilization.
-/

namespace OMA.S_arxiv_2206_02940

/-- One step of the `K_k^{(r)}`-bootstrap process on `n` vertices. -/
def step (n r k : ℕ) (H : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  H ∪ ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion
    (fun S => (S.powersetCard r).filter
      (fun e => ∀ f ∈ S.powersetCard r, f ≠ e → f ∈ H))

/-- Running time of the process started at `H`: the number of steps at which `H` still changes. -/
def runTime (n r k : ℕ) (H : Finset (Finset (Fin n))) : ℕ :=
  ((Finset.range (n.choose r + 1)).filter
    (fun t => (step n r k)^[t + 1] H ≠ (step n r k)^[t] H)).card

/-- Maximum running time over all `r`-uniform hypergraphs on `n` vertices. -/
def maxRunTime (n r k : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset).sup (runTime n r k)

theorem main :
    Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ => (maxRunTime n 3 4 : ℝ)) (fun n : ℕ => (n : ℝ) ^ 2) ∧
    Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ => (n : ℝ) ^ 2) (fun n : ℕ => (maxRunTime n 3 4 : ℝ)) := by
  sorry

end OMA.S_arxiv_2206_02940
