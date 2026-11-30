import Mathlib

/-!
# Second homotopy group of a compact Hausdorff topological group

Source: https://mathoverflow.net/questions/289631
Listed on the desk as https://lefttosolve.com/p/mo-289631

The source asks (verbatim in substance): it is well known that every Lie group `G` has
`π₂(G) = 0`; is the same true for every compact (Hausdorff) topological group?

Which part is stated. The claim is the main question of the source, read in its natural
universal form: for EVERY topological group `G` that is compact and Hausdorff, the second
homotopy group `π₂(G)` is trivial. A proof answers the question yes; a counterexample (a compact
Hausdorff group with nontrivial `π₂`) refutes it. The locally compact variant mentioned in the
source's EDIT, and the remark that some (non-locally-compact) Hausdorff groups fail, are NOT
stated here.

Conventions.
- `π₂(G)` is Mathlib's `HomotopyGroup.Pi 2 G 1` (notation `π_ 2 G 1` in the `Topology` scope),
  the second homotopy group of `G` at its identity `1`.
- Triviality of a group is stated as `Subsingleton`, which is exactly the statement that the
  group has one element, i.e. `π₂(G) = 0`.
- Basepoint choice is immaterial: left translation by any `g : G` is a homeomorphism `G → G`
  sending `1` to `g`, so `π₂(G, 1)` and `π₂(G, g)` are isomorphic, and the statement at the
  identity is equivalent to the statement at every basepoint.
- "Compact" is `CompactSpace G` and "Hausdorff" is `T2Space G`; "topological group" is
  `IsTopologicalGroup G` on a `Group G` with its topology.
- No Lie-theoretic or inverse-limit input is assumed: the statement quantifies over all such
  groups in the universe of `Type*`.
-/

open Topology

namespace OMA.S_mo_289631

/-- Every compact Hausdorff topological group `G` has trivial second homotopy group `π₂(G)`
(at the identity). -/
theorem main :
    ∀ (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G], Subsingleton (π_ 2 G (1 : G)) := by
  sorry

end OMA.S_mo_289631
