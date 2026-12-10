import OMAReductions.R_Erdos107_erdos_107_R1

/-!
# A supporting-edge sampling bound for the Erdős–Szekeres problem

For a directed pair e, let L(e) count points strictly to its left. A sample of size k+2
supports e precisely when it contains the endpoints and chooses its other k points from
those L(e) points. Summing the binomial counts gives the total number of strictly
supporting edges over all samples. Each such edge contributes a distinct extreme
vertex to its sample. Thus a strict excess over n-1 edges per sample certifies an n-gon.

The accompanying proof establishes the first step, even when the input contains collinear points.
The second step asks only about general-position configurations at the conjectured
cardinality that satisfy every resulting binomial inequality.
-/

open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

namespace OMA.R_Erdos107_erdos_107_R1_H1_R4

/-- A strict excess in the supporting-edge sum is enough at any sample size. -/
def H1 : Prop :=
  ∀ (X : Finset ℝ²) (n k : ℕ),
    (let edges := (X ×ˢ X).filter fun e => e.1 ≠ e.2
    let left (e : ℝ² × ℝ²) := X.filter fun w =>
      0 < (e.2 0-e.1 0)*(w 1-e.1 1) - (e.2 1-e.1 1)*(w 0-e.1 0)
    (n-1) * X.card.choose (k+2) < ∑ e ∈ edges, (left e).card.choose k) → HasConvexNGon n X

/-- The remaining configurations pass all the necessary inequalities for a counterexample. -/
def H2 : Prop :=
  ∀ n ≥ 3, ∀ X : Finset ℝ², X.card = 2^(n-2)+1 → NonTrilinear (X : Set ℝ²) →
    (∀ k : ℕ, let edges := (X ×ˢ X).filter fun e => e.1 ≠ e.2
      let left (e : ℝ² × ℝ²) := X.filter fun w =>
        0 < (e.2 0-e.1 0)*(w 1-e.1 1) - (e.2 1-e.1 1)*(w 0-e.1 0)
      (∑ e ∈ edges, (left e).card.choose k) ≤ (n-1) * X.card.choose (k+2)) → HasConvexNGon n X

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1.H1 := by
  intro hs hr n hn
  apply Nat.sInf_le (s := Erdos107.cardSet n)
  intro X hX hg
  by_contra h
  apply h (hr n hn X hX hg ?_)
  intro k
  exact le_of_not_gt (fun hpos => h (hs X n k hpos))

end OMA.R_Erdos107_erdos_107_R1_H1_R4
