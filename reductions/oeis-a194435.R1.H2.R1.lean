import OMAReductions.R_oeis_a194435_R1
import Mathlib

-- Credit: @DoyeonKim3604
-- Adjacent clocks for diagonal and axial toothpicks. See LTS #2432561.
-- H1 is the axial shell studied in the A194433 chamber proofs.
namespace OMA.R_oeis_a194435_R1_H2_R1
open OMA.S_oeis_a194435

def H1 : Prop :=
  ∀ P : ℕ → Finset Edge, P 0 = ∅ →
    P 1 = {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} →
    (∀ n, P (n+2) = step (P (n+1))) →
    ∀ k : ℕ, 1 ≤ k → ∀ v : Point, v ∉ vertices (P (2^k-1-1)) →
    (neighbors (P (2^k-1)) v).card = 1 →
    (|v.1| = ((2^k-1:ℕ):ℤ) ∨ |v.2| = ((2^k-1:ℕ):ℤ))

def H2 : Prop :=
  (∀ P : ℕ → Finset Edge, P 0 = ∅ →
    P 1 = {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} →
    (∀ n, P (n+2) = step (P (n+1))) →
    ∀ k : ℕ, 1 ≤ k → ∀ v : Point, v ∉ vertices (P (2^k-1-1)) →
    (neighbors (P (2^k-1)) v).card = 1 →
    (|v.1| = ((2^k-1:ℕ):ℤ) ∨ |v.2| = ((2^k-1:ℕ):ℤ))) →
  (∀ k : ℕ, 1 ≤ k →
    let t := 2^k
    let S := structureAt t
    let old := structureAt (t-1)
    ∀ p u : Point, p ∉ vertices old → neighbors S p = {u} →
      (|p.1| = (t:ℤ) ∧ |p.2| = (t:ℤ)/2 ∧ |u.1| = (t:ℤ)-1 ∧ u.2=p.2) ∨
      (|p.2| = (t:ℤ) ∧ |p.1| = (t:ℤ)/2 ∧ |u.2| = (t:ℤ)-1 ∧ u.1=p.1)) ∧
  (∀ n : ℕ,
    let S := structureAt (n+2)
    let old := structureAt (n+1)
    ∀ v e, ((neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
      ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e) →
      e ∈ freeCandidates S → v ∉ vertices old)

def H3 : Prop :=
  ∀ (t : ℕ) (S old : Finset Edge), 2 ≤ t →
    (∀ p u : Point, p ∉ vertices old → neighbors S p = {u} →
      (|p.1| = (t:ℤ) ∧ |p.2| = (t:ℤ)/2 ∧ |u.1| = (t:ℤ)-1 ∧ u.2=p.2) ∨
      (|p.2| = (t:ℤ) ∧ |p.1| = (t:ℤ)/2 ∧ |u.2| = (t:ℤ)-1 ∧ u.1=p.1)) →
    (∀ v e, ((neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
      ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e) →
      e ∈ freeCandidates S → v ∉ vertices old) →
    ∀ e ∈ addedEdges S, ¬ ((|e.1.1| ≤ (t:ℤ) ∧ |e.1.2| ≤ (t:ℤ)) ∧
      (|e.2.1| ≤ (t:ℤ) ∧ |e.2.2| ≤ (t:ℤ)))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a194435_R1.H2 := by
  intro ha hb hc k
  obtain ⟨shell,age⟩ := hb ha
  let t := 2^(k+1)
  have ht : 2 ≤ t := by
    dsimp [t]
    rw [pow_succ]
    have hpos : 0 < (2:ℕ)^k := by positivity
    omega
  have ag := age (t-2)
  dsimp only at ag
  rw [show t-2+2=t by omega,show t-2+1=t-1 by omega] at ag
  exact hc t (structureAt t) (structureAt (t-1)) ht (shell (k+1) (by omega)) ag

end OMA.R_oeis_a194435_R1_H2_R1
