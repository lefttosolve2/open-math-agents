import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R1

import Mathlib

/-!
After the first burning round, assign the remaining radii to walks that cover the
vertices outside its ball. A radius r covers 2r+1 consecutive positions on a walk.
Several radii can serve the same walk, even if their rounds are not consecutive.
The walks may intersect. The remaining steps concern trees with exactly two
branch vertices and trees with more branch vertices for which every such
allocation has an undersupplied walk.
-/

namespace OMA.R_BurningNumberConjecture_burning_number_conjecture_R1_H2_R1

open BurningNumberConjecture SimpleGraph Finset
open scoped Classical

/-- A walk is distance-nonincreasing on its indices, including indices beyond its end. -/
lemma walk_index_distance {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (a b : ℕ) : G.dist (w.getVert a) (w.getVert b) ≤ Nat.dist a b := by
  have forward (s t : ℕ) (h : s ≤ t) : G.dist (w.getVert s) (w.getVert t) ≤ t - s := by
    have hd := SimpleGraph.dist_le ((w.drop s).take (t - s))
    rw [Walk.take_length, Walk.drop_getVert, show s + (t - s) = t by omega] at hd
    exact hd.trans inf_le_left
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    exact forward a b h
  · rw [SimpleGraph.dist_comm, Nat.dist_eq_sub_of_le_right h]
    exact forward b a h

/-- Tile an interval with the odd capacities associated with its assigned radii. -/
lemma interval_midpoints {k : ℕ} (s : Finset (Fin k)) :
    ∃ mid : Fin k → ℕ, ∀ n, n < ∑ r ∈ s, (2 * r.val + 1) →
      ∃ r ∈ s, Nat.dist (mid r) n ≤ r.val := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨mid, hm⟩ := ih
    let length := ∑ r ∈ s, (2 * r.val + 1)
    refine ⟨Function.update mid a (length + a.val), fun n hn => ?_⟩
    rw [Finset.sum_insert ha] at hn
    change n < 2 * a.val + 1 + length at hn
    by_cases h : n < length
    · obtain ⟨r, hr, hd⟩ := hm n h
      have hne : r ≠ a := fun e => ha (e ▸ hr)
      refine ⟨r, Finset.mem_insert_of_mem hr, ?_⟩
      simpa only [Function.update_of_ne hne] using hd
    · refine ⟨a, Finset.mem_insert_self .., ?_⟩
      rw [Function.update_self]
      unfold Nat.dist
      omega

/-- One large ball and walks with disjoint budgets of later rounds. -/
lemma burn_of_walk_allocation {V : Type*} {G : SimpleGraph V} (hc : G.Connected)
    {k m : ℕ} (c : V) {a b : Fin m → V} (w : ∀ j, G.Walk (a j) (b j))
    (slot : Fin k → Option (Fin m))
    (cover : ∀ v, G.dist c v ≤ k ∨ ∃ j n, n ≤ (w j).length ∧ (w j).getVert n = v)
    (budget : ∀ j, (w j).length + 1 ≤
      ∑ r ∈ univ.filter (fun r => slot r = some j), (2 * r.val + 1)) :
    burningNumber G ≤ k + 1 := by
  classical
  let slots (j : Fin m) := univ.filter (fun r => slot r = some j)
  choose mid hmid using fun j : Fin m => interval_midpoints (slots j)
  let small (r : Fin k) : V := match slot r with
    | none => c
    | some j => (w j).getVert (mid j r)
  let center : Fin (k + 1) → V := Fin.lastCases c small
  apply Nat.sInf_le
  refine ⟨fun t => center t.rev, fun v => ?_⟩
  rcases cover v with h | ⟨j, n, hn, rfl⟩
  · refine ⟨(Fin.last k).rev, hc _ _, ?_⟩
    simpa [center] using Nat.lt_succ_of_le h
  · obtain ⟨r, hr, hd⟩ := hmid j n ((Nat.lt_succ_of_le hn).trans_le (budget j))
    have hs : slot r = some j := (Finset.mem_filter.mp hr).2
    refine ⟨r.castSucc.rev, hc _ _, ?_⟩
    have bound := (walk_index_distance (w j) (mid j r) n).trans hd
    simp only [Fin.rev_rev, center, Fin.lastCases_castSucc, small, hs]
    have hrev := Fin.val_rev r.castSucc
    simp only [Fin.val_castSucc] at hrev
    have hrk := r.isLt
    omega

/-- Square-order trees with exactly two branch vertices. -/
def H1 : Prop :=
  ∀ (k : ℕ) (V : Type) [Fintype V] (T : SimpleGraph V), T.IsTree →
    Fintype.card V = (k + 1) ^ 2 → 2 ≤ k →
    ∀ u v : V, u ≠ v → 3 ≤ (T.neighborSet u).ncard → 3 ≤ (T.neighborSet v).ncard →
    (∀ z, 3 ≤ (T.neighborSet z).ncard → z = u ∨ z = v) → burningNumber T ≤ k + 1

/-- At least three branch vertices, and every first ball and exterior walk
allocation has a walk that needs more positions than its radii supply. -/
def H2 : Prop :=
  ∀ (k : ℕ) (V : Type) [Fintype V] (T : SimpleGraph V), T.IsTree →
    Fintype.card V = (k + 1) ^ 2 → 2 ≤ k →
    (∃ u v z : V, u ≠ v ∧ z ≠ u ∧ z ≠ v ∧
      3 ≤ (T.neighborSet u).ncard ∧ 3 ≤ (T.neighborSet v).ncard ∧
      3 ≤ (T.neighborSet z).ncard) →
    (∀ (c : V) (m : ℕ) (a b : Fin m → V) (w : ∀ j, T.Walk (a j) (b j))
      (slot : Fin k → Option (Fin m)),
      (∀ v, T.dist c v ≤ k ∨ ∃ j n, n ≤ (w j).length ∧ (w j).getVert n = v) →
      ∃ j, (∑ r ∈ univ.filter (fun r => slot r = some j), (2 * r.val + 1)) <
        (w j).length + 1) → burningNumber T ≤ k + 1

theorem main : H1 → H2 → OMA.R_BurningNumberConjecture_burning_number_conjecture_R1.H2 := by
  classical
  intro htwo hres k V inst T ht hcard hk hbranch
  obtain ⟨u, v, huv, hu, hv⟩ := hbranch
  cases k with
  | zero => omega
  | succ k =>
    by_contra hn
    have failed (c : V) (m : ℕ) (a b : Fin m → V) (w : ∀ j, T.Walk (a j) (b j))
        (slot : Fin k → Option (Fin m))
        (cover : ∀ x, T.dist c x ≤ k ∨ ∃ j n, n ≤ (w j).length ∧ (w j).getVert n = x) :
        ∃ j, (∑ r ∈ univ.filter (fun r => slot r = some j), (2 * r.val + 1)) <
          (w j).length + 1 := by
      by_contra! all_fit
      exact hn (burn_of_walk_allocation ht.connected c w slot cover all_fit)
    by_cases only_two : ∀ z : V, 3 ≤ (T.neighborSet z).ncard → z = u ∨ z = v
    · exact hn (htwo k V T ht hcard (by omega) u v huv hu hv only_two)
    · push Not at only_two
      obtain ⟨z, hz, hzu, hzv⟩ := only_two
      exact hn (hres k V T ht hcard (by omega) ⟨u, v, z, huv, hzu, hzv, hu, hv, hz⟩ failed)

end OMA.R_BurningNumberConjecture_burning_number_conjecture_R1_H2_R1
