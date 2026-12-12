import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1

-- Credit: @maxrmbell-a11y

/-!
A marked-neighborhood reduction for the sparse 23-vertex case of Erdős 23.

Delete a minimum-degree vertex x. Its degree is at most seven. An optimal
cut of the remaining 22 vertices extends within budget unless its cost is
exactly 17 and x has six or seven neighbors. In that case it suffices to
find an optimal cut with at most two marked vertices on one side. The marks
form an independent set and include every vertex whose degree fell below
the old minimum. All sums over pairs below count each edge twice.

The two finite tasks concern the order-22 bound and a test on its extremizers.
The relevant catalogue is B. McKay's minbip22_17x.g6, including the nonmaximal
graphs, at https://users.cecs.anu.edu.au/~bdm/data/graphs.html.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H1_R1

open Finset SimpleGraph
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1 (erase_total extend_color)

/-- The order-22 bound, restricted to at most 87 edges. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.CliqueFree 3 →
    ∀ W : Finset (Fin 25), W.card = 22 →
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j then (1 : ℕ) else 0) ≤ 174 →
      ∃ c : Fin 25 → Bool,
        (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 34

/-- Only extremizers need a marked cut. The last degree condition encodes
minimality of the degree of the deleted vertex using only the remaining graph. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.CliqueFree 3 →
    ∀ W S : Finset (Fin 25), W.card = 22 → S ⊆ W → 6 ≤ S.card → S.card ≤ 7 →
      (∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j) →
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j then (1 : ℕ) else 0) + 2 * S.card ≤ 174 →
      (∀ i ∈ W, S.card ≤ (∑ j ∈ W, if G.Adj i j then (1 : ℕ) else 0) +
        if i ∈ S then 1 else 0) →
      IsLeast (Set.range (fun c : Fin 25 → Bool =>
        ∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0)) 34 →
      ∃ (c : Fin 25 → Bool) (b : Bool),
        (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) = 34 ∧
        (S.filter fun i => c i = b).card ≤ 2

lemma even_sum {V : Type*} [DecidableEq V] (w : V → V → ℕ)
    (sym : ∀ i j, w i j = w j i) (diag : ∀ i, w i i = 0) (W : Finset V) :
    Even (∑ i ∈ W, ∑ j ∈ W, w i j) := by
  induction W using Finset.induction_on with
  | empty => simp
  | @insert x W hx ih =>
    rw [erase_total _ (mem_insert_self x W) w sym (diag x), erase_insert hx]
    exact ih.add (even_two_mul _)

/-- The exact price of putting x on a prescribed side b of a cut. -/
lemma extend_marked (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (U : Finset (Fin 25)) {x : Fin 25} (hx : x ∈ U) (c : Fin 25 → Bool) (b : Bool) :
    ∃ f : Fin 25 → Bool, (∀ i ∈ U.erase x, f i = c i) ∧
      (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0) =
      (∑ i ∈ U.erase x, ∑ j ∈ U.erase x,
        if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
      2 * (((U.erase x).filter (G.Adj x)).filter fun i => c i = b).card := by
  let f (i : Fin 25) := if i = x then b else c i
  have agree (i) (hi : i ∈ U.erase x) : f i = c i := if_neg (mem_erase.mp hi).1
  let w (i j : Fin 25) : ℕ := if G.Adj i j ∧ f i = f j then 1 else 0
  have sym (i j) : w i j = w j i := by
    simp only [w, G.adj_comm i j, eq_comm (a := f i) (b := f j)]
  refine ⟨f, agree, ?_⟩
  rw [show (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0) =
      (∑ i ∈ U.erase x, ∑ j ∈ U.erase x, w i j) + 2 * ∑ j ∈ U.erase x, w x j from
    erase_total U hx w sym (by simp [w])]
  congr 1
  · exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
      simp only [w, agree i hi, agree j hj]
  · congr 1
    rw [filter_filter]
    calc
      _ = ∑ i ∈ U.erase x, if G.Adj x i ∧ c i = b then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro i hi
        have fx : f x = b := if_pos rfl
        simp only [w, fx, agree i hi, eq_comm (a := b) (b := c i)]
      _ = _ := by simp [sum_boole]

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1.H1 := by
  intro bound marked G inst hG U hU hsize
  let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
  let deg (i : Fin 25) := ∑ j ∈ U, w i j
  have sym (i j) : w i j = w j i := by simp only [w, G.adj_comm i j]
  have diag (i) : w i i = 0 := by simp [w]
  obtain ⟨x, hx, low⟩ := U.exists_min_image deg (card_pos.mp (by omega))
  let W := U.erase x
  let S := W.filter (G.Adj x)
  have hw : W.card = 22 := by unfold W; rw [card_erase_of_mem hx, hU]
  have row (i) : (∑ j ∈ W, w i j) + w i x = deg i := sum_erase_add U (w i) hx
  have dx : (∑ j ∈ W, w x j) = S.card := by simp [w, sum_boole, S]
  have d : deg x = S.card := by rw [← row x, diag, add_zero, dx]
  have small : S.card ≤ 7 := by
    have h := sum_le_sum (s := U) (f := fun _ => deg x) low
    rw [sum_const, hU, smul_eq_mul, d] at h
    change (∑ i ∈ U, deg i) ≤ 174 at hsize
    omega
  have size : (∑ i ∈ W, ∑ j ∈ W, w i j) + 2 * S.card ≤ 174 := by
    rw [← dx, ← erase_total U hx w sym (diag x)]
    exact hsize
  let cost (c : Fin 25 → Bool) := ∑ i ∈ W, ∑ j ∈ W,
    if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0
  have greedy (c : Fin 25 → Bool) (ok : cost c + 2 * (S.card / 2) ≤ 38) :
      ∃ f : Fin 25 → Bool,
        (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0) ≤ 38 := by
    obtain ⟨f, hf⟩ := extend_color U hx w sym diag c
    have expr (T : Finset (Fin 25)) (g : Fin 25 → Bool) :
        (∑ i ∈ T, ∑ j ∈ T, if g i = g j then w i j else 0) =
        ∑ i ∈ T, ∑ j ∈ T, if G.Adj i j ∧ g i = g j then (1 : ℕ) else 0 := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        by_cases h : g i = g j <;> simp [w, h]
    rw [expr, expr, dx] at hf
    exact ⟨f, hf.trans ok⟩
  obtain ⟨c, hc⟩ := bound G hG W hw (by exact (Nat.le_add_right _ _).trans size)
  change cost c ≤ 34 at hc
  by_cases few : S.card ≤ 5
  · exact greedy c (by omega)
  by_cases better : ∃ g, cost g ≤ 32
  · obtain ⟨g, hg⟩ := better
    exact greedy g (by omega)
  have lower (g) : 34 ≤ cost g := by
    have h := not_exists.mp better g
    have ev : Even (cost g) := by
      apply even_sum (fun i j => if G.Adj i j ∧ g i = g j then 1 else 0)
      · intro i j
        simp only [G.adj_comm i j, eq_comm (a := g i) (b := g j)]
      · intro i
        simp
    obtain ⟨m, hm⟩ := ev
    omega
  have least : IsLeast (Set.range cost) 34 := by
    refine ⟨⟨c, le_antisymm hc (lower c)⟩, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact lower g
  have indep : ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j := by
    intro i hi j hj hij
    exact hG {x, i, j} (is3Clique_triple_iff.mpr
      ⟨(mem_filter.mp hi).2, (mem_filter.mp hj).2, hij⟩)
  have degrees (i) (hi : i ∈ W) :
      S.card ≤ (∑ j ∈ W, w i j) + if i ∈ S then 1 else 0 := by
    have l := low i (mem_erase.mp hi).2
    rw [d, ← row i, sym i x] at l
    simpa [S, hi, w] using l
  obtain ⟨g, b, eq, hits⟩ :=
    marked G hG W S hw (filter_subset _ _) (by omega) small indep size degrees least
  obtain ⟨f, _, hf⟩ := extend_marked G U hx g b
  refine ⟨f, ?_⟩
  rw [hf, eq]
  change 34 + 2 * (S.filter fun i => g i = b).card ≤ 38
  omega

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H1_R1
