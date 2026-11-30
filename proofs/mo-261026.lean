import OMAStatements.S_mo_261026
import Mathlib

-- Problem mo-261026: a cubic non-Hamiltonian graph need not be imbalanced.
-- Upstream: statements/mo-261026.lean (declaration OMA.S_mo_261026.main)
--
-- Counterexample in the spirit of the MathOverflow comment (two blocks joined by a bridge):
-- vertices 0..6 form K(3,3) on 0,1,2 | 3,4,5 with the edge 0-3 removed and a vertex 6 joined
-- to 0 and 3; vertices 7..11 form K4 on 7,8,9,10 with the edge 7-8 removed and a vertex 11
-- joined to 7 and 8; the edge 6-11 is a bridge. The graph is cubic and, having a bridge, not
-- Hamiltonian (Mathlib's IsBridge.not_isHamiltonian). In an unfriendly colouring of a cubic
-- graph every vertex has at most one neighbour of its own colour; a finite check over the 4096
-- colourings shows that only four colourings qualify, each with six vertices of each colour.

namespace OMA.Mo261026

open OMA.S_mo_261026

def E : List (Fin 12 × Fin 12) := [(0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (0, 6), (3, 6), (7, 9), (7, 10), (8, 9), (8, 10), (9, 10), (7, 11), (8, 11), (6, 11)]

def G : SimpleGraph (Fin 12) := SimpleGraph.fromRel (fun a b => (a, b) ∈ E)

instance instDecAdj : DecidableRel G.Adj := fun a b =>
  decidable_of_iff (a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)) (by simp [G])

lemma nb0 : Finset.univ.filter (G.Adj 0) = {4, 5, 6} := by decide
lemma nb1 : Finset.univ.filter (G.Adj 1) = {3, 4, 5} := by decide
lemma nb2 : Finset.univ.filter (G.Adj 2) = {3, 4, 5} := by decide
lemma nb3 : Finset.univ.filter (G.Adj 3) = {1, 2, 6} := by decide
lemma nb4 : Finset.univ.filter (G.Adj 4) = {0, 1, 2} := by decide
lemma nb5 : Finset.univ.filter (G.Adj 5) = {0, 1, 2} := by decide
lemma nb6 : Finset.univ.filter (G.Adj 6) = {0, 3, 11} := by decide
lemma nb7 : Finset.univ.filter (G.Adj 7) = {9, 10, 11} := by decide
lemma nb8 : Finset.univ.filter (G.Adj 8) = {9, 10, 11} := by decide
lemma nb9 : Finset.univ.filter (G.Adj 9) = {7, 8, 10} := by decide
lemma nb10 : Finset.univ.filter (G.Adj 10) = {7, 8, 9} := by decide
lemma nb11 : Finset.univ.filter (G.Adj 11) = {6, 7, 8} := by decide

lemma cubic : ∀ v, G.degree v = 3 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  revert v
  decide

lemma reach_inv {V : Type} {H : SimpleGraph V} (S : V → Prop)
    (hS : ∀ a b, H.Adj a b → (S a ↔ S b)) {u v : V} (h : H.Reachable u v) : S u ↔ S v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Iff.rfl
  | cons hadj _ ih => exact (hS _ _ hadj).trans ih

lemma bridge : G.IsBridge s(6, 11) := by
  rw [SimpleGraph.isBridge_iff]
  intro h
  have hS : ∀ a b : Fin 12, (G.deleteEdges {s(6, 11)}).Adj a b → (a.val ≤ 6 ↔ b.val ≤ 6) := by
    intro a b hab
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hab
    revert a b
    decide
  have := reach_inv (fun x : Fin 12 => x.val ≤ 6) hS h
  simp at this

lemma notHam : ¬ G.IsHamiltonian := bridge.not_isHamiltonian

lemma card3 {x y z : Fin 12} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (P : Fin 12 → Prop)
    [DecidablePred P] : (({x, y, z} : Finset (Fin 12)).filter P).card =
      (if P x then 1 else 0) + (if P y then 1 else 0) + (if P z then 1 else 0) := by
  rw [Finset.card_filter, Finset.sum_insert (by simp [hxy, hxz]),
    Finset.sum_insert (by simp [hyz]), Finset.sum_singleton]
  ring

lemma cardEq (c : Fin 12 → Bool) (v x y z : Fin 12)
    (hn : Finset.univ.filter (G.Adj v) = {x, y, z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (Finset.univ.filter (fun w => G.Adj v w ∧ c w = c v)).card =
      (if c x = c v then 1 else 0) + (if c y = c v then 1 else 0) +
        (if c z = c v then 1 else 0) := by
  rw [← Finset.filter_filter, hn, card3 hxy hxz hyz]

lemma cardNe (c : Fin 12 → Bool) (v x y z : Fin 12)
    (hn : Finset.univ.filter (G.Adj v) = {x, y, z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (Finset.univ.filter (fun w => G.Adj v w ∧ c w ≠ c v)).card =
      (if c x ≠ c v then 1 else 0) + (if c y ≠ c v then 1 else 0) +
        (if c z ≠ c v then 1 else 0) := by
  rw [← Finset.filter_filter, hn, card3 hxy hxz hyz]

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
lemma key : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool,
    ((if b4 = b0 then (1 : ℕ) else 0) + (if b5 = b0 then (1 : ℕ) else 0) + (if b6 = b0 then (1 : ℕ) else 0) ≤ (if b4 ≠ b0 then (1 : ℕ) else 0) + (if b5 ≠ b0 then (1 : ℕ) else 0) + (if b6 ≠ b0 then (1 : ℕ) else 0)) →
    ((if b3 = b1 then (1 : ℕ) else 0) + (if b4 = b1 then (1 : ℕ) else 0) + (if b5 = b1 then (1 : ℕ) else 0) ≤ (if b3 ≠ b1 then (1 : ℕ) else 0) + (if b4 ≠ b1 then (1 : ℕ) else 0) + (if b5 ≠ b1 then (1 : ℕ) else 0)) →
    ((if b3 = b2 then (1 : ℕ) else 0) + (if b4 = b2 then (1 : ℕ) else 0) + (if b5 = b2 then (1 : ℕ) else 0) ≤ (if b3 ≠ b2 then (1 : ℕ) else 0) + (if b4 ≠ b2 then (1 : ℕ) else 0) + (if b5 ≠ b2 then (1 : ℕ) else 0)) →
    ((if b1 = b3 then (1 : ℕ) else 0) + (if b2 = b3 then (1 : ℕ) else 0) + (if b6 = b3 then (1 : ℕ) else 0) ≤ (if b1 ≠ b3 then (1 : ℕ) else 0) + (if b2 ≠ b3 then (1 : ℕ) else 0) + (if b6 ≠ b3 then (1 : ℕ) else 0)) →
    ((if b0 = b4 then (1 : ℕ) else 0) + (if b1 = b4 then (1 : ℕ) else 0) + (if b2 = b4 then (1 : ℕ) else 0) ≤ (if b0 ≠ b4 then (1 : ℕ) else 0) + (if b1 ≠ b4 then (1 : ℕ) else 0) + (if b2 ≠ b4 then (1 : ℕ) else 0)) →
    ((if b0 = b5 then (1 : ℕ) else 0) + (if b1 = b5 then (1 : ℕ) else 0) + (if b2 = b5 then (1 : ℕ) else 0) ≤ (if b0 ≠ b5 then (1 : ℕ) else 0) + (if b1 ≠ b5 then (1 : ℕ) else 0) + (if b2 ≠ b5 then (1 : ℕ) else 0)) →
    ((if b0 = b6 then (1 : ℕ) else 0) + (if b3 = b6 then (1 : ℕ) else 0) + (if b11 = b6 then (1 : ℕ) else 0) ≤ (if b0 ≠ b6 then (1 : ℕ) else 0) + (if b3 ≠ b6 then (1 : ℕ) else 0) + (if b11 ≠ b6 then (1 : ℕ) else 0)) →
    ((if b9 = b7 then (1 : ℕ) else 0) + (if b10 = b7 then (1 : ℕ) else 0) + (if b11 = b7 then (1 : ℕ) else 0) ≤ (if b9 ≠ b7 then (1 : ℕ) else 0) + (if b10 ≠ b7 then (1 : ℕ) else 0) + (if b11 ≠ b7 then (1 : ℕ) else 0)) →
    ((if b9 = b8 then (1 : ℕ) else 0) + (if b10 = b8 then (1 : ℕ) else 0) + (if b11 = b8 then (1 : ℕ) else 0) ≤ (if b9 ≠ b8 then (1 : ℕ) else 0) + (if b10 ≠ b8 then (1 : ℕ) else 0) + (if b11 ≠ b8 then (1 : ℕ) else 0)) →
    ((if b7 = b9 then (1 : ℕ) else 0) + (if b8 = b9 then (1 : ℕ) else 0) + (if b10 = b9 then (1 : ℕ) else 0) ≤ (if b7 ≠ b9 then (1 : ℕ) else 0) + (if b8 ≠ b9 then (1 : ℕ) else 0) + (if b10 ≠ b9 then (1 : ℕ) else 0)) →
    ((if b7 = b10 then (1 : ℕ) else 0) + (if b8 = b10 then (1 : ℕ) else 0) + (if b9 = b10 then (1 : ℕ) else 0) ≤ (if b7 ≠ b10 then (1 : ℕ) else 0) + (if b8 ≠ b10 then (1 : ℕ) else 0) + (if b9 ≠ b10 then (1 : ℕ) else 0)) →
    ((if b6 = b11 then (1 : ℕ) else 0) + (if b7 = b11 then (1 : ℕ) else 0) + (if b8 = b11 then (1 : ℕ) else 0) ≤ (if b6 ≠ b11 then (1 : ℕ) else 0) + (if b7 ≠ b11 then (1 : ℕ) else 0) + (if b8 ≠ b11 then (1 : ℕ) else 0)) →
      (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = true ∧ b7 = true ∧ b8 = true ∧ b9 = false ∧ b10 = false ∧ b11 = false) ∨
      (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true ∧ b7 = true ∧ b8 = true ∧ b9 = false ∧ b10 = false ∧ b11 = false) ∨
      (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = true ∧ b10 = true ∧ b11 = true) ∨
      (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = false ∧ b7 = false ∧ b8 = false ∧ b9 = true ∧ b10 = true ∧ b11 = true) := by
  decide

lemma notImb : ¬ Imbalanced G := by
  rintro ⟨c, hu, hne⟩
  have h0 := hu 0
  rw [cardEq c 0 4 5 6 nb0 (by decide) (by decide) (by decide), cardNe c 0 4 5 6 nb0 (by decide) (by decide) (by decide)] at h0
  have h1 := hu 1
  rw [cardEq c 1 3 4 5 nb1 (by decide) (by decide) (by decide), cardNe c 1 3 4 5 nb1 (by decide) (by decide) (by decide)] at h1
  have h2 := hu 2
  rw [cardEq c 2 3 4 5 nb2 (by decide) (by decide) (by decide), cardNe c 2 3 4 5 nb2 (by decide) (by decide) (by decide)] at h2
  have h3 := hu 3
  rw [cardEq c 3 1 2 6 nb3 (by decide) (by decide) (by decide), cardNe c 3 1 2 6 nb3 (by decide) (by decide) (by decide)] at h3
  have h4 := hu 4
  rw [cardEq c 4 0 1 2 nb4 (by decide) (by decide) (by decide), cardNe c 4 0 1 2 nb4 (by decide) (by decide) (by decide)] at h4
  have h5 := hu 5
  rw [cardEq c 5 0 1 2 nb5 (by decide) (by decide) (by decide), cardNe c 5 0 1 2 nb5 (by decide) (by decide) (by decide)] at h5
  have h6 := hu 6
  rw [cardEq c 6 0 3 11 nb6 (by decide) (by decide) (by decide), cardNe c 6 0 3 11 nb6 (by decide) (by decide) (by decide)] at h6
  have h7 := hu 7
  rw [cardEq c 7 9 10 11 nb7 (by decide) (by decide) (by decide), cardNe c 7 9 10 11 nb7 (by decide) (by decide) (by decide)] at h7
  have h8 := hu 8
  rw [cardEq c 8 9 10 11 nb8 (by decide) (by decide) (by decide), cardNe c 8 9 10 11 nb8 (by decide) (by decide) (by decide)] at h8
  have h9 := hu 9
  rw [cardEq c 9 7 8 10 nb9 (by decide) (by decide) (by decide), cardNe c 9 7 8 10 nb9 (by decide) (by decide) (by decide)] at h9
  have h10 := hu 10
  rw [cardEq c 10 7 8 9 nb10 (by decide) (by decide) (by decide), cardNe c 10 7 8 9 nb10 (by decide) (by decide) (by decide)] at h10
  have h11 := hu 11
  rw [cardEq c 11 6 7 8 nb11 (by decide) (by decide) (by decide), cardNe c 11 6 7 8 nb11 (by decide) (by decide) (by decide)] at h11
  have hk := key (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) (c 11) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have hc : c = ![true, true, true, false, false, false, true, true, true, false, false, false] ∨ c = ![false, false, false, true, true, true, true, true, true, false, false, false] ∨ c = ![true, true, true, false, false, false, false, false, false, true, true, true] ∨ c = ![false, false, false, true, true, true, false, false, false, true, true, true] := by
    rcases hk with hk | hk | hk | hk
    · left; funext i; fin_cases i <;> simp_all
    · right; left; funext i; fin_cases i <;> simp_all
    · right; right; left; funext i; fin_cases i <;> simp_all
    · right; right; right; funext i; fin_cases i <;> simp_all
  rcases hc with rfl | rfl | rfl | rfl <;> exact hne (by decide)

theorem main_proof : ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → ¬ G.IsHamiltonian → Imbalanced G := by
  intro h
  exact notImb (h 12 G cubic notHam)

end OMA.Mo261026

theorem OMA.solution : type_of% @OMA.S_mo_261026.main := OMA.Mo261026.main_proof
