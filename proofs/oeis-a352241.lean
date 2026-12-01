import OMAStatements.S_oeis_a352241
import Mathlib

/-!
# Two finite counterexamples to the five formulas for black-square queens

Integer weights on rows, columns and diagonals give an upper bound because
a nonattacking placement uses each line at most once. The kernel checks every
black square against the weights and checks that the displayed placements attain
the resulting bounds. The 52-board is read from Andy Huchala's OEIS illustration,
reflected horizontally to match the zero-based color convention. The 57-board
was found by extending and repairing placements with CP-SAT.
-/
namespace OMA.BlackQueens
open OMA.S_oeis_a352241 Finset

lemma line_cap {α β : Type} [Fintype β] [DecidableEq β] (s : Finset α) (f : α → β)
    (w : β → ℕ) (h : Set.InjOn f (s : Set α)) :
    ∑ p ∈ s, w (f p) ≤ ∑ i, w i := by
  rw [← sum_image h]
  exact sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

theorem weighted_cap {n D : ℕ} (row col : Fin n → ℕ) (up down : Fin (2*n) → ℕ)
    (cover : ∀ p : Square n, (p.1.val+p.2.val)%2 = 0 →
      D ≤ row p.1 + col p.2 + up (sumLine p) + down (diffLine p))
    {s : Finset (Square n)} (hs : valid s) :
    s.card*D ≤ (∑ i, row i) + (∑ i, col i) + (∑ i, up i) + (∑ i, down i) := by
  obtain ⟨hb,hr,hc,hu,hd⟩ := hs
  have hl := sum_le_sum (s := s) (f := fun _ => D)
    (fun p hp => cover p (hb p hp))
  have h1 := line_cap s Prod.fst row hr
  have h2 := line_cap s Prod.snd col hc
  have h3 := line_cap s sumLine up hu
  have h4 := line_cap s diffLine down hd
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,sum_add_distrib] at hl
  omega

lemma valid_of_counts {n : ℕ} (s : Finset (Square n)) (k : ℕ) (hc : s.card=k)
    (h : (∀ p ∈ s, (p.1.val+p.2.val)%2=0) ∧
      (s.image Prod.fst).card=k ∧ (s.image Prod.snd).card=k ∧
      (s.image sumLine).card=k ∧ (s.image diffLine).card=k) : valid s := by
  obtain ⟨hb,h1,h2,h3,h4⟩ := h
  exact ⟨hb,injOn_of_card_image_eq (h1.trans hc.symm),injOn_of_card_image_eq (h2.trans hc.symm),
      injOn_of_card_image_eq (h3.trans hc.symm),injOn_of_card_image_eq (h4.trans hc.symm)⟩

private def row52 (i : Fin 52) : ℕ :=
  (#[3860, 3478, 3115, 2773, 2450, 2157, 1863, 1600, 1356, 1132, 927, 742, 577, 432, 306, 200, 114, 47, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, 114, 200, 306, 432, 577, 742, 927, 1132, 1356, 1600, 1863, 2157, 2450, 2773, 3115, 3478, 3860] : Array ℕ)[i.val]!

private def col52 (i : Fin 52) : ℕ :=
  (#[3860, 3478, 3115, 2773, 2450, 2157, 1863, 1600, 1356, 1132, 927, 742, 577, 432, 306, 200, 114, 47, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, 114, 200, 306, 432, 577, 742, 927, 1132, 1356, 1600, 1863, 2157, 2450, 2773, 3115, 3478, 3860] : Array ℕ)[i.val]!

private def up52 (i : Fin (2*52)) : ℕ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 567, 0, 1095, 0, 1583, 0, 2031, 0, 2440, 0, 2810, 0, 3140, 0, 3431, 0, 3692, 0, 3985, 0, 4278, 0, 4572, 0, 4887, 0, 5163, 0, 5400, 0, 5597, 0, 5755, 0, 5873, 0, 5952, 0, 5991, 0, 5991, 0, 5952, 0, 5873, 0, 5755, 0, 5597, 0, 5400, 0, 5163, 0, 4887, 0, 4572, 0, 4278, 0, 3985, 0, 3692, 0, 3431, 0, 3140, 0, 2810, 0, 2440, 0, 2031, 0, 1583, 0, 1095, 0, 567, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[i.val]!

private def down52 (i : Fin (2*52)) : ℕ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 548, 0, 1055, 0, 1523, 0, 1952, 0, 2342, 0, 2691, 0, 3002, 0, 3273, 0, 3566, 0, 3860, 0, 4153, 0, 4446, 0, 4742, 0, 4998, 0, 5215, 0, 5392, 0, 5530, 0, 5629, 0, 5688, 0, 5708, 0, 5688, 0, 5629, 0, 5530, 0, 5392, 0, 5215, 0, 4998, 0, 4742, 0, 4446, 0, 4153, 0, 3860, 0, 3566, 0, 3273, 0, 3002, 0, 2691, 0, 2342, 0, 1952, 0, 1523, 0, 1055, 0, 548, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[i.val]!

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cover52 : ∀ p : Square 52, (p.1.val+p.2.val)%2=0 →
    10000 ≤ row52 p.1 + col52 p.2 + up52 (sumLine p) + down52 (diffLine p) := by decide +kernel

set_option maxRecDepth 10000 in
private theorem cost52 : (∑ i, row52 i) + (∑ i, col52 i) +
    (∑ i, up52 i) + (∑ i, down52 i) = 409918 := by decide +kernel

set_option maxRecDepth 10000 in
theorem cap52 {s : Finset (Square 52)} (hs : valid s) : s.card ≤ 40 := by
  have h := weighted_cap row52 col52 up52 down52 cover52 hs
  have hh := h.trans_eq cost52
  clear h
  omega

private def placement52 : Finset (Square 52) :=
  ([(0,14), (1,23), (2,10), (3,15), (4,38), (5,25), (7,39), (8,48), (10,12), (11,41), (12,36), (13,7), (14,40), (15,51), (16,0), (17,45), (18,16), (20,8), (25,1), (27,5), (28,46), (31,47), (33,3), (34,6), (35,9), (36,2), (37,33), (38,42), (39,21), (40,50), (41,31), (43,49), (44,44), (45,37), (46,4), (47,11), (48,28), (49,35), (50,18), (51,13)] : List (Square 52)).toFinset

set_option maxRecDepth 10000 in
theorem exact52 : IsGreatest {k : ℕ | ∃ s : Finset (Square 52), valid s ∧ s.card=k} 40 := by
  constructor
  · exact ⟨placement52, valid_of_counts placement52 40 (by decide +kernel) (by decide +kernel), by decide +kernel⟩
  · rintro k ⟨s,hs,rfl⟩
    exact cap52 hs

end OMA.BlackQueens

namespace OMA.QueenMoments
open Finset OMA.S_oeis_a352241

end OMA.QueenMoments

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a352241.main) := by
  intro h
  have hx := (h 52 (by decide)).unique OMA.BlackQueens.exact52
  exact (by decide : OMA.S_oeis_a352241.proposed 52 ≠ 40) hx
