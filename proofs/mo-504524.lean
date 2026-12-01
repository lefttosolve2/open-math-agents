import OMAStatements.S_mo_504524
import Mathlib.Data.Finset.Sym

open OMA.S_mo_504524
open scoped symmDiff

namespace FourExample

abbrev V := Fin 4
abbrev E := EdgeFamily V
abbrev G : SimpleGraph V := ⊤

def tours : Finset (List V) :=
  {[0,1,2,3], [0,1,3,2], [0,2,1,3]}

def squares : Finset E := tours.image cycleEdges
def space : Finset E := insert ∅ squares
def square : E := cycleEdges [0,1,2,3]

lemma cubic (v : V) : (G.neighborSet v).ncard = 3 := by
  rw [SimpleGraph.neighborSet_top, Set.ncard_compl]
  simp [Nat.card_eq_fintype_card, V]

lemma tour_props : ∀ l ∈ tours, 3 ≤ l.length ∧ l.Nodup ∧
    ∀ e ∈ cycleEdges l, e ∈ G.edgeSet := by decide

lemma cycles : ∀ C ∈ squares, IsCycle G C := by
  intro C h
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨h₁, h₂, h₃⟩ := tour_props l hl
  exact ⟨l, h₁, h₂, rfl, h₃⟩

lemma pair_cover : ∀ x y : V, x ≠ y → ∃ C ∈ squares, s(x, y) ∈ C := by decide

lemma cover : ∀ e ∈ G.edgeSet, ∃ C ∈ squares, e ∈ C := by
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro h
    exact pair_cover x y h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma closed : ∀ A ∈ space, ∀ B ∈ space, A ∆ B ∈ space := by decide

lemma bound {C : E} (h : InClosure (↑squares) C) : C ∈ space :=
  h (↑space) (fun _ hx => Finset.mem_insert_of_mem hx)
    (Finset.mem_insert_self _ _) closed

lemma unions (C : E) (h : InClosure (↑squares) C) : IsDisjointUnion G C := by
  rcases Finset.mem_insert.mp (bound h) with rfl | hc
  · exact ⟨[], by simp, by simp, rfl⟩
  · exact ⟨[C], by simpa using cycles C hc, by simp, by simp⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma terms : ∀ C ∈ space,
    overlap C square ≤ overlap C square * (overlap C square - 1) := by decide

end FourExample

open FourExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504524.main) := by
  intro h
  obtain ⟨Ω, hΩ, hsum, hpoly⟩ :=
    h V G cubic (↑squares) cycles cover unions square (by decide : square ∈ squares)
      (by decide)
  have hle := Finset.sum_le_sum (s := Ω) (fun C hC => terms C (bound (hΩ C hC)))
  rw [hsum, hpoly] at hle
  exact (by decide : ¬ (2 : ℤ) ≤ 0) hle
