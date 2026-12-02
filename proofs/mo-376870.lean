import OMAStatements.S_mo_376870
import Mathlib.Tactic

namespace D8Mondrian
open OMA.S_mo_376870

lemma filter_eq_on {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a=q a) : l.filter p=l.filter q := by
  revert h
  induction l with
  | nil => intro h; rfl
  | cons a l ih =>
    intro h
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [List.filter_cons,ha,ht]

lemma decide_of_iff (p q : Prop) [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p=decide q := by
  by_cases hp : p
  · have hq := h.mp hp
    simp [hp,hq]
  · have hq : ¬ q := fun hq => hp (h.mpr hq)
    simp [hp,hq]

def tiles : List (ℕ × ℕ × ℕ × ℕ) := [(0,0,82,20),(0,20,2,100),(2,20,80,22),(26,88,70,32),(82,0,14,88),(2,42,24,78),(26,42,56,46),(96,0,8,94),(104,0,91,11),(104,11,19,83),(172,41,23,79),(96,94,76,26),(123,11,72,30),(123,41,49,53)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def bounds : ∀ t ∈ tiles,
    0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧ t.1+t.2.2.1 ≤ 195 ∧ t.2.1+t.2.2.2 ≤ 120 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def shapes : tiles.Pairwise (fun t u => ¬ TileCongruent t u) := by
  unfold TileCongruent
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def perimeter : ∀ t ∈ tiles, ∀ u ∈ tiles,
    t.2.2.1+t.2.2.2=u.2.2.1+u.2.2.2 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def column_0 : ∀ j < 120,
    (tiles.filter (fun t => decide (Covers t 0 j))).length=1 := by decide +kernel

lemma transport_0 (i : ℕ) (hlo : 0 ≤ i) (hhi : i < 2) (j : ℕ) :
    tiles.filter (fun t => decide (Covers t i j))=
      tiles.filter (fun t => decide (Covers t 0 j)) := by
  apply filter_eq_on
  intro t ht
  simp only [tiles,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply decide_of_iff
    simp only [Covers] <;> omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def column_1 : ∀ j < 120,
    (tiles.filter (fun t => decide (Covers t 2 j))).length=1 := by decide +kernel

lemma transport_1 (i : ℕ) (hlo : 2 ≤ i) (hhi : i < 26) (j : ℕ) :
    tiles.filter (fun t => decide (Covers t i j))=
      tiles.filter (fun t => decide (Covers t 2 j)) := by
  apply filter_eq_on
  intro t ht
  simp only [tiles,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply decide_of_iff
    simp only [Covers] <;> omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def column_2 : ∀ j < 120,
    (tiles.filter (fun t => decide (Covers t 26 j))).length=1 := by decide +kernel

lemma transport_2 (i : ℕ) (hlo : 26 ≤ i) (hhi : i < 82) (j : ℕ) :
    tiles.filter (fun t => decide (Covers t i j))=
      tiles.filter (fun t => decide (Covers t 26 j)) := by
  apply filter_eq_on
  intro t ht
  simp only [tiles,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply decide_of_iff
    simp only [Covers] <;> omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def column_3 : ∀ j < 120,
    (tiles.filter (fun t => decide (Covers t 82 j))).length=1 := by decide +kernel

lemma transport_3 (i : ℕ) (hlo : 82 ≤ i) (hhi : i < 96) (j : ℕ) :
    tiles.filter (fun t => decide (Covers t i j))=
      tiles.filter (fun t => decide (Covers t 82 j)) := by
  apply filter_eq_on
  intro t ht
  simp only [tiles,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply decide_of_iff
    simp only [Covers] <;> omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def column_4 : ∀ j < 120,
    (tiles.filter (fun t => decide (Covers t 96 j))).length=1 := by decide +kernel

lemma transport_4 (i : ℕ) (hlo : 96 ≤ i) (hhi : i < 104) (j : ℕ) :
    tiles.filter (fun t => decide (Covers t i j))=
      tiles.filter (fun t => decide (Covers t 96 j)) := by
  apply filter_eq_on
  intro t ht
  simp only [tiles,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply decide_of_iff
    simp only [Covers] <;> omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def column_5 : ∀ j < 120,
    (tiles.filter (fun t => decide (Covers t 104 j))).length=1 := by decide +kernel

lemma transport_5 (i : ℕ) (hlo : 104 ≤ i) (hhi : i < 123) (j : ℕ) :
    tiles.filter (fun t => decide (Covers t i j))=
      tiles.filter (fun t => decide (Covers t 104 j)) := by
  apply filter_eq_on
  intro t ht
  simp only [tiles,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply decide_of_iff
    simp only [Covers] <;> omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def column_6 : ∀ j < 120,
    (tiles.filter (fun t => decide (Covers t 123 j))).length=1 := by decide +kernel

lemma transport_6 (i : ℕ) (hlo : 123 ≤ i) (hhi : i < 172) (j : ℕ) :
    tiles.filter (fun t => decide (Covers t i j))=
      tiles.filter (fun t => decide (Covers t 123 j)) := by
  apply filter_eq_on
  intro t ht
  simp only [tiles,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply decide_of_iff
    simp only [Covers] <;> omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def column_7 : ∀ j < 120,
    (tiles.filter (fun t => decide (Covers t 172 j))).length=1 := by decide +kernel

lemma transport_7 (i : ℕ) (hlo : 172 ≤ i) (hhi : i < 195) (j : ℕ) :
    tiles.filter (fun t => decide (Covers t i j))=
      tiles.filter (fun t => decide (Covers t 172 j)) := by
  apply filter_eq_on
  intro t ht
  simp only [tiles,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply decide_of_iff
    simp only [Covers] <;> omega

lemma dissection : IsDissection 195 120 tiles := by
  refine ⟨bounds,?_⟩
  intro i hi j hj
  have hc : (0 ≤ i ∧ i < 2) ∨ (2 ≤ i ∧ i < 26) ∨ (26 ≤ i ∧ i < 82) ∨ (82 ≤ i ∧ i < 96) ∨ (96 ≤ i ∧ i < 104) ∨ (104 ≤ i ∧ i < 123) ∨ (123 ≤ i ∧ i < 172) ∨ (172 ≤ i ∧ i < 195) := by omega
  rcases hc with ⟨hlo,hhi⟩ | ⟨hlo,hhi⟩ | ⟨hlo,hhi⟩ | ⟨hlo,hhi⟩ | ⟨hlo,hhi⟩ | ⟨hlo,hhi⟩ | ⟨hlo,hhi⟩ | ⟨hlo,hhi⟩
  · rw [transport_0 i hlo hhi j]
    exact column_0 j hj
  · rw [transport_1 i hlo hhi j]
    exact column_1 j hj
  · rw [transport_2 i hlo hhi j]
    exact column_2 j hj
  · rw [transport_3 i hlo hhi j]
    exact column_3 j hj
  · rw [transport_4 i hlo hhi j]
    exact column_4 j hj
  · rw [transport_5 i hlo hhi j]
    exact column_5 j hj
  · rw [transport_6 i hlo hhi j]
    exact column_6 j hj
  · rw [transport_7 i hlo hhi j]
    exact column_7 j hj
end D8Mondrian

theorem OMA.solution : type_of% @OMA.S_mo_376870.main := by
  refine ⟨195,120,D8Mondrian.tiles,D8Mondrian.dissection,D8Mondrian.shapes,
    D8Mondrian.perimeter,?_,?_⟩
  · decide +kernel
  · decide +kernel
