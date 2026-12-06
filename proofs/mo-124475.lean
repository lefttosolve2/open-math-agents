import OMAStatements.S_mo_124475
import Mathlib

namespace OMA.P124475

open OMA.S_mo_124475

def allLists : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n + 1, m => (List.range m).flatMap (fun x => (allLists n m).map (fun l => x :: l))

theorem mem_all : ∀ (a : List ℕ) (n m : ℕ), a.length = n → (∀ x ∈ a, x < m) →
    a ∈ allLists n m := by
  intro a
  induction a with
  | nil =>
    intro n m hl _
    subst hl
    simp [allLists]
  | cons x t ih =>
    intro n m hl ha
    cases n with
    | zero => simp at hl
    | succ k =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [allLists, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨x, ha x (by simp), t, ih k m hl (fun y hy => ha y (by simp [hy])), rfl⟩

theorem check : ∀ n < 6, (allLists n n).all (fun a => reform n a == classical n a) = true := by
  decide +kernel

theorem chk_0_0 : (allLists 4 6).all (fun t => reform 6 (0 :: 0 :: t) == classical 6 (0 :: 0 :: t)) = true := by
  decide +kernel

theorem chk_0_1 : (allLists 4 6).all (fun t => reform 6 (0 :: 1 :: t) == classical 6 (0 :: 1 :: t)) = true := by
  decide +kernel

theorem chk_0_2 : (allLists 4 6).all (fun t => reform 6 (0 :: 2 :: t) == classical 6 (0 :: 2 :: t)) = true := by
  decide +kernel

theorem chk_0_3 : (allLists 4 6).all (fun t => reform 6 (0 :: 3 :: t) == classical 6 (0 :: 3 :: t)) = true := by
  decide +kernel

theorem chk_0_4 : (allLists 4 6).all (fun t => reform 6 (0 :: 4 :: t) == classical 6 (0 :: 4 :: t)) = true := by
  decide +kernel

theorem chk_0_5 : (allLists 4 6).all (fun t => reform 6 (0 :: 5 :: t) == classical 6 (0 :: 5 :: t)) = true := by
  decide +kernel

theorem chk_1_0 : (allLists 4 6).all (fun t => reform 6 (1 :: 0 :: t) == classical 6 (1 :: 0 :: t)) = true := by
  decide +kernel

theorem chk_1_1 : (allLists 4 6).all (fun t => reform 6 (1 :: 1 :: t) == classical 6 (1 :: 1 :: t)) = true := by
  decide +kernel

theorem chk_1_2 : (allLists 4 6).all (fun t => reform 6 (1 :: 2 :: t) == classical 6 (1 :: 2 :: t)) = true := by
  decide +kernel

theorem chk_1_3 : (allLists 4 6).all (fun t => reform 6 (1 :: 3 :: t) == classical 6 (1 :: 3 :: t)) = true := by
  decide +kernel

theorem chk_1_4 : (allLists 4 6).all (fun t => reform 6 (1 :: 4 :: t) == classical 6 (1 :: 4 :: t)) = true := by
  decide +kernel

theorem chk_1_5 : (allLists 4 6).all (fun t => reform 6 (1 :: 5 :: t) == classical 6 (1 :: 5 :: t)) = true := by
  decide +kernel

theorem chk_2_0 : (allLists 4 6).all (fun t => reform 6 (2 :: 0 :: t) == classical 6 (2 :: 0 :: t)) = true := by
  decide +kernel

theorem chk_2_1 : (allLists 4 6).all (fun t => reform 6 (2 :: 1 :: t) == classical 6 (2 :: 1 :: t)) = true := by
  decide +kernel

theorem chk_2_2 : (allLists 4 6).all (fun t => reform 6 (2 :: 2 :: t) == classical 6 (2 :: 2 :: t)) = true := by
  decide +kernel

theorem chk_2_3 : (allLists 4 6).all (fun t => reform 6 (2 :: 3 :: t) == classical 6 (2 :: 3 :: t)) = true := by
  decide +kernel

theorem chk_2_4 : (allLists 4 6).all (fun t => reform 6 (2 :: 4 :: t) == classical 6 (2 :: 4 :: t)) = true := by
  decide +kernel

theorem chk_2_5 : (allLists 4 6).all (fun t => reform 6 (2 :: 5 :: t) == classical 6 (2 :: 5 :: t)) = true := by
  decide +kernel

theorem chk_3_0 : (allLists 4 6).all (fun t => reform 6 (3 :: 0 :: t) == classical 6 (3 :: 0 :: t)) = true := by
  decide +kernel

theorem chk_3_1 : (allLists 4 6).all (fun t => reform 6 (3 :: 1 :: t) == classical 6 (3 :: 1 :: t)) = true := by
  decide +kernel

theorem chk_3_2 : (allLists 4 6).all (fun t => reform 6 (3 :: 2 :: t) == classical 6 (3 :: 2 :: t)) = true := by
  decide +kernel

theorem chk_3_3 : (allLists 4 6).all (fun t => reform 6 (3 :: 3 :: t) == classical 6 (3 :: 3 :: t)) = true := by
  decide +kernel

theorem chk_3_4 : (allLists 4 6).all (fun t => reform 6 (3 :: 4 :: t) == classical 6 (3 :: 4 :: t)) = true := by
  decide +kernel

theorem chk_3_5 : (allLists 4 6).all (fun t => reform 6 (3 :: 5 :: t) == classical 6 (3 :: 5 :: t)) = true := by
  decide +kernel

theorem chk_4_0 : (allLists 4 6).all (fun t => reform 6 (4 :: 0 :: t) == classical 6 (4 :: 0 :: t)) = true := by
  decide +kernel

theorem chk_4_1 : (allLists 4 6).all (fun t => reform 6 (4 :: 1 :: t) == classical 6 (4 :: 1 :: t)) = true := by
  decide +kernel

theorem chk_4_2 : (allLists 4 6).all (fun t => reform 6 (4 :: 2 :: t) == classical 6 (4 :: 2 :: t)) = true := by
  decide +kernel

theorem chk_4_3 : (allLists 4 6).all (fun t => reform 6 (4 :: 3 :: t) == classical 6 (4 :: 3 :: t)) = true := by
  decide +kernel

theorem chk_4_4 : (allLists 4 6).all (fun t => reform 6 (4 :: 4 :: t) == classical 6 (4 :: 4 :: t)) = true := by
  decide +kernel

theorem chk_4_5 : (allLists 4 6).all (fun t => reform 6 (4 :: 5 :: t) == classical 6 (4 :: 5 :: t)) = true := by
  decide +kernel

theorem chk_5_0 : (allLists 4 6).all (fun t => reform 6 (5 :: 0 :: t) == classical 6 (5 :: 0 :: t)) = true := by
  decide +kernel

theorem chk_5_1 : (allLists 4 6).all (fun t => reform 6 (5 :: 1 :: t) == classical 6 (5 :: 1 :: t)) = true := by
  decide +kernel

theorem chk_5_2 : (allLists 4 6).all (fun t => reform 6 (5 :: 2 :: t) == classical 6 (5 :: 2 :: t)) = true := by
  decide +kernel

theorem chk_5_3 : (allLists 4 6).all (fun t => reform 6 (5 :: 3 :: t) == classical 6 (5 :: 3 :: t)) = true := by
  decide +kernel

theorem chk_5_4 : (allLists 4 6).all (fun t => reform 6 (5 :: 4 :: t) == classical 6 (5 :: 4 :: t)) = true := by
  decide +kernel

theorem chk_5_5 : (allLists 4 6).all (fun t => reform 6 (5 :: 5 :: t) == classical 6 (5 :: 5 :: t)) = true := by
  decide +kernel

theorem six : ∀ x < 6, ∀ y < 6, (allLists 4 6).all (fun t => reform 6 (x :: y :: t) == classical 6 (x :: y :: t)) = true := by
  intro x hx y hy
  interval_cases x <;> interval_cases y
  exacts [chk_0_0, chk_0_1, chk_0_2, chk_0_3, chk_0_4, chk_0_5, chk_1_0, chk_1_1, chk_1_2, chk_1_3, chk_1_4, chk_1_5, chk_2_0, chk_2_1, chk_2_2, chk_2_3, chk_2_4, chk_2_5, chk_3_0, chk_3_1, chk_3_2, chk_3_3, chk_3_4, chk_3_5, chk_4_0, chk_4_1, chk_4_2, chk_4_3, chk_4_4, chk_4_5, chk_5_0, chk_5_1, chk_5_2, chk_5_3, chk_5_4, chk_5_5]

end OMA.P124475

open OMA.S_mo_124475 OMA.P124475 in
theorem OMA.solution : type_of% @OMA.S_mo_124475.main := by
  intro n hn a hl ha
  by_cases h6 : n = 6
  · subst h6
    match a, hl, ha with
    | [], hl, _ => simp at hl
    | [_], hl, _ => simp at hl
    | x :: y :: t, hl, ha =>
      have hx : x < 6 := ha x (by simp)
      have hy : y < 6 := ha y (by simp)
      have ht : t ∈ allLists 4 6 := mem_all t 4 6 (by simpa using hl) (fun z hz => ha z (by simp [hz]))
      have h := six x hx y hy
      rw [List.all_eq_true] at h
      simpa using h t ht
  · have h := check n (by omega)
    rw [List.all_eq_true] at h
    have h2 := h a (mem_all a n n hl ha)
    simpa using h2
