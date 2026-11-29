import OMAStatements.S_mo_406762
import Mathlib

namespace OMA.P406762

open OMA.S_mo_406762

theorem reshape (r : ℕ) (N : ℤ) :
    ((partitions r).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum =
      (((partitions r).map (fun t => (dim t, contents t))).map
        (fun p => ((p.1 : ℤ)) ^ 2 * (p.2.map (fun c => N + c)).prod)).sum := by
  simp [List.map_map, Function.comp_def]

theorem tab0 : (partitions 0).map (fun t => (dim t, contents t)) =
    ([(1, [])] : List (ℕ × List ℤ)) := by
  decide

theorem case0 (N : ℤ) :
    ((partitions 0).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((Nat.factorial 0 : ℕ) : ℤ) * N ^ 0 := by
  rw [reshape, tab0]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil]
  norm_num [Nat.factorial] <;> ring

theorem tab1 : (partitions 1).map (fun t => (dim t, contents t)) =
    ([(1, [0])] : List (ℕ × List ℤ)) := by
  decide

theorem case1 (N : ℤ) :
    ((partitions 1).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((Nat.factorial 1 : ℕ) : ℤ) * N ^ 1 := by
  rw [reshape, tab1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil]
  norm_num [Nat.factorial] <;> ring

theorem tab2 : (partitions 2).map (fun t => (dim t, contents t)) =
    ([(1, [0, (-1)]), (1, [0, 1])] : List (ℕ × List ℤ)) := by
  decide

theorem case2 (N : ℤ) :
    ((partitions 2).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((Nat.factorial 2 : ℕ) : ℤ) * N ^ 2 := by
  rw [reshape, tab2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil]
  norm_num [Nat.factorial] <;> ring

theorem tab3 : (partitions 3).map (fun t => (dim t, contents t)) =
    ([(1, [0, (-1), (-2)]), (2, [0, 1, (-1)]), (1, [0, 1, 2])] : List (ℕ × List ℤ)) := by
  decide

theorem case3 (N : ℤ) :
    ((partitions 3).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((Nat.factorial 3 : ℕ) : ℤ) * N ^ 3 := by
  rw [reshape, tab3]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil]
  norm_num [Nat.factorial] <;> ring

theorem tab4 : (partitions 4).map (fun t => (dim t, contents t)) =
    ([(1, [0, (-1), (-2), (-3)]), (3, [0, 1, (-1), (-2)]), (2, [0, 1, (-1), 0]), (3, [0, 1, 2, (-1)]), (1, [0, 1, 2, 3])] : List (ℕ × List ℤ)) := by
  decide

theorem case4 (N : ℤ) :
    ((partitions 4).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((Nat.factorial 4 : ℕ) : ℤ) * N ^ 4 := by
  rw [reshape, tab4]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil]
  norm_num [Nat.factorial] <;> ring

theorem tab5 : (partitions 5).map (fun t => (dim t, contents t)) =
    ([(1, [0, (-1), (-2), (-3), (-4)]), (4, [0, 1, (-1), (-2), (-3)]), (5, [0, 1, (-1), 0, (-2)]), (6, [0, 1, 2, (-1), (-2)]), (5, [0, 1, 2, (-1), 0]), (4, [0, 1, 2, 3, (-1)]), (1, [0, 1, 2, 3, 4])] : List (ℕ × List ℤ)) := by
  decide

theorem case5 (N : ℤ) :
    ((partitions 5).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((Nat.factorial 5 : ℕ) : ℤ) * N ^ 5 := by
  rw [reshape, tab5]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil]
  norm_num [Nat.factorial] <;> ring

theorem tab6 : (partitions 6).map (fun t => (dim t, contents t)) =
    ([(1, [0, (-1), (-2), (-3), (-4), (-5)]), (5, [0, 1, (-1), (-2), (-3), (-4)]), (9, [0, 1, (-1), 0, (-2), (-3)]), (5, [0, 1, (-1), 0, (-2), (-1)]), (10, [0, 1, 2, (-1), (-2), (-3)]), (16, [0, 1, 2, (-1), 0, (-2)]), (5, [0, 1, 2, (-1), 0, 1]), (10, [0, 1, 2, 3, (-1), (-2)]), (9, [0, 1, 2, 3, (-1), 0]), (5, [0, 1, 2, 3, 4, (-1)]), (1, [0, 1, 2, 3, 4, 5])] : List (ℕ × List ℤ)) := by
  decide

theorem case6 (N : ℤ) :
    ((partitions 6).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((Nat.factorial 6 : ℕ) : ℤ) * N ^ 6 := by
  rw [reshape, tab6]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil]
  norm_num [Nat.factorial] <;> ring

theorem tab7 : (partitions 7).map (fun t => (dim t, contents t)) =
    ([(1, [0, (-1), (-2), (-3), (-4), (-5), (-6)]), (6, [0, 1, (-1), (-2), (-3), (-4), (-5)]), (14, [0, 1, (-1), 0, (-2), (-3), (-4)]), (14, [0, 1, (-1), 0, (-2), (-1), (-3)]), (15, [0, 1, 2, (-1), (-2), (-3), (-4)]), (35, [0, 1, 2, (-1), 0, (-2), (-3)]), (21, [0, 1, 2, (-1), 0, (-2), (-1)]), (21, [0, 1, 2, (-1), 0, 1, (-2)]), (20, [0, 1, 2, 3, (-1), (-2), (-3)]), (35, [0, 1, 2, 3, (-1), 0, (-2)]), (14, [0, 1, 2, 3, (-1), 0, 1]), (15, [0, 1, 2, 3, 4, (-1), (-2)]), (14, [0, 1, 2, 3, 4, (-1), 0]), (6, [0, 1, 2, 3, 4, 5, (-1)]), (1, [0, 1, 2, 3, 4, 5, 6])] : List (ℕ × List ℤ)) := by
  decide

theorem case7 (N : ℤ) :
    ((partitions 7).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((Nat.factorial 7 : ℕ) : ℤ) * N ^ 7 := by
  rw [reshape, tab7]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil]
  norm_num [Nat.factorial] <;> ring

theorem tab8 : (partitions 8).map (fun t => (dim t, contents t)) =
    ([(1, [0, (-1), (-2), (-3), (-4), (-5), (-6), (-7)]), (7, [0, 1, (-1), (-2), (-3), (-4), (-5), (-6)]), (20, [0, 1, (-1), 0, (-2), (-3), (-4), (-5)]), (28, [0, 1, (-1), 0, (-2), (-1), (-3), (-4)]), (14, [0, 1, (-1), 0, (-2), (-1), (-3), (-2)]), (21, [0, 1, 2, (-1), (-2), (-3), (-4), (-5)]), (64, [0, 1, 2, (-1), 0, (-2), (-3), (-4)]), (70, [0, 1, 2, (-1), 0, (-2), (-1), (-3)]), (56, [0, 1, 2, (-1), 0, 1, (-2), (-3)]), (42, [0, 1, 2, (-1), 0, 1, (-2), (-1)]), (35, [0, 1, 2, 3, (-1), (-2), (-3), (-4)]), (90, [0, 1, 2, 3, (-1), 0, (-2), (-3)]), (56, [0, 1, 2, 3, (-1), 0, (-2), (-1)]), (70, [0, 1, 2, 3, (-1), 0, 1, (-2)]), (14, [0, 1, 2, 3, (-1), 0, 1, 2]), (35, [0, 1, 2, 3, 4, (-1), (-2), (-3)]), (64, [0, 1, 2, 3, 4, (-1), 0, (-2)]), (28, [0, 1, 2, 3, 4, (-1), 0, 1]), (21, [0, 1, 2, 3, 4, 5, (-1), (-2)]), (20, [0, 1, 2, 3, 4, 5, (-1), 0]), (7, [0, 1, 2, 3, 4, 5, 6, (-1)]), (1, [0, 1, 2, 3, 4, 5, 6, 7])] : List (ℕ × List ℤ)) := by
  decide

theorem case8 (N : ℤ) :
    ((partitions 8).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((Nat.factorial 8 : ℕ) : ℤ) * N ^ 8 := by
  rw [reshape, tab8]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil]
  norm_num [Nat.factorial] <;> ring

theorem tab9 : (partitions 9).map (fun t => (dim t, contents t)) =
    ([(1, [0, (-1), (-2), (-3), (-4), (-5), (-6), (-7), (-8)]), (8, [0, 1, (-1), (-2), (-3), (-4), (-5), (-6), (-7)]), (27, [0, 1, (-1), 0, (-2), (-3), (-4), (-5), (-6)]), (48, [0, 1, (-1), 0, (-2), (-1), (-3), (-4), (-5)]), (42, [0, 1, (-1), 0, (-2), (-1), (-3), (-2), (-4)]), (28, [0, 1, 2, (-1), (-2), (-3), (-4), (-5), (-6)]), (105, [0, 1, 2, (-1), 0, (-2), (-3), (-4), (-5)]), (162, [0, 1, 2, (-1), 0, (-2), (-1), (-3), (-4)]), (84, [0, 1, 2, (-1), 0, (-2), (-1), (-3), (-2)]), (120, [0, 1, 2, (-1), 0, 1, (-2), (-3), (-4)]), (168, [0, 1, 2, (-1), 0, 1, (-2), (-1), (-3)]), (42, [0, 1, 2, (-1), 0, 1, (-2), (-1), 0]), (56, [0, 1, 2, 3, (-1), (-2), (-3), (-4), (-5)]), (189, [0, 1, 2, 3, (-1), 0, (-2), (-3), (-4)]), (216, [0, 1, 2, 3, (-1), 0, (-2), (-1), (-3)]), (216, [0, 1, 2, 3, (-1), 0, 1, (-2), (-3)]), (168, [0, 1, 2, 3, (-1), 0, 1, (-2), (-1)]), (84, [0, 1, 2, 3, (-1), 0, 1, 2, (-2)]), (70, [0, 1, 2, 3, 4, (-1), (-2), (-3), (-4)]), (189, [0, 1, 2, 3, 4, (-1), 0, (-2), (-3)]), (120, [0, 1, 2, 3, 4, (-1), 0, (-2), (-1)]), (162, [0, 1, 2, 3, 4, (-1), 0, 1, (-2)]), (42, [0, 1, 2, 3, 4, (-1), 0, 1, 2]), (56, [0, 1, 2, 3, 4, 5, (-1), (-2), (-3)]), (105, [0, 1, 2, 3, 4, 5, (-1), 0, (-2)]), (48, [0, 1, 2, 3, 4, 5, (-1), 0, 1]), (28, [0, 1, 2, 3, 4, 5, 6, (-1), (-2)]), (27, [0, 1, 2, 3, 4, 5, 6, (-1), 0]), (8, [0, 1, 2, 3, 4, 5, 6, 7, (-1)]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8])] : List (ℕ × List ℤ)) := by
  decide

theorem case9 (N : ℤ) :
    ((partitions 9).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((Nat.factorial 9 : ℕ) : ℤ) * N ^ 9 := by
  rw [reshape, tab9]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil]
  norm_num [Nat.factorial] <;> ring

theorem tab10 : (partitions 10).map (fun t => (dim t, contents t)) =
    ([(1, [0, (-1), (-2), (-3), (-4), (-5), (-6), (-7), (-8), (-9)]), (9, [0, 1, (-1), (-2), (-3), (-4), (-5), (-6), (-7), (-8)]), (35, [0, 1, (-1), 0, (-2), (-3), (-4), (-5), (-6), (-7)]), (75, [0, 1, (-1), 0, (-2), (-1), (-3), (-4), (-5), (-6)]), (90, [0, 1, (-1), 0, (-2), (-1), (-3), (-2), (-4), (-5)]), (42, [0, 1, (-1), 0, (-2), (-1), (-3), (-2), (-4), (-3)]), (36, [0, 1, 2, (-1), (-2), (-3), (-4), (-5), (-6), (-7)]), (160, [0, 1, 2, (-1), 0, (-2), (-3), (-4), (-5), (-6)]), (315, [0, 1, 2, (-1), 0, (-2), (-1), (-3), (-4), (-5)]), (288, [0, 1, 2, (-1), 0, (-2), (-1), (-3), (-2), (-4)]), (225, [0, 1, 2, (-1), 0, 1, (-2), (-3), (-4), (-5)]), (450, [0, 1, 2, (-1), 0, 1, (-2), (-1), (-3), (-4)]), (252, [0, 1, 2, (-1), 0, 1, (-2), (-1), (-3), (-2)]), (210, [0, 1, 2, (-1), 0, 1, (-2), (-1), 0, (-3)]), (84, [0, 1, 2, 3, (-1), (-2), (-3), (-4), (-5), (-6)]), (350, [0, 1, 2, 3, (-1), 0, (-2), (-3), (-4), (-5)]), (567, [0, 1, 2, 3, (-1), 0, (-2), (-1), (-3), (-4)]), (300, [0, 1, 2, 3, (-1), 0, (-2), (-1), (-3), (-2)]), (525, [0, 1, 2, 3, (-1), 0, 1, (-2), (-3), (-4)]), (768, [0, 1, 2, 3, (-1), 0, 1, (-2), (-1), (-3)]), (210, [0, 1, 2, 3, (-1), 0, 1, (-2), (-1), 0]), (300, [0, 1, 2, 3, (-1), 0, 1, 2, (-2), (-3)]), (252, [0, 1, 2, 3, (-1), 0, 1, 2, (-2), (-1)]), (126, [0, 1, 2, 3, 4, (-1), (-2), (-3), (-4), (-5)]), (448, [0, 1, 2, 3, 4, (-1), 0, (-2), (-3), (-4)]), (525, [0, 1, 2, 3, 4, (-1), 0, (-2), (-1), (-3)]), (567, [0, 1, 2, 3, 4, (-1), 0, 1, (-2), (-3)]), (450, [0, 1, 2, 3, 4, (-1), 0, 1, (-2), (-1)]), (288, [0, 1, 2, 3, 4, (-1), 0, 1, 2, (-2)]), (42, [0, 1, 2, 3, 4, (-1), 0, 1, 2, 3]), (126, [0, 1, 2, 3, 4, 5, (-1), (-2), (-3), (-4)]), (350, [0, 1, 2, 3, 4, 5, (-1), 0, (-2), (-3)]), (225, [0, 1, 2, 3, 4, 5, (-1), 0, (-2), (-1)]), (315, [0, 1, 2, 3, 4, 5, (-1), 0, 1, (-2)]), (90, [0, 1, 2, 3, 4, 5, (-1), 0, 1, 2]), (84, [0, 1, 2, 3, 4, 5, 6, (-1), (-2), (-3)]), (160, [0, 1, 2, 3, 4, 5, 6, (-1), 0, (-2)]), (75, [0, 1, 2, 3, 4, 5, 6, (-1), 0, 1]), (36, [0, 1, 2, 3, 4, 5, 6, 7, (-1), (-2)]), (35, [0, 1, 2, 3, 4, 5, 6, 7, (-1), 0]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, (-1)]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])] : List (ℕ × List ℤ)) := by
  decide

theorem case10 (N : ℤ) :
    ((partitions 10).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((Nat.factorial 10 : ℕ) : ℤ) * N ^ 10 := by
  rw [reshape, tab10]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil]
  norm_num [Nat.factorial] <;> ring

end OMA.P406762

theorem OMA.solution : type_of% @OMA.S_mo_406762.main := by
  intro r hr N
  interval_cases r
  · exact OMA.P406762.case0 N
  · exact OMA.P406762.case1 N
  · exact OMA.P406762.case2 N
  · exact OMA.P406762.case3 N
  · exact OMA.P406762.case4 N
  · exact OMA.P406762.case5 N
  · exact OMA.P406762.case6 N
  · exact OMA.P406762.case7 N
  · exact OMA.P406762.case8 N
  · exact OMA.P406762.case9 N
  · exact OMA.P406762.case10 N
