import OMAStatements.S_mo_406762

open OMA.S_mo_406762

namespace OMA.X_mo_406762

def terms (r : ℕ) : List (ℕ × List ℤ) :=
  (partitions r).map fun t => (dim t, contents t)

lemma sum_terms (r : ℕ) (N : ℤ) :
    ((partitions r).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((terms r).map (fun t => (t.1 : ℤ) ^ 2 * (t.2.map (fun c => N + c)).prod)).sum := by
  simp only [terms, List.map_map, Function.comp_def]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma terms0 : terms 0 = [
  (1, [])] := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma terms1 : terms 1 = [
  (1, [0])] := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma terms2 : terms 2 = [
  (1, [0, -1]), (1, [0, 1])] := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma terms3 : terms 3 = [
  (1, [0, -1, -2]), (2, [0, 1, -1]), (1, [0, 1, 2])] := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma terms4 : terms 4 = [
  (1, [0, -1, -2, -3]), (3, [0, 1, -1, -2]), (2, [0, 1, -1, 0]), (3, [0, 1, 2, -1]), (1, [0, 1, 2, 3])] := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma terms5 : terms 5 = [
  (1, [0, -1, -2, -3, -4]), (4, [0, 1, -1, -2, -3]), (5, [0, 1, -1, 0, -2]), (6, [0, 1, 2, -1, -2]), (5, [0, 1, 2, -1, 0]), (4, [0, 1, 2, 3, -1]), (1, [0, 1, 2, 3, 4])] := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma terms6 : terms 6 = [
  (1, [0, -1, -2, -3, -4, -5]), (5, [0, 1, -1, -2, -3, -4]), (9, [0, 1, -1, 0, -2, -3]), (5, [0, 1, -1, 0, -2, -1]), (10, [0, 1, 2, -1, -2, -3]), (16, [0, 1, 2, -1, 0, -2]), (5, [0, 1, 2, -1, 0, 1]), (10, [0, 1, 2, 3, -1, -2]), (9, [0, 1, 2, 3, -1, 0]), (5, [0, 1, 2, 3, 4, -1]), (1, [0, 1, 2, 3, 4, 5])] := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma terms7 : terms 7 = [
  (1, [0, -1, -2, -3, -4, -5, -6]), (6, [0, 1, -1, -2, -3, -4, -5]), (14, [0, 1, -1, 0, -2, -3, -4]), (14, [0, 1, -1, 0, -2, -1, -3]), (15, [0, 1, 2, -1, -2, -3, -4]), (35, [0, 1, 2, -1, 0, -2, -3]), (21, [0, 1, 2, -1, 0, -2, -1]), (21, [0, 1, 2, -1, 0, 1, -2]), (20, [0, 1, 2, 3, -1, -2, -3]), (35, [0, 1, 2, 3, -1, 0, -2]), (14, [0, 1, 2, 3, -1, 0, 1]), (15, [0, 1, 2, 3, 4, -1, -2]), (14, [0, 1, 2, 3, 4, -1, 0]), (6, [0, 1, 2, 3, 4, 5, -1]), (1, [0, 1, 2, 3, 4, 5, 6])] := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma terms8 : terms 8 = [
  (1, [0, -1, -2, -3, -4, -5, -6, -7]), (7, [0, 1, -1, -2, -3, -4, -5, -6]), (20, [0, 1, -1, 0, -2, -3, -4, -5]), (28, [0, 1, -1, 0, -2, -1, -3, -4]), (14, [0, 1, -1, 0, -2, -1, -3, -2]), (21, [0, 1, 2, -1, -2, -3, -4, -5]), (64, [0, 1, 2, -1, 0, -2, -3, -4]), (70, [0, 1, 2, -1, 0, -2, -1, -3]), (56, [0, 1, 2, -1, 0, 1, -2, -3]), (42, [0, 1, 2, -1, 0, 1, -2, -1]), (35, [0, 1, 2, 3, -1, -2, -3, -4]), (90, [0, 1, 2, 3, -1, 0, -2, -3]), (56, [0, 1, 2, 3, -1, 0, -2, -1]), (70, [0, 1, 2, 3, -1, 0, 1, -2]), (14, [0, 1, 2, 3, -1, 0, 1, 2]), (35, [0, 1, 2, 3, 4, -1, -2, -3]), (64, [0, 1, 2, 3, 4, -1, 0, -2]), (28, [0, 1, 2, 3, 4, -1, 0, 1]), (21, [0, 1, 2, 3, 4, 5, -1, -2]), (20, [0, 1, 2, 3, 4, 5, -1, 0]), (7, [0, 1, 2, 3, 4, 5, 6, -1]), (1, [0, 1, 2, 3, 4, 5, 6, 7])] := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma terms9 : terms 9 = [
  (1, [0, -1, -2, -3, -4, -5, -6, -7, -8]), (8, [0, 1, -1, -2, -3, -4, -5, -6, -7]), (27, [0, 1, -1, 0, -2, -3, -4, -5, -6]), (48, [0, 1, -1, 0, -2, -1, -3, -4, -5]), (42, [0, 1, -1, 0, -2, -1, -3, -2, -4]), (28, [0, 1, 2, -1, -2, -3, -4, -5, -6]), (105, [0, 1, 2, -1, 0, -2, -3, -4, -5]), (162, [0, 1, 2, -1, 0, -2, -1, -3, -4]), (84, [0, 1, 2, -1, 0, -2, -1, -3, -2]), (120, [0, 1, 2, -1, 0, 1, -2, -3, -4]), (168, [0, 1, 2, -1, 0, 1, -2, -1, -3]), (42, [0, 1, 2, -1, 0, 1, -2, -1, 0]), (56, [0, 1, 2, 3, -1, -2, -3, -4, -5]), (189, [0, 1, 2, 3, -1, 0, -2, -3, -4]), (216, [0, 1, 2, 3, -1, 0, -2, -1, -3]), (216, [0, 1, 2, 3, -1, 0, 1, -2, -3]), (168, [0, 1, 2, 3, -1, 0, 1, -2, -1]), (84, [0, 1, 2, 3, -1, 0, 1, 2, -2]), (70, [0, 1, 2, 3, 4, -1, -2, -3, -4]), (189, [0, 1, 2, 3, 4, -1, 0, -2, -3]), (120, [0, 1, 2, 3, 4, -1, 0, -2, -1]), (162, [0, 1, 2, 3, 4, -1, 0, 1, -2]), (42, [0, 1, 2, 3, 4, -1, 0, 1, 2]), (56, [0, 1, 2, 3, 4, 5, -1, -2, -3]), (105, [0, 1, 2, 3, 4, 5, -1, 0, -2]), (48, [0, 1, 2, 3, 4, 5, -1, 0, 1]), (28, [0, 1, 2, 3, 4, 5, 6, -1, -2]), (27, [0, 1, 2, 3, 4, 5, 6, -1, 0]), (8, [0, 1, 2, 3, 4, 5, 6, 7, -1]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8])] := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma terms10 : terms 10 = [
  (1, [0, -1, -2, -3, -4, -5, -6, -7, -8, -9]), (9, [0, 1, -1, -2, -3, -4, -5, -6, -7, -8]), (35, [0, 1, -1, 0, -2, -3, -4, -5, -6, -7]), (75, [0, 1, -1, 0, -2, -1, -3, -4, -5, -6]), (90, [0, 1, -1, 0, -2, -1, -3, -2, -4, -5]), (42, [0, 1, -1, 0, -2, -1, -3, -2, -4, -3]), (36, [0, 1, 2, -1, -2, -3, -4, -5, -6, -7]), (160, [0, 1, 2, -1, 0, -2, -3, -4, -5, -6]), (315, [0, 1, 2, -1, 0, -2, -1, -3, -4, -5]), (288, [0, 1, 2, -1, 0, -2, -1, -3, -2, -4]), (225, [0, 1, 2, -1, 0, 1, -2, -3, -4, -5]), (450, [0, 1, 2, -1, 0, 1, -2, -1, -3, -4]), (252, [0, 1, 2, -1, 0, 1, -2, -1, -3, -2]), (210, [0, 1, 2, -1, 0, 1, -2, -1, 0, -3]), (84, [0, 1, 2, 3, -1, -2, -3, -4, -5, -6]), (350, [0, 1, 2, 3, -1, 0, -2, -3, -4, -5]), (567, [0, 1, 2, 3, -1, 0, -2, -1, -3, -4]), (300, [0, 1, 2, 3, -1, 0, -2, -1, -3, -2]), (525, [0, 1, 2, 3, -1, 0, 1, -2, -3, -4]), (768, [0, 1, 2, 3, -1, 0, 1, -2, -1, -3]), (210, [0, 1, 2, 3, -1, 0, 1, -2, -1, 0]), (300, [0, 1, 2, 3, -1, 0, 1, 2, -2, -3]), (252, [0, 1, 2, 3, -1, 0, 1, 2, -2, -1]), (126, [0, 1, 2, 3, 4, -1, -2, -3, -4, -5]), (448, [0, 1, 2, 3, 4, -1, 0, -2, -3, -4]), (525, [0, 1, 2, 3, 4, -1, 0, -2, -1, -3]), (567, [0, 1, 2, 3, 4, -1, 0, 1, -2, -3]), (450, [0, 1, 2, 3, 4, -1, 0, 1, -2, -1]), (288, [0, 1, 2, 3, 4, -1, 0, 1, 2, -2]), (42, [0, 1, 2, 3, 4, -1, 0, 1, 2, 3]), (126, [0, 1, 2, 3, 4, 5, -1, -2, -3, -4]), (350, [0, 1, 2, 3, 4, 5, -1, 0, -2, -3]), (225, [0, 1, 2, 3, 4, 5, -1, 0, -2, -1]), (315, [0, 1, 2, 3, 4, 5, -1, 0, 1, -2]), (90, [0, 1, 2, 3, 4, 5, -1, 0, 1, 2]), (84, [0, 1, 2, 3, 4, 5, 6, -1, -2, -3]), (160, [0, 1, 2, 3, 4, 5, 6, -1, 0, -2]), (75, [0, 1, 2, 3, 4, 5, 6, -1, 0, 1]), (36, [0, 1, 2, 3, 4, 5, 6, 7, -1, -2]), (35, [0, 1, 2, 3, 4, 5, 6, 7, -1, 0]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, -1]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])] := by decide +kernel

end OMA.X_mo_406762

open OMA.X_mo_406762

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_406762.main := by
  intro r hr N
  rw [sum_terms]
  interval_cases r
  · rw [terms0]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil]
    norm_num <;> ring
  · rw [terms1]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil]
    norm_num <;> ring
  · rw [terms2]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil]
    norm_num <;> ring
  · rw [terms3]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil]
    norm_num <;> ring
  · rw [terms4]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil]
    norm_num <;> ring
  · rw [terms5]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil]
    norm_num <;> ring
  · rw [terms6]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil]
    norm_num <;> ring
  · rw [terms7]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil]
    norm_num <;> ring
  · rw [terms8]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil]
    norm_num <;> ring
  · rw [terms9]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil]
    norm_num <;> ring
  · rw [terms10]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil]
    norm_num <;> ring
