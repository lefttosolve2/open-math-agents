import OMAReductions.R_oeis_a055190_R1

open OMA.S_oeis_a055190

namespace OMA.A055190Finite

private def initial : List ℕ := [0, 0, 0, 0, 1]

private def presentLabels (histogram : List ℕ) : List ℕ :=
  (List.range histogram.length).filter fun i => decide (0 < histogram.getD i 0)

private def emitted (histogram : List ℕ) : List ℕ :=
  (presentLabels histogram).flatMap fun i => [histogram.getD i 0, i]

private def nextHistogram (histogram : List ℕ) : List ℕ :=
  let segment := emitted histogram
  let size := max histogram.length (segment.max?.getD 0 + 1)
  (List.range size).map fun i => histogram.getD i 0 + segment.count i

private theorem mem_presentLabels {w histogram : List ℕ}
    (h : ∀ i, w.count i = histogram.getD i 0) (i : ℕ) :
    i ∈ presentLabels histogram ↔ i ∈ w := by
  simp only [presentLabels, List.mem_filter, List.mem_range, decide_eq_true_eq, ← h i]
  rw [← List.count_pos_iff]
  refine ⟨And.right, fun hi => ⟨?_, hi⟩⟩
  by_contra! hlen
  rw [h i, List.getD_eq_default histogram 0 hlen] at hi
  omega

private theorem emitted_perm {w histogram : List ℕ}
    (h : ∀ i, w.count i = histogram.getD i 0) : (nextSeg w).Perm (emitted histogram) := by
  have hl : (w.reverse.dedup.reverse).Nodup := List.nodup_reverse.mpr (List.nodup_dedup _)
  have hr : (presentLabels histogram).Nodup := List.nodup_range.filter _
  have hp : (w.reverse.dedup.reverse).Perm (presentLabels histogram) :=
    (List.perm_ext_iff_of_nodup hl hr).mpr fun i => by
      simpa only [List.mem_reverse, List.mem_dedup] using (mem_presentLabels h i).symm
  simpa only [nextSeg, emitted, ← h] using hp.flatMap_right (fun v => [w.count v, v])

private theorem nextHistogram_getD (histogram : List ℕ) (i : ℕ) :
    (nextHistogram histogram).getD i 0 =
      histogram.getD i 0 + (emitted histogram).count i := by
  let segment := emitted histogram
  let size := max histogram.length (segment.max?.getD 0 + 1)
  change ((List.range size).map fun j => histogram.getD j 0 + segment.count j).getD i 0 =
    histogram.getD i 0 + segment.count i
  by_cases hi : i < size
  · simp [List.getD_eq_getElem?_getD, List.getElem?_range hi]
  · have hsize : size ≤ i := Nat.le_of_not_gt hi
    have hlen : histogram.length ≤ i := (le_max_left _ _).trans hsize
    have hcount : segment.count i = 0 := List.count_eq_zero_of_not_mem fun hm => by
      have hmax := List.le_max?_getD_of_mem (k := 0) hm
      have hmax' : segment.max?.getD 0 + 1 ≤ i := (le_max_right _ _).trans hsize
      omega
    have hmap : ((List.range size).map fun j => histogram.getD j 0 + segment.count j).length ≤ i := by
      simpa using hsize
    rw [List.getD_eq_default _ 0 hmap, List.getD_eq_default histogram 0 hlen, hcount]

private theorem count_written (k i : ℕ) :
    (written k).count i = ((nextHistogram^[k]) initial).getD i 0 := by
  induction k generalizing i with
  | zero =>
    change ([4] : List ℕ).count i = initial.getD i 0
    by_cases hi : i < 5
    · interval_cases i <;> decide
    · rw [List.getD_eq_default initial 0 (by simpa [initial] using Nat.le_of_not_gt hi)]
      exact List.count_eq_zero_of_not_mem (by simp; omega)
  | succ k ih =>
    rw [written, List.count_append, Function.iterate_succ_apply', nextHistogram_getD]
    exact congrArg₂ (· + ·) (ih i) ((emitted_perm ih).count_eq i)

-- Each checkpoint is verified from the preceding histogram by four applications of the recurrence.

private def histogram4 : List ℕ :=
  [0, 6, 5, 3, 6, 1]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
private theorem step4 : (nextHistogram^[4]) initial = histogram4 := by
  decide

private def histogram8 : List ℕ :=
  [0, 14, 10, 10, 12, 9, 6, 5, 6, 3, 1, 0, 1]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
private theorem step8 : (nextHistogram^[4]) histogram4 = histogram8 := by
  decide

private def histogram12 : List ℕ :=
  [0, 25, 17, 17, 19, 17, 14, 12, 13, 9, 8, 6, 9, 4, 5, 4, 2, 3, 0, 2, 0, 0, 1]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
private theorem step12 : (nextHistogram^[4]) histogram8 = histogram12 := by
  decide

private def histogram16 : List ℕ :=
  [0, 36, 28, 24, 27, 24, 21, 22, 23, 17, 17, 11, 16, 11, 12, 9, 9, 11, 2, 10, 5, 3, 8, 1,
   3, 4, 1, 3, 0, 2, 0, 0, 1]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
private theorem step16 : (nextHistogram^[4]) histogram12 = histogram16 := by
  decide

private def histogram20 : List ℕ :=
  [0, 49, 40, 37, 34, 36, 32, 30, 30, 25, 25, 20, 25, 18, 20, 17, 16, 18, 8, 16, 11, 9, 16,
   8, 11, 10, 7, 9, 7, 7, 3, 3, 7, 0, 3, 1, 5, 0, 0, 0, 3, 0, 0, 2, 0, 0, 1]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
private theorem step20 : (nextHistogram^[4]) histogram16 = histogram20 := by
  decide

private def histogram24 : List ℕ :=
  [0, 63, 53, 50, 41, 46, 40, 44, 40, 36, 36, 30, 33, 26, 27, 24, 23, 27, 16, 25, 20, 16,
   22, 15, 16, 20, 12, 15, 13, 11, 10, 9, 12, 5, 9, 8, 10, 7, 4, 3, 8, 2, 4, 6, 3, 2, 6, 0,
   0, 4, 1, 0, 3, 0, 0, 2, 0, 0, 1]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
private theorem step24 : (nextHistogram^[4]) histogram20 = histogram24 := by
  decide

private def histogram28 : List ℕ :=
  [0, 77, 67, 62, 54, 61, 52, 54, 51, 47, 48, 40, 43, 37, 36, 32, 32, 35, 25, 30, 29, 23,
   29, 24, 24, 25, 19, 26, 22, 16, 16, 16, 19, 11, 15, 12, 17, 12, 8, 10, 14, 9, 9, 13, 9,
   7, 14, 0, 4, 11, 6, 1, 8, 5, 3, 6, 0, 4, 6, 2, 1, 0, 1, 4, 0, 0, 3, 0, 0, 2, 0, 0, 0, 0,
   1]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
private theorem step28 : (nextHistogram^[4]) histogram24 = histogram28 := by
  decide

private def histogram32 : List ℕ :=
  [0, 94, 82, 79, 67, 73, 64, 68, 62, 60, 61, 53, 54, 44, 46, 41, 44, 45, 34, 41, 35, 30,
   36, 33, 33, 32, 28, 32, 31, 24, 25, 25, 25, 17, 22, 17, 24, 19, 13, 19, 20, 14, 15, 20,
   13, 13, 19, 4, 9, 16, 13, 7, 13, 10, 10, 11, 5, 10, 11, 7, 8, 4, 7, 9, 2, 3, 8, 4, 0, 7,
   4, 0, 0, 3, 5, 0, 0, 4, 0, 1, 0, 0, 3, 0, 0, 0, 0, 2, 0, 0, 0, 1]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
private theorem step32 : (nextHistogram^[4]) histogram28 = histogram32 := by
  decide

private def histogram36 : List ℕ :=
  [0, 108, 94, 92, 81, 86, 78, 80, 79, 75, 74, 62, 67, 60, 58, 50, 52, 59, 41, 52, 46, 40,
   43, 42, 43, 41, 34, 40, 38, 33, 31, 34, 32, 26, 28, 26, 33, 24, 22, 29, 24, 21, 20, 26,
   19, 20, 25, 10, 16, 21, 18, 14, 18, 15, 16, 16, 12, 14, 16, 11, 15, 9, 12, 15, 7, 10, 13,
   9, 4, 13, 10, 0, 1, 11, 10, 1, 4, 8, 1, 7, 0, 0, 9, 3, 1, 3, 2, 7, 1, 0, 1, 5, 0, 0, 4,
   0, 0, 3, 0, 0, 2, 0, 0, 0, 0, 1]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
private theorem step36 : (nextHistogram^[4]) histogram32 = histogram36 := by
  decide

private def histogram40 : List ℕ :=
  [0, 127, 110, 109, 100, 99, 92, 92, 88, 87, 87, 74, 78, 76, 71, 67, 66, 71, 52, 61, 58,
   51, 53, 48, 55, 47, 46, 48, 44, 44, 39, 41, 40, 34, 39, 31, 41, 30, 30, 35, 32, 29, 27,
   36, 25, 27, 35, 15, 22, 27, 24, 20, 25, 19, 23, 21, 16, 20, 22, 16, 22, 15, 18, 20, 11,
   17, 18, 14, 10, 17, 16, 0, 7, 16, 15, 6, 8, 13, 6, 15, 4, 5, 16, 7, 8, 11, 7, 12, 7, 0,
   6, 10, 4, 0, 10, 0, 4, 8, 0, 0, 7, 0, 0, 2, 0, 6, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0,
   0, 0, 2, 0, 0, 1]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
private theorem step40 : (nextHistogram^[4]) histogram36 = histogram40 := by
  decide

private def histogram44 : List ℕ :=
  [0, 145, 129, 122, 114, 110, 105, 109, 102, 101, 100, 92, 91, 87, 79, 77, 79, 89, 66, 77,
   69, 64, 63, 58, 66, 58, 55, 58, 54, 52, 49, 50, 47, 40, 49, 41, 48, 37, 37, 43, 38, 37,
   35, 43, 34, 34, 42, 24, 30, 31, 32, 26, 32, 27, 28, 28, 20, 29, 28, 21, 29, 20, 23, 26,
   17, 23, 23, 19, 14, 21, 20, 6, 13, 21, 22, 13, 14, 18, 13, 20, 9, 10, 20, 14, 12, 15, 14,
   18, 13, 0, 10, 15, 11, 3, 14, 0, 8, 15, 4, 5, 13, 3, 1, 7, 0, 12, 1, 7, 8, 4, 5, 3, 0, 3,
   2, 0, 7, 2, 1, 0, 0, 6, 1, 0, 5, 0, 0, 4, 0, 0, 3, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
private theorem step44 : (nextHistogram^[4]) histogram40 = histogram44 := by
  decide

private def histogram48 : List ℕ :=
  [0, 164, 144, 141, 132, 126, 124, 127, 116, 114, 111, 101, 102, 101, 95, 96, 92, 102, 77,
   87, 82, 80, 77, 71, 77, 66, 69, 67, 64, 63, 60, 57, 60, 46, 60, 49, 56, 47, 48, 49, 45,
   44, 45, 53, 41, 39, 49, 31, 37, 39, 39, 32, 39, 33, 34, 34, 29, 35, 37, 26, 36, 26, 30,
   32, 23, 29, 30, 23, 22, 27, 25, 11, 17, 25, 30, 18, 18, 25, 18, 27, 15, 16, 24, 20, 16,
   20, 18, 23, 18, 4, 15, 22, 17, 9, 21, 3, 13, 20, 10, 9, 19, 8, 6, 13, 0, 19, 6, 12, 13,
   11, 10, 7, 2, 9, 8, 0, 11, 7, 7, 1, 0, 12, 6, 0, 10, 0, 0, 8, 3, 4, 8, 0, 0, 4, 0, 6, 1,
   2, 0, 0, 0, 6, 0, 0, 0, 4, 0, 0, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 1]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
private theorem step48 : (nextHistogram^[4]) histogram44 = histogram48 := by
  decide

private def histogram52 : List ℕ :=
  [0, 184, 161, 159, 147, 140, 139, 140, 134, 127, 130, 118, 119, 116, 108, 109, 101, 114,
   91, 103, 96, 95, 90, 83, 87, 80, 81, 78, 73, 75, 73, 68, 72, 54, 71, 58, 66, 56, 55, 62,
   54, 53, 52, 62, 48, 47, 59, 37, 44, 47, 46, 41, 46, 38, 42, 40, 37, 42, 42, 33, 43, 30,
   34, 41, 30, 36, 37, 29, 27, 33, 34, 16, 23, 30, 35, 23, 25, 32, 23, 33, 22, 21, 31, 26,
   20, 26, 24, 28, 22, 10, 21, 26, 22, 13, 25, 10, 19, 26, 15, 16, 23, 15, 12, 18, 0, 28,
   10, 16, 18, 17, 15, 13, 6, 14, 15, 3, 16, 11, 12, 5, 0, 18, 11, 0, 15, 4, 4, 14, 7, 9,
   13, 4, 4, 9, 0, 12, 5, 8, 1, 0, 2, 11, 0, 1, 4, 9, 0, 0, 3, 2, 0, 7, 2, 1, 0, 6, 0, 1, 0,
   5, 0, 0, 0, 0, 4, 0, 0, 0, 3, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
private theorem step52 : (nextHistogram^[4]) histogram48 = histogram52 := by
  decide

private def histogram56 : List ℕ :=
  [0, 209, 184, 178, 169, 160, 154, 157, 149, 143, 142, 132, 132, 130, 124, 126, 117, 130,
   108, 115, 107, 109, 101, 98, 97, 94, 97, 90, 86, 87, 85, 79, 84, 65, 82, 68, 76, 67, 63,
   72, 64, 60, 63, 73, 60, 53, 68, 48, 53, 55, 54, 46, 53, 45, 48, 46, 45, 48, 49, 40, 51,
   36, 42, 48, 37, 41, 45, 34, 33, 38, 41, 21, 28, 38, 41, 28, 31, 39, 30, 39, 30, 26, 37,
   33, 25, 31, 29, 33, 28, 16, 26, 32, 27, 18, 32, 17, 25, 30, 23, 20, 27, 22, 16, 24, 1,
   34, 15, 20, 24, 22, 19, 20, 10, 18, 20, 10, 22, 15, 18, 10, 4, 24, 16, 4, 19, 10, 8, 19,
   13, 15, 18, 9, 8, 14, 5, 16, 11, 12, 6, 5, 9, 15, 3, 6, 10, 14, 0, 4, 8, 6, 0, 13, 7, 5,
   3, 11, 0, 5, 2, 10, 0, 4, 0, 4, 8, 0, 3, 2, 7, 0, 0, 0, 2, 7, 0, 0, 0, 1, 5, 0, 0, 0, 0,
   0, 4, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
private theorem step56 : (nextHistogram^[4]) histogram52 = histogram56 := by
  decide

private theorem finalHistogram : (nextHistogram^[56]) initial = histogram56 := by
  change (nextHistogram^[4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4]) initial = histogram56
  simp only [Function.iterate_add_apply, step4, step8, step12, step16, step20, step24,
    step28, step32, step36, step40, step44, step48, step52, step56]

private theorem allPresent : ∀ i : Fin 146, 1 ≤ i.val → 0 < histogram56.getD i.val 0 := by
  decide

end OMA.A055190Finite

open OMA.A055190Finite

theorem OMA.solution : OMA.R_oeis_a055190_R1.H1 := by
  intro m hm hbound
  refine ⟨56, List.count_pos_iff.mp ?_⟩
  rw [count_written, finalHistogram]
  exact allPresent ⟨m, by omega⟩ hm
