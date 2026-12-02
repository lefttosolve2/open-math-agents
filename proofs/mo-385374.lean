import OMAStatements.S_mo_385374
import Mathlib

namespace D8SYT
open OMA.S_mo_385374

set_option maxHeartbeats 2000000 in
def cert_0_0 : List.Perm ((syt []).map comajS) ((syt []).map (fun w => comajN w + bStat [])) := by
  decide +kernel

lemma case_0 : ∀ lam ∈ partitions 0, List.Perm ((syt lam).map comajS) ((syt lam).map (fun w => comajN w + bStat lam)) := by
  intro lam hl
  change lam ∈ ([[]] : List (List ℕ)) at hl
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
  subst lam
  exact cert_0_0

set_option maxHeartbeats 2000000 in
def cert_1_0 : List.Perm ((syt [1]).map comajS) ((syt [1]).map (fun w => comajN w + bStat [1])) := by
  decide +kernel

lemma case_1 : ∀ lam ∈ partitions 1, List.Perm ((syt lam).map comajS) ((syt lam).map (fun w => comajN w + bStat lam)) := by
  intro lam hl
  change lam ∈ ([[1]] : List (List ℕ)) at hl
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
  subst lam
  exact cert_1_0

set_option maxHeartbeats 2000000 in
def cert_2_0 : List.Perm ((syt [1,1]).map comajS) ((syt [1,1]).map (fun w => comajN w + bStat [1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_2_1 : List.Perm ((syt [2]).map comajS) ((syt [2]).map (fun w => comajN w + bStat [2])) := by
  decide +kernel

lemma case_2 : ∀ lam ∈ partitions 2, List.Perm ((syt lam).map comajS) ((syt lam).map (fun w => comajN w + bStat lam)) := by
  intro lam hl
  change lam ∈ ([[1,1],[2]] : List (List ℕ)) at hl
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl
  · exact cert_2_0
  · exact cert_2_1

set_option maxHeartbeats 2000000 in
def cert_3_0 : List.Perm ((syt [1,1,1]).map comajS) ((syt [1,1,1]).map (fun w => comajN w + bStat [1,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_3_1 : List.Perm ((syt [2,1]).map comajS) ((syt [2,1]).map (fun w => comajN w + bStat [2,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_3_2 : List.Perm ((syt [3]).map comajS) ((syt [3]).map (fun w => comajN w + bStat [3])) := by
  decide +kernel

lemma case_3 : ∀ lam ∈ partitions 3, List.Perm ((syt lam).map comajS) ((syt lam).map (fun w => comajN w + bStat lam)) := by
  intro lam hl
  change lam ∈ ([[1,1,1],[2,1],[3]] : List (List ℕ)) at hl
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact cert_3_0
  · exact cert_3_1
  · exact cert_3_2

set_option maxHeartbeats 2000000 in
def cert_4_0 : List.Perm ((syt [1,1,1,1]).map comajS) ((syt [1,1,1,1]).map (fun w => comajN w + bStat [1,1,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_4_1 : List.Perm ((syt [2,1,1]).map comajS) ((syt [2,1,1]).map (fun w => comajN w + bStat [2,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_4_2 : List.Perm ((syt [2,2]).map comajS) ((syt [2,2]).map (fun w => comajN w + bStat [2,2])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_4_3 : List.Perm ((syt [3,1]).map comajS) ((syt [3,1]).map (fun w => comajN w + bStat [3,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_4_4 : List.Perm ((syt [4]).map comajS) ((syt [4]).map (fun w => comajN w + bStat [4])) := by
  decide +kernel

lemma case_4 : ∀ lam ∈ partitions 4, List.Perm ((syt lam).map comajS) ((syt lam).map (fun w => comajN w + bStat lam)) := by
  intro lam hl
  change lam ∈ ([[1,1,1,1],[2,1,1],[2,2],[3,1],[4]] : List (List ℕ)) at hl
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · exact cert_4_0
  · exact cert_4_1
  · exact cert_4_2
  · exact cert_4_3
  · exact cert_4_4

set_option maxHeartbeats 2000000 in
def cert_5_0 : List.Perm ((syt [1,1,1,1,1]).map comajS) ((syt [1,1,1,1,1]).map (fun w => comajN w + bStat [1,1,1,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_5_1 : List.Perm ((syt [2,1,1,1]).map comajS) ((syt [2,1,1,1]).map (fun w => comajN w + bStat [2,1,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_5_2 : List.Perm ((syt [2,2,1]).map comajS) ((syt [2,2,1]).map (fun w => comajN w + bStat [2,2,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_5_3 : List.Perm ((syt [3,1,1]).map comajS) ((syt [3,1,1]).map (fun w => comajN w + bStat [3,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_5_4 : List.Perm ((syt [3,2]).map comajS) ((syt [3,2]).map (fun w => comajN w + bStat [3,2])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_5_5 : List.Perm ((syt [4,1]).map comajS) ((syt [4,1]).map (fun w => comajN w + bStat [4,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_5_6 : List.Perm ((syt [5]).map comajS) ((syt [5]).map (fun w => comajN w + bStat [5])) := by
  decide +kernel

lemma case_5 : ∀ lam ∈ partitions 5, List.Perm ((syt lam).map comajS) ((syt lam).map (fun w => comajN w + bStat lam)) := by
  intro lam hl
  change lam ∈ ([[1,1,1,1,1],[2,1,1,1],[2,2,1],[3,1,1],[3,2],[4,1],[5]] : List (List ℕ)) at hl
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_5_0
  · exact cert_5_1
  · exact cert_5_2
  · exact cert_5_3
  · exact cert_5_4
  · exact cert_5_5
  · exact cert_5_6

set_option maxHeartbeats 2000000 in
def cert_6_0 : List.Perm ((syt [1,1,1,1,1,1]).map comajS) ((syt [1,1,1,1,1,1]).map (fun w => comajN w + bStat [1,1,1,1,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_6_1 : List.Perm ((syt [2,1,1,1,1]).map comajS) ((syt [2,1,1,1,1]).map (fun w => comajN w + bStat [2,1,1,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_6_2 : List.Perm ((syt [2,2,1,1]).map comajS) ((syt [2,2,1,1]).map (fun w => comajN w + bStat [2,2,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_6_3 : List.Perm ((syt [2,2,2]).map comajS) ((syt [2,2,2]).map (fun w => comajN w + bStat [2,2,2])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_6_4 : List.Perm ((syt [3,1,1,1]).map comajS) ((syt [3,1,1,1]).map (fun w => comajN w + bStat [3,1,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_6_5 : List.Perm ((syt [3,2,1]).map comajS) ((syt [3,2,1]).map (fun w => comajN w + bStat [3,2,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_6_6 : List.Perm ((syt [3,3]).map comajS) ((syt [3,3]).map (fun w => comajN w + bStat [3,3])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_6_7 : List.Perm ((syt [4,1,1]).map comajS) ((syt [4,1,1]).map (fun w => comajN w + bStat [4,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_6_8 : List.Perm ((syt [4,2]).map comajS) ((syt [4,2]).map (fun w => comajN w + bStat [4,2])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_6_9 : List.Perm ((syt [5,1]).map comajS) ((syt [5,1]).map (fun w => comajN w + bStat [5,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_6_10 : List.Perm ((syt [6]).map comajS) ((syt [6]).map (fun w => comajN w + bStat [6])) := by
  decide +kernel

lemma case_6 : ∀ lam ∈ partitions 6, List.Perm ((syt lam).map comajS) ((syt lam).map (fun w => comajN w + bStat lam)) := by
  intro lam hl
  change lam ∈ ([[1,1,1,1,1,1],[2,1,1,1,1],[2,2,1,1],[2,2,2],[3,1,1,1],[3,2,1],[3,3],[4,1,1],[4,2],[5,1],[6]] : List (List ℕ)) at hl
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_6_0
  · exact cert_6_1
  · exact cert_6_2
  · exact cert_6_3
  · exact cert_6_4
  · exact cert_6_5
  · exact cert_6_6
  · exact cert_6_7
  · exact cert_6_8
  · exact cert_6_9
  · exact cert_6_10

set_option maxHeartbeats 2000000 in
def cert_7_0 : List.Perm ((syt [1,1,1,1,1,1,1]).map comajS) ((syt [1,1,1,1,1,1,1]).map (fun w => comajN w + bStat [1,1,1,1,1,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_7_1 : List.Perm ((syt [2,1,1,1,1,1]).map comajS) ((syt [2,1,1,1,1,1]).map (fun w => comajN w + bStat [2,1,1,1,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_7_2 : List.Perm ((syt [2,2,1,1,1]).map comajS) ((syt [2,2,1,1,1]).map (fun w => comajN w + bStat [2,2,1,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_7_3 : List.Perm ((syt [2,2,2,1]).map comajS) ((syt [2,2,2,1]).map (fun w => comajN w + bStat [2,2,2,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_7_4 : List.Perm ((syt [3,1,1,1,1]).map comajS) ((syt [3,1,1,1,1]).map (fun w => comajN w + bStat [3,1,1,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_7_5 : List.Perm ((syt [3,2,1,1]).map comajS) ((syt [3,2,1,1]).map (fun w => comajN w + bStat [3,2,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_7_6 : List.Perm ((syt [3,2,2]).map comajS) ((syt [3,2,2]).map (fun w => comajN w + bStat [3,2,2])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_7_7 : List.Perm ((syt [3,3,1]).map comajS) ((syt [3,3,1]).map (fun w => comajN w + bStat [3,3,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_7_8 : List.Perm ((syt [4,1,1,1]).map comajS) ((syt [4,1,1,1]).map (fun w => comajN w + bStat [4,1,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_7_9 : List.Perm ((syt [4,2,1]).map comajS) ((syt [4,2,1]).map (fun w => comajN w + bStat [4,2,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_7_10 : List.Perm ((syt [4,3]).map comajS) ((syt [4,3]).map (fun w => comajN w + bStat [4,3])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_7_11 : List.Perm ((syt [5,1,1]).map comajS) ((syt [5,1,1]).map (fun w => comajN w + bStat [5,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_7_12 : List.Perm ((syt [5,2]).map comajS) ((syt [5,2]).map (fun w => comajN w + bStat [5,2])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_7_13 : List.Perm ((syt [6,1]).map comajS) ((syt [6,1]).map (fun w => comajN w + bStat [6,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_7_14 : List.Perm ((syt [7]).map comajS) ((syt [7]).map (fun w => comajN w + bStat [7])) := by
  decide +kernel

lemma case_7 : ∀ lam ∈ partitions 7, List.Perm ((syt lam).map comajS) ((syt lam).map (fun w => comajN w + bStat lam)) := by
  intro lam hl
  change lam ∈ ([[1,1,1,1,1,1,1],[2,1,1,1,1,1],[2,2,1,1,1],[2,2,2,1],[3,1,1,1,1],[3,2,1,1],[3,2,2],[3,3,1],[4,1,1,1],[4,2,1],[4,3],[5,1,1],[5,2],[6,1],[7]] : List (List ℕ)) at hl
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_7_0
  · exact cert_7_1
  · exact cert_7_2
  · exact cert_7_3
  · exact cert_7_4
  · exact cert_7_5
  · exact cert_7_6
  · exact cert_7_7
  · exact cert_7_8
  · exact cert_7_9
  · exact cert_7_10
  · exact cert_7_11
  · exact cert_7_12
  · exact cert_7_13
  · exact cert_7_14

set_option maxHeartbeats 2000000 in
def cert_8_0 : List.Perm ((syt [1,1,1,1,1,1,1,1]).map comajS) ((syt [1,1,1,1,1,1,1,1]).map (fun w => comajN w + bStat [1,1,1,1,1,1,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_8_1 : List.Perm ((syt [2,1,1,1,1,1,1]).map comajS) ((syt [2,1,1,1,1,1,1]).map (fun w => comajN w + bStat [2,1,1,1,1,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_8_2 : List.Perm ((syt [2,2,1,1,1,1]).map comajS) ((syt [2,2,1,1,1,1]).map (fun w => comajN w + bStat [2,2,1,1,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_8_3 : List.Perm ((syt [2,2,2,1,1]).map comajS) ((syt [2,2,2,1,1]).map (fun w => comajN w + bStat [2,2,2,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_8_4 : List.Perm ((syt [2,2,2,2]).map comajS) ((syt [2,2,2,2]).map (fun w => comajN w + bStat [2,2,2,2])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_8_5 : List.Perm ((syt [3,1,1,1,1,1]).map comajS) ((syt [3,1,1,1,1,1]).map (fun w => comajN w + bStat [3,1,1,1,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_8_6 : List.Perm ((syt [3,2,1,1,1]).map comajS) ((syt [3,2,1,1,1]).map (fun w => comajN w + bStat [3,2,1,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_8_7 : List.Perm ((syt [3,2,2,1]).map comajS) ((syt [3,2,2,1]).map (fun w => comajN w + bStat [3,2,2,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_8_8 : List.Perm ((syt [3,3,1,1]).map comajS) ((syt [3,3,1,1]).map (fun w => comajN w + bStat [3,3,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_8_9 : List.Perm ((syt [3,3,2]).map comajS) ((syt [3,3,2]).map (fun w => comajN w + bStat [3,3,2])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_8_10 : List.Perm ((syt [4,1,1,1,1]).map comajS) ((syt [4,1,1,1,1]).map (fun w => comajN w + bStat [4,1,1,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_8_11 : List.Perm ((syt [4,2,1,1]).map comajS) ((syt [4,2,1,1]).map (fun w => comajN w + bStat [4,2,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_8_12 : List.Perm ((syt [4,2,2]).map comajS) ((syt [4,2,2]).map (fun w => comajN w + bStat [4,2,2])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_8_13 : List.Perm ((syt [4,3,1]).map comajS) ((syt [4,3,1]).map (fun w => comajN w + bStat [4,3,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_8_14 : List.Perm ((syt [4,4]).map comajS) ((syt [4,4]).map (fun w => comajN w + bStat [4,4])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_8_15 : List.Perm ((syt [5,1,1,1]).map comajS) ((syt [5,1,1,1]).map (fun w => comajN w + bStat [5,1,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_8_16 : List.Perm ((syt [5,2,1]).map comajS) ((syt [5,2,1]).map (fun w => comajN w + bStat [5,2,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_8_17 : List.Perm ((syt [5,3]).map comajS) ((syt [5,3]).map (fun w => comajN w + bStat [5,3])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_8_18 : List.Perm ((syt [6,1,1]).map comajS) ((syt [6,1,1]).map (fun w => comajN w + bStat [6,1,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_8_19 : List.Perm ((syt [6,2]).map comajS) ((syt [6,2]).map (fun w => comajN w + bStat [6,2])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_8_20 : List.Perm ((syt [7,1]).map comajS) ((syt [7,1]).map (fun w => comajN w + bStat [7,1])) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
def cert_8_21 : List.Perm ((syt [8]).map comajS) ((syt [8]).map (fun w => comajN w + bStat [8])) := by
  decide +kernel

lemma case_8 : ∀ lam ∈ partitions 8, List.Perm ((syt lam).map comajS) ((syt lam).map (fun w => comajN w + bStat lam)) := by
  intro lam hl
  change lam ∈ ([[1,1,1,1,1,1,1,1],[2,1,1,1,1,1,1],[2,2,1,1,1,1],[2,2,2,1,1],[2,2,2,2],[3,1,1,1,1,1],[3,2,1,1,1],[3,2,2,1],[3,3,1,1],[3,3,2],[4,1,1,1,1],[4,2,1,1],[4,2,2],[4,3,1],[4,4],[5,1,1,1],[5,2,1],[5,3],[6,1,1],[6,2],[7,1],[8]] : List (List ℕ)) at hl
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_8_0
  · exact cert_8_1
  · exact cert_8_2
  · exact cert_8_3
  · exact cert_8_4
  · exact cert_8_5
  · exact cert_8_6
  · exact cert_8_7
  · exact cert_8_8
  · exact cert_8_9
  · exact cert_8_10
  · exact cert_8_11
  · exact cert_8_12
  · exact cert_8_13
  · exact cert_8_14
  · exact cert_8_15
  · exact cert_8_16
  · exact cert_8_17
  · exact cert_8_18
  · exact cert_8_19
  · exact cert_8_20
  · exact cert_8_21

lemma full : ∀ n ≤ 8, ∀ lam ∈ partitions n, List.Perm ((syt lam).map comajS) ((syt lam).map (fun w => comajN w + bStat lam)) := by
  intro n hn
  interval_cases n
  · exact case_0
  · exact case_1
  · exact case_2
  · exact case_3
  · exact case_4
  · exact case_5
  · exact case_6
  · exact case_7
  · exact case_8
end D8SYT

theorem OMA.solution : type_of% @OMA.S_mo_385374.main := D8SYT.full
