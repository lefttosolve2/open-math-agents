import OMAStatements.S_arxiv_2312_17054

open OMA.S_arxiv_2312_17054

private def witness : Fin 3 → List ℕ :=
  ![[4, 4, 2, 2], [3, 3, 3, 3], List.replicate 12 1]

private theorem witnessParts :
    ∀ i, (witness i).sum = 12 ∧ (witness i).Pairwise (· ≥ ·) ∧
      ∀ r ∈ witness i, 0 < r ∧ r ≤ 4 := by
  intro i
  fin_cases i <;> simp [witness]

private abbrev order2 : ℕ := 2432902008176640000
private abbrev betas2 : List (List ℕ) := [[9, 8, 5, 4], [9, 8, 7, 2], [17, 4, 3, 2]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_1 : classSum order2 betas2 19 19 1 [1] = (12449327445930375000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_2 : classSum order2 betas2 19 18 2 [2] = (-1080385457391840600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_3_1 : classSum order2 betas2 18 16 1 [3, 1] = (9385620381397260000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_3_2 : classSum order2 betas2 18 15 2 [3, 2] = (-268425700460517600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_3_3 : classSum order2 betas2 18 14 3 [3, 3] = (1957505035617331200) := by
  decide +kernel

private theorem classSum2_3 : classSum order2 betas2 19 17 3 [3] = (11074699716554073600) := by
  change ([classSum order2 betas2 18 16 1 [3, 1],
    classSum order2 betas2 18 15 2 [3, 2],
    classSum order2 betas2 18 14 3 [3, 3]] : List ℤ).sum = _
  rw [classSum2_3_1, classSum2_3_2, classSum2_3_3]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_4_1 : classSum order2 betas2 18 15 1 [4, 1] = (-11907212688451080000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_4_2 : classSum order2 betas2 18 14 2 [4, 2] = (5390145713113761600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_4_3 : classSum order2 betas2 18 13 3 [4, 3] = (154931680224921600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_4_4_1 : classSum order2 betas2 17 11 1 [4, 4, 1] = (492445307554200000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_4_4_2 : classSum order2 betas2 17 10 2 [4, 4, 2] = (383236497844200000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_4_4_3 : classSum order2 betas2 17 9 3 [4, 4, 3] = (-60611360793984000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_4_4_4 : classSum order2 betas2 17 8 4 [4, 4, 4] = (114042281633280000) := by
  decide +kernel

private theorem classSum2_4_4 : classSum order2 betas2 18 12 4 [4, 4] = (929112726237696000) := by
  change ([classSum order2 betas2 17 11 1 [4, 4, 1],
    classSum order2 betas2 17 10 2 [4, 4, 2],
    classSum order2 betas2 17 9 3 [4, 4, 3],
    classSum order2 betas2 17 8 4 [4, 4, 4]] : List ℤ).sum = _
  rw [classSum2_4_4_1, classSum2_4_4_2, classSum2_4_4_3, classSum2_4_4_4]
  norm_num

private theorem classSum2_4 : classSum order2 betas2 19 16 4 [4] = (-5433022568874700800) := by
  change ([classSum order2 betas2 18 15 1 [4, 1],
    classSum order2 betas2 18 14 2 [4, 2],
    classSum order2 betas2 18 13 3 [4, 3],
    classSum order2 betas2 18 12 4 [4, 4]] : List ℤ).sum = _
  rw [classSum2_4_1, classSum2_4_2, classSum2_4_3, classSum2_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_5_1 : classSum order2 betas2 18 14 1 [5, 1] = (-519313642848000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_5_2 : classSum order2 betas2 18 13 2 [5, 2] = (-1088494357299148800) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_5_3 : classSum order2 betas2 18 12 3 [5, 3] = (1748279128000204800) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_5_4_1 : classSum order2 betas2 17 10 1 [5, 4, 1] = (-336847109639040000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_5_4_2 : classSum order2 betas2 17 9 2 [5, 4, 2] = (19242372281932800) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_5_4_3 : classSum order2 betas2 17 8 3 [5, 4, 3] = (-7940721832243200) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_5_4_4 : classSum order2 betas2 17 7 4 [5, 4, 4] = (4344467871744000) := by
  decide +kernel

private theorem classSum2_5_4 : classSum order2 betas2 18 11 4 [5, 4] = (-321200991317606400) := by
  change ([classSum order2 betas2 17 10 1 [5, 4, 1],
    classSum order2 betas2 17 9 2 [5, 4, 2],
    classSum order2 betas2 17 8 3 [5, 4, 3],
    classSum order2 betas2 17 7 4 [5, 4, 4]] : List ℤ).sum = _
  rw [classSum2_5_4_1, classSum2_5_4_2, classSum2_5_4_3, classSum2_5_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_5_5_1 : classSum order2 betas2 17 9 1 [5, 5, 1] = (1086116967936000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_5_5_2 : classSum order2 betas2 17 8 2 [5, 5, 2] = (-353156966107545600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_5_5_3 : classSum order2 betas2 17 7 3 [5, 5, 3] = (66422086572441600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_5_5_4 : classSum order2 betas2 17 6 4 [5, 5, 4] = (-48658040163532800) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_5_5_5 : classSum order2 betas2 17 5 5 [5, 5, 5] = (0) := by
  decide +kernel

private theorem classSum2_5_5 : classSum order2 betas2 18 10 5 [5, 5] = (750724048237363200) := by
  change ([classSum order2 betas2 17 9 1 [5, 5, 1],
    classSum order2 betas2 17 8 2 [5, 5, 2],
    classSum order2 betas2 17 7 3 [5, 5, 3],
    classSum order2 betas2 17 6 4 [5, 5, 4],
    classSum order2 betas2 17 5 5 [5, 5, 5]] : List ℤ).sum = _
  rw [classSum2_5_5_1, classSum2_5_5_2, classSum2_5_5_3, classSum2_5_5_4, classSum2_5_5_5]
  norm_num

private theorem classSum2_5 : classSum order2 betas2 19 15 5 [5] = (569994184772812800) := by
  change ([classSum order2 betas2 18 14 1 [5, 1],
    classSum order2 betas2 18 13 2 [5, 2],
    classSum order2 betas2 18 12 3 [5, 3],
    classSum order2 betas2 18 11 4 [5, 4],
    classSum order2 betas2 18 10 5 [5, 5]] : List ℤ).sum = _
  rw [classSum2_5_1, classSum2_5_2, classSum2_5_3, classSum2_5_4, classSum2_5_5]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_6_1 : classSum order2 betas2 18 13 1 [6, 1] = (-10280332873819008000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_6_2 : classSum order2 betas2 18 12 2 [6, 2] = (1431027266917248000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_6_3 : classSum order2 betas2 18 11 3 [6, 3] = (-66266543895552000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_6_4 : classSum order2 betas2 18 10 4 [6, 4] = (-5068545850368000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_6_5 : classSum order2 betas2 18 9 5 [6, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_6_6 : classSum order2 betas2 18 8 6 [6, 6] = (0) := by
  decide +kernel

private theorem classSum2_6 : classSum order2 betas2 19 14 6 [6] = (-8920640696647680000) := by
  change ([classSum order2 betas2 18 13 1 [6, 1],
    classSum order2 betas2 18 12 2 [6, 2],
    classSum order2 betas2 18 11 3 [6, 3],
    classSum order2 betas2 18 10 4 [6, 4],
    classSum order2 betas2 18 9 5 [6, 5],
    classSum order2 betas2 18 8 6 [6, 6]] : List ℤ).sum = _
  rw [classSum2_6_1, classSum2_6_2, classSum2_6_3, classSum2_6_4, classSum2_6_5, classSum2_6_6]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_7_1 : classSum order2 betas2 18 12 1 [7, 1] = (-141668761768934400) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_7_2 : classSum order2 betas2 18 11 2 [7, 2] = (-2290110478579123200) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_7_3 : classSum order2 betas2 18 10 3 [7, 3] = (-242675181497548800) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_7_4 : classSum order2 betas2 18 9 4 [7, 4] = (-217223393587200000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_7_5 : classSum order2 betas2 18 8 5 [7, 5] = (111218377516646400) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_7_6 : classSum order2 betas2 18 7 6 [7, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_7_7 : classSum order2 betas2 18 6 7 [7, 7] = (0) := by
  decide +kernel

private theorem classSum2_7 : classSum order2 betas2 19 13 7 [7] = (-2780459437916160000) := by
  change ([classSum order2 betas2 18 12 1 [7, 1],
    classSum order2 betas2 18 11 2 [7, 2],
    classSum order2 betas2 18 10 3 [7, 3],
    classSum order2 betas2 18 9 4 [7, 4],
    classSum order2 betas2 18 8 5 [7, 5],
    classSum order2 betas2 18 7 6 [7, 6],
    classSum order2 betas2 18 6 7 [7, 7]] : List ℤ).sum = _
  rw [classSum2_7_1, classSum2_7_2, classSum2_7_3, classSum2_7_4, classSum2_7_5, classSum2_7_6, classSum2_7_7]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_8_1 : classSum order2 betas2 18 11 1 [8, 1] = (-1011509280381600000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_8_2 : classSum order2 betas2 18 10 2 [8, 2] = (-832878237391200000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_8_3 : classSum order2 betas2 18 9 3 [8, 3] = (-56317176115200000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_8_4 : classSum order2 betas2 18 8 4 [8, 4] = (76028187755520000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_8_5 : classSum order2 betas2 18 7 5 [8, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_8_6 : classSum order2 betas2 18 6 6 [8, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_8_7 : classSum order2 betas2 18 5 7 [8, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_8_8 : classSum order2 betas2 18 4 8 [8, 8] = (0) := by
  decide +kernel

private theorem classSum2_8 : classSum order2 betas2 19 12 8 [8] = (-1824676506132480000) := by
  change ([classSum order2 betas2 18 11 1 [8, 1],
    classSum order2 betas2 18 10 2 [8, 2],
    classSum order2 betas2 18 9 3 [8, 3],
    classSum order2 betas2 18 8 4 [8, 4],
    classSum order2 betas2 18 7 5 [8, 5],
    classSum order2 betas2 18 6 6 [8, 6],
    classSum order2 betas2 18 5 7 [8, 7],
    classSum order2 betas2 18 4 8 [8, 8]] : List ℤ).sum = _
  rw [classSum2_8_1, classSum2_8_2, classSum2_8_3, classSum2_8_4, classSum2_8_5, classSum2_8_6, classSum2_8_7, classSum2_8_8]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_9_1 : classSum order2 betas2 18 10 1 [9, 1] = (1216853269632000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_9_2 : classSum order2 betas2 18 9 2 [9, 2] = (-302905954391040000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_9_3 : classSum order2 betas2 18 8 3 [9, 3] = (-35399367843840000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_9_4 : classSum order2 betas2 18 7 4 [9, 4] = (-67580611338240000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_9_5 : classSum order2 betas2 18 6 5 [9, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_9_6 : classSum order2 betas2 18 5 6 [9, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_9_7 : classSum order2 betas2 18 4 7 [9, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_9_8 : classSum order2 betas2 18 3 8 [9, 8] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_9_9 : classSum order2 betas2 18 2 9 [9, 9] = (0) := by
  decide +kernel

private theorem classSum2_9 : classSum order2 betas2 19 11 9 [9] = (810967336058880000) := by
  change ([classSum order2 betas2 18 10 1 [9, 1],
    classSum order2 betas2 18 9 2 [9, 2],
    classSum order2 betas2 18 8 3 [9, 3],
    classSum order2 betas2 18 7 4 [9, 4],
    classSum order2 betas2 18 6 5 [9, 5],
    classSum order2 betas2 18 5 6 [9, 6],
    classSum order2 betas2 18 4 7 [9, 7],
    classSum order2 betas2 18 3 8 [9, 8],
    classSum order2 betas2 18 2 9 [9, 9]] : List ℤ).sum = _
  rw [classSum2_9_1, classSum2_9_2, classSum2_9_3, classSum2_9_4, classSum2_9_5, classSum2_9_6, classSum2_9_7, classSum2_9_8, classSum2_9_9]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_10_1 : classSum order2 betas2 18 9 1 [10, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_10_2 : classSum order2 betas2 18 8 2 [10, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_10_3 : classSum order2 betas2 18 7 3 [10, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_10_4 : classSum order2 betas2 18 6 4 [10, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_10_5 : classSum order2 betas2 18 5 5 [10, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_10_6 : classSum order2 betas2 18 4 6 [10, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_10_7 : classSum order2 betas2 18 3 7 [10, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_10_8 : classSum order2 betas2 18 2 8 [10, 8] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_10_9 : classSum order2 betas2 18 1 9 [10, 9] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_10_10 : classSum order2 betas2 18 0 10 [10, 10] = (0) := by
  decide +kernel

private theorem classSum2_10 : classSum order2 betas2 19 10 10 [10] = (0) := by
  change ([classSum order2 betas2 18 9 1 [10, 1],
    classSum order2 betas2 18 8 2 [10, 2],
    classSum order2 betas2 18 7 3 [10, 3],
    classSum order2 betas2 18 6 4 [10, 4],
    classSum order2 betas2 18 5 5 [10, 5],
    classSum order2 betas2 18 4 6 [10, 6],
    classSum order2 betas2 18 3 7 [10, 7],
    classSum order2 betas2 18 2 8 [10, 8],
    classSum order2 betas2 18 1 9 [10, 9],
    classSum order2 betas2 18 0 10 [10, 10]] : List ℤ).sum = _
  rw [classSum2_10_1, classSum2_10_2, classSum2_10_3, classSum2_10_4, classSum2_10_5, classSum2_10_6, classSum2_10_7, classSum2_10_8, classSum2_10_9, classSum2_10_10]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_11_1 : classSum order2 betas2 18 8 1 [11, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_11_2 : classSum order2 betas2 18 7 2 [11, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_11_3 : classSum order2 betas2 18 6 3 [11, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_11_4 : classSum order2 betas2 18 5 4 [11, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_11_5 : classSum order2 betas2 18 4 5 [11, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_11_6 : classSum order2 betas2 18 3 6 [11, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_11_7 : classSum order2 betas2 18 2 7 [11, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_11_8 : classSum order2 betas2 18 1 8 [11, 8] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_11_9 : classSum order2 betas2 18 0 9 [11, 9] = (0) := by
  decide +kernel

private theorem classSum2_11 : classSum order2 betas2 19 9 11 [11] = (0) := by
  change ([classSum order2 betas2 18 8 1 [11, 1],
    classSum order2 betas2 18 7 2 [11, 2],
    classSum order2 betas2 18 6 3 [11, 3],
    classSum order2 betas2 18 5 4 [11, 4],
    classSum order2 betas2 18 4 5 [11, 5],
    classSum order2 betas2 18 3 6 [11, 6],
    classSum order2 betas2 18 2 7 [11, 7],
    classSum order2 betas2 18 1 8 [11, 8],
    classSum order2 betas2 18 0 9 [11, 9]] : List ℤ).sum = _
  rw [classSum2_11_1, classSum2_11_2, classSum2_11_3, classSum2_11_4, classSum2_11_5, classSum2_11_6, classSum2_11_7, classSum2_11_8, classSum2_11_9]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_12 : classSum order2 betas2 19 8 12 [12] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_13 : classSum order2 betas2 19 7 13 [13] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_14 : classSum order2 betas2 19 6 14 [14] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_15 : classSum order2 betas2 19 5 15 [15] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_16 : classSum order2 betas2 19 4 16 [16] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_17 : classSum order2 betas2 19 3 17 [17] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_18 : classSum order2 betas2 19 2 18 [18] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_19 : classSum order2 betas2 19 1 19 [19] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum2_20 : classSum order2 betas2 19 0 20 [20] = (0) := by
  decide +kernel

private theorem classSum2 : classSum order2 betas2 20 20 20 [] = (4865804016353280000) := by
  change ([classSum order2 betas2 19 19 1 [1],
    classSum order2 betas2 19 18 2 [2],
    classSum order2 betas2 19 17 3 [3],
    classSum order2 betas2 19 16 4 [4],
    classSum order2 betas2 19 15 5 [5],
    classSum order2 betas2 19 14 6 [6],
    classSum order2 betas2 19 13 7 [7],
    classSum order2 betas2 19 12 8 [8],
    classSum order2 betas2 19 11 9 [9],
    classSum order2 betas2 19 10 10 [10],
    classSum order2 betas2 19 9 11 [11],
    classSum order2 betas2 19 8 12 [12],
    classSum order2 betas2 19 7 13 [13],
    classSum order2 betas2 19 6 14 [14],
    classSum order2 betas2 19 5 15 [15],
    classSum order2 betas2 19 4 16 [16],
    classSum order2 betas2 19 3 17 [17],
    classSum order2 betas2 19 2 18 [18],
    classSum order2 betas2 19 1 19 [19],
    classSum order2 betas2 19 0 20 [20]] : List ℤ).sum = _
  rw [classSum2_1, classSum2_2, classSum2_3, classSum2_4, classSum2_5, classSum2_6, classSum2_7, classSum2_8, classSum2_9, classSum2_10, classSum2_11, classSum2_12, classSum2_13, classSum2_14, classSum2_15, classSum2_16, classSum2_17, classSum2_18, classSum2_19, classSum2_20]
  norm_num

private theorem coefficient₂ : shiftedCoefficient 4 3 witness 2 = 2 := by
  change ((classSum order2 betas2 20 20 20 [] : ℤ) : ℚ) / 2432902008176640000 = _
  rw [classSum2]
  norm_num

private abbrev order3 : ℕ := 620448401733239439360000
private abbrev betas3 : List (List ℕ) := [[10, 9, 6, 5], [10, 9, 8, 3], [18, 5, 4, 3]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_1 : classSum order3 betas3 23 23 1 [1] = (32782930959750145092318400) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_2 : classSum order3 betas3 23 22 2 [2] = (-21622830305520438177543360) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_3_1 : classSum order3 betas3 22 20 1 [3, 1] = (12650383457104916242720000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_3_2 : classSum order3 betas3 22 19 2 [3, 2] = (-2420996059343270905816320) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_3_3_1 : classSum order3 betas3 21 17 1 [3, 3, 1] = (3043838754885263138003200) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_3_3_2 : classSum order3 betas3 21 16 2 [3, 3, 2] = (-790828612582241025112320) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_3_3_3_1 : classSum order3 betas3 20 14 1 [3, 3, 3, 1] = (-2656509792203162255360) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_3_3_3_2 : classSum order3 betas3 20 13 2 [3, 3, 3, 2] = (-175790226698245929369600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_3_3_3_3 : classSum order3 betas3 20 12 3 [3, 3, 3, 3] = (-243566438305620535705600) := by
  decide +kernel

private theorem classSum3_3_3_3 : classSum order3 betas3 21 15 3 [3, 3, 3] = (-422013174796069627330560) := by
  change ([classSum order3 betas3 20 14 1 [3, 3, 3, 1],
    classSum order3 betas3 20 13 2 [3, 3, 3, 2],
    classSum order3 betas3 20 12 3 [3, 3, 3, 3]] : List ℤ).sum = _
  rw [classSum3_3_3_3_1, classSum3_3_3_3_2, classSum3_3_3_3_3]
  norm_num

private theorem classSum3_3_3 : classSum order3 betas3 22 18 3 [3, 3] = (1830996967506952485560320) := by
  change ([classSum order3 betas3 21 17 1 [3, 3, 1],
    classSum order3 betas3 21 16 2 [3, 3, 2],
    classSum order3 betas3 21 15 3 [3, 3, 3]] : List ℤ).sum = _
  rw [classSum3_3_3_1, classSum3_3_3_2, classSum3_3_3_3]
  norm_num

private theorem classSum3_3 : classSum order3 betas3 23 21 3 [3] = (12060384365268597822464000) := by
  change ([classSum order3 betas3 22 20 1 [3, 1],
    classSum order3 betas3 22 19 2 [3, 2],
    classSum order3 betas3 22 18 3 [3, 3]] : List ℤ).sum = _
  rw [classSum3_3_1, classSum3_3_2, classSum3_3_3]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_4_1 : classSum order3 betas3 22 19 1 [4, 1] = (-34806062060777799792000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_4_2 : classSum order3 betas3 22 18 2 [4, 2] = (20813407333055357718297600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_4_3_1 : classSum order3 betas3 21 16 1 [4, 3, 1] = (-834282311101191912960000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_4_3_2 : classSum order3 betas3 21 15 2 [4, 3, 2] = (316471621180369374720000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_4_3_3 : classSum order3 betas3 21 14 3 [4, 3, 3] = (-229582043987822862336000) := by
  decide +kernel

private theorem classSum3_4_3 : classSum order3 betas3 22 17 3 [4, 3] = (-747392733908645400576000) := by
  change ([classSum order3 betas3 21 16 1 [4, 3, 1],
    classSum order3 betas3 21 15 2 [4, 3, 2],
    classSum order3 betas3 21 14 3 [4, 3, 3]] : List ℤ).sum = _
  rw [classSum3_4_3_1, classSum3_4_3_2, classSum3_4_3_3]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_4_4_1 : classSum order3 betas3 21 15 1 [4, 4, 1] = (1466882630843599569600000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_4_4_2 : classSum order3 betas3 21 14 2 [4, 4, 2] = (183103225869026746483200) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_4_4_3 : classSum order3 betas3 21 13 3 [4, 4, 3] = (14891715324167038156800) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_4_4_4_1 : classSum order3 betas3 20 11 1 [4, 4, 4, 1] = (10706274194094775296000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_4_4_4_2 : classSum order3 betas3 20 10 2 [4, 4, 4, 2] = (-19323613107056434176000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_4_4_4_3 : classSum order3 betas3 20 9 3 [4, 4, 4, 3] = (15680479200549875712000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_4_4_4_4 : classSum order3 betas3 20 8 4 [4, 4, 4, 4] = (45806542159211817984000) := by
  decide +kernel

private theorem classSum3_4_4_4 : classSum order3 betas3 21 12 4 [4, 4, 4] = (52869682446800034816000) := by
  change ([classSum order3 betas3 20 11 1 [4, 4, 4, 1],
    classSum order3 betas3 20 10 2 [4, 4, 4, 2],
    classSum order3 betas3 20 9 3 [4, 4, 4, 3],
    classSum order3 betas3 20 8 4 [4, 4, 4, 4]] : List ℤ).sum = _
  rw [classSum3_4_4_4_1, classSum3_4_4_4_2, classSum3_4_4_4_3, classSum3_4_4_4_4]
  norm_num

private theorem classSum3_4_4 : classSum order3 betas3 22 16 4 [4, 4] = (1717747254483593389056000) := by
  change ([classSum order3 betas3 21 15 1 [4, 4, 1],
    classSum order3 betas3 21 14 2 [4, 4, 2],
    classSum order3 betas3 21 13 3 [4, 4, 3],
    classSum order3 betas3 21 12 4 [4, 4, 4]] : List ℤ).sum = _
  rw [classSum3_4_4_1, classSum3_4_4_2, classSum3_4_4_3, classSum3_4_4_4]
  norm_num

private theorem classSum3_4 : classSum order3 betas3 23 20 4 [4] = (-13022300207147494085222400) := by
  change ([classSum order3 betas3 22 19 1 [4, 1],
    classSum order3 betas3 22 18 2 [4, 2],
    classSum order3 betas3 22 17 3 [4, 3],
    classSum order3 betas3 22 16 4 [4, 4]] : List ℤ).sum = _
  rw [classSum3_4_1, classSum3_4_2, classSum3_4_3, classSum3_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_5_1 : classSum order3 betas3 22 18 1 [5, 1] = (-640055260166303107526400) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_5_2 : classSum order3 betas3 22 17 2 [5, 2] = (-4796742849969504314200320) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_5_3_1 : classSum order3 betas3 21 15 1 [5, 3, 1] = (2760824034749783882880000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_5_3_2 : classSum order3 betas3 21 14 2 [5, 3, 2] = (19416822992254447119360) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_5_3_3 : classSum order3 betas3 21 13 3 [5, 3, 3] = (229633935464886628515840) := by
  decide +kernel

private theorem classSum3_5_3 : classSum order3 betas3 22 16 3 [5, 3] = (3009874793206924958515200) := by
  change ([classSum order3 betas3 21 15 1 [5, 3, 1],
    classSum order3 betas3 21 14 2 [5, 3, 2],
    classSum order3 betas3 21 13 3 [5, 3, 3]] : List ℤ).sum = _
  rw [classSum3_5_3_1, classSum3_5_3_2, classSum3_5_3_3]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_5_4_1 : classSum order3 betas3 21 14 1 [5, 4, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_5_4_2 : classSum order3 betas3 21 13 2 [5, 4, 2] = (31411226211425361100800) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_5_4_3 : classSum order3 betas3 21 12 3 [5, 4, 3] = (141421816172182081536000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_5_4_4_1 : classSum order3 betas3 20 10 1 [5, 4, 4, 1] = (-2204025484620960000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_5_4_4_2 : classSum order3 betas3 20 9 2 [5, 4, 4, 2] = (-6897525805354734950400) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_5_4_4_3 : classSum order3 betas3 20 8 3 [5, 4, 4, 3] = (-8348560008771664281600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_5_4_4_4 : classSum order3 betas3 20 7 4 [5, 4, 4, 4] = (-39885968682851106816000) := by
  decide +kernel

private theorem classSum3_5_4_4 : classSum order3 betas3 21 11 4 [5, 4, 4] = (-57336079981598466048000) := by
  change ([classSum order3 betas3 20 10 1 [5, 4, 4, 1],
    classSum order3 betas3 20 9 2 [5, 4, 4, 2],
    classSum order3 betas3 20 8 3 [5, 4, 4, 3],
    classSum order3 betas3 20 7 4 [5, 4, 4, 4]] : List ℤ).sum = _
  rw [classSum3_5_4_4_1, classSum3_5_4_4_2, classSum3_5_4_4_3, classSum3_5_4_4_4]
  norm_num

private theorem classSum3_5_4 : classSum order3 betas3 22 15 4 [5, 4] = (115496962402008976588800) := by
  change ([classSum order3 betas3 21 14 1 [5, 4, 1],
    classSum order3 betas3 21 13 2 [5, 4, 2],
    classSum order3 betas3 21 12 3 [5, 4, 3],
    classSum order3 betas3 21 11 4 [5, 4, 4]] : List ℤ).sum = _
  rw [classSum3_5_4_1, classSum3_5_4_2, classSum3_5_4_3, classSum3_5_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_5_5_1 : classSum order3 betas3 21 13 1 [5, 5, 1] = (1900483921082263534617600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_5_5_2 : classSum order3 betas3 21 12 2 [5, 5, 2] = (43669397226823821573120) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_5_5_3 : classSum order3 betas3 21 11 3 [5, 5, 3] = (-10621896083905359052800) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_5_5_4 : classSum order3 betas3 21 10 4 [5, 5, 4] = (-55286384368729728614400) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_5_5_5 : classSum order3 betas3 21 9 5 [5, 5, 5] = (6381754989256177090560) := by
  decide +kernel

private theorem classSum3_5_5 : classSum order3 betas3 22 14 5 [5, 5] = (1884626792845708445614080) := by
  change ([classSum order3 betas3 21 13 1 [5, 5, 1],
    classSum order3 betas3 21 12 2 [5, 5, 2],
    classSum order3 betas3 21 11 3 [5, 5, 3],
    classSum order3 betas3 21 10 4 [5, 5, 4],
    classSum order3 betas3 21 9 5 [5, 5, 5]] : List ℤ).sum = _
  rw [classSum3_5_5_1, classSum3_5_5_2, classSum3_5_5_3, classSum3_5_5_4, classSum3_5_5_5]
  norm_num

private theorem classSum3_5 : classSum order3 betas3 23 19 5 [5] = (-426799561681165041008640) := by
  change ([classSum order3 betas3 22 18 1 [5, 1],
    classSum order3 betas3 22 17 2 [5, 2],
    classSum order3 betas3 22 16 3 [5, 3],
    classSum order3 betas3 22 15 4 [5, 4],
    classSum order3 betas3 22 14 5 [5, 5]] : List ℤ).sum = _
  rw [classSum3_5_1, classSum3_5_2, classSum3_5_3, classSum3_5_4, classSum3_5_5]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_6_1 : classSum order3 betas3 22 17 1 [6, 1] = (-16145809280828324282465280) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_6_2 : classSum order3 betas3 22 16 2 [6, 2] = (727088178568054343040000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_6_3_1 : classSum order3 betas3 21 14 1 [6, 3, 1] = (-990547309590268925214720) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_6_3_2 : classSum order3 betas3 21 13 2 [6, 3, 2] = (-234185493813497081856000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_6_3_3 : classSum order3 betas3 21 12 3 [6, 3, 3] = (193298614376747610931200) := by
  decide +kernel

private theorem classSum3_6_3 : classSum order3 betas3 22 15 3 [6, 3] = (-1031434189027018396139520) := by
  change ([classSum order3 betas3 21 14 1 [6, 3, 1],
    classSum order3 betas3 21 13 2 [6, 3, 2],
    classSum order3 betas3 21 12 3 [6, 3, 3]] : List ℤ).sum = _
  rw [classSum3_6_3_1, classSum3_6_3_2, classSum3_6_3_3]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_6_4_1 : classSum order3 betas3 21 13 1 [6, 4, 1] = (-19282891621254112051200) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_6_4_2 : classSum order3 betas3 21 12 2 [6, 4, 2] = (-8969213585240926617600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_6_4_3 : classSum order3 betas3 21 11 3 [6, 4, 3] = (-77568816644674132377600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_6_4_4 : classSum order3 betas3 21 10 4 [6, 4, 4] = (5170403347776995328000) := by
  decide +kernel

private theorem classSum3_6_4 : classSum order3 betas3 22 14 4 [6, 4] = (-100650518503392175718400) := by
  change ([classSum order3 betas3 21 13 1 [6, 4, 1],
    classSum order3 betas3 21 12 2 [6, 4, 2],
    classSum order3 betas3 21 11 3 [6, 4, 3],
    classSum order3 betas3 21 10 4 [6, 4, 4]] : List ℤ).sum = _
  rw [classSum3_6_4_1, classSum3_6_4_2, classSum3_6_4_3, classSum3_6_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_6_5_1 : classSum order3 betas3 21 12 1 [6, 5, 1] = (-531614489004421058396160) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_6_5_2 : classSum order3 betas3 21 11 2 [6, 5, 2] = (22385931531671509401600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_6_5_3 : classSum order3 betas3 21 10 3 [6, 5, 3] = (96630370320145321820160) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_6_5_4 : classSum order3 betas3 21 9 4 [6, 5, 4] = (-17579371382441784115200) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_6_5_5 : classSum order3 betas3 21 8 5 [6, 5, 5] = (-22749774730218779443200) := by
  decide +kernel

private theorem classSum3_6_5 : classSum order3 betas3 22 13 5 [6, 5] = (-452927333265264790732800) := by
  change ([classSum order3 betas3 21 12 1 [6, 5, 1],
    classSum order3 betas3 21 11 2 [6, 5, 2],
    classSum order3 betas3 21 10 3 [6, 5, 3],
    classSum order3 betas3 21 9 4 [6, 5, 4],
    classSum order3 betas3 21 8 5 [6, 5, 5]] : List ℤ).sum = _
  rw [classSum3_6_5_1, classSum3_6_5_2, classSum3_6_5_3, classSum3_6_5_4, classSum3_6_5_5]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_6_6_1 : classSum order3 betas3 21 11 1 [6, 6, 1] = (47166798415476579840000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_6_6_2 : classSum order3 betas3 21 10 2 [6, 6, 2] = (56992626022443471360000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_6_6_3 : classSum order3 betas3 21 9 3 [6, 6, 3] = (-15293116898002944000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_6_6_4 : classSum order3 betas3 21 8 4 [6, 6, 4] = (-19927596236223836160000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_6_6_5 : classSum order3 betas3 21 7 5 [6, 6, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_6_6_6 : classSum order3 betas3 21 6 6 [6, 6, 6] = (0) := by
  decide +kernel

private theorem classSum3_6_6 : classSum order3 betas3 22 12 6 [6, 6] = (68938711303693271040000) := by
  change ([classSum order3 betas3 21 11 1 [6, 6, 1],
    classSum order3 betas3 21 10 2 [6, 6, 2],
    classSum order3 betas3 21 9 3 [6, 6, 3],
    classSum order3 betas3 21 8 4 [6, 6, 4],
    classSum order3 betas3 21 7 5 [6, 6, 5],
    classSum order3 betas3 21 6 6 [6, 6, 6]] : List ℤ).sum = _
  rw [classSum3_6_6_1, classSum3_6_6_2, classSum3_6_6_3, classSum3_6_6_4, classSum3_6_6_5, classSum3_6_6_6]
  norm_num

private theorem classSum3_6 : classSum order3 betas3 23 18 6 [6] = (-16934794431752252030976000) := by
  change ([classSum order3 betas3 22 17 1 [6, 1],
    classSum order3 betas3 22 16 2 [6, 2],
    classSum order3 betas3 22 15 3 [6, 3],
    classSum order3 betas3 22 14 4 [6, 4],
    classSum order3 betas3 22 13 5 [6, 5],
    classSum order3 betas3 22 12 6 [6, 6]] : List ℤ).sum = _
  rw [classSum3_6_1, classSum3_6_2, classSum3_6_3, classSum3_6_4, classSum3_6_5, classSum3_6_6]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_1 : classSum order3 betas3 22 16 1 [7, 1] = (9602286707642355367280640) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_2 : classSum order3 betas3 22 15 2 [7, 2] = (-6200445600998577204756480) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_3 : classSum order3 betas3 22 14 3 [7, 3] = (-296608881374783270092800) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_4_1 : classSum order3 betas3 21 12 1 [7, 4, 1] = (-82640964091089051648000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_4_2 : classSum order3 betas3 21 11 2 [7, 4, 2] = (-4622586802595861299200) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_4_3 : classSum order3 betas3 21 10 3 [7, 4, 3] = (8654954281232523264000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_4_4 : classSum order3 betas3 21 9 4 [7, 4, 4] = (29606714408103985152000) := by
  decide +kernel

private theorem classSum3_7_4 : classSum order3 betas3 22 13 4 [7, 4] = (-49001882204348404531200) := by
  change ([classSum order3 betas3 21 12 1 [7, 4, 1],
    classSum order3 betas3 21 11 2 [7, 4, 2],
    classSum order3 betas3 21 10 3 [7, 4, 3],
    classSum order3 betas3 21 9 4 [7, 4, 4]] : List ℤ).sum = _
  rw [classSum3_7_4_1, classSum3_7_4_2, classSum3_7_4_3, classSum3_7_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_5_1 : classSum order3 betas3 21 11 1 [7, 5, 1] = (88272110105798352814080) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_5_2 : classSum order3 betas3 21 10 2 [7, 5, 2] = (54560783914784754647040) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_5_3 : classSum order3 betas3 21 9 3 [7, 5, 3] = (11611978171180292505600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_5_4 : classSum order3 betas3 21 8 4 [7, 5, 4] = (-15622004400783350169600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_5_5 : classSum order3 betas3 21 7 5 [7, 5, 5] = (5672671101561046302720) := by
  decide +kernel

private theorem classSum3_7_5 : classSum order3 betas3 22 12 5 [7, 5] = (144495538892541096099840) := by
  change ([classSum order3 betas3 21 11 1 [7, 5, 1],
    classSum order3 betas3 21 10 2 [7, 5, 2],
    classSum order3 betas3 21 9 3 [7, 5, 3],
    classSum order3 betas3 21 8 4 [7, 5, 4],
    classSum order3 betas3 21 7 5 [7, 5, 5]] : List ℤ).sum = _
  rw [classSum3_7_5_1, classSum3_7_5_2, classSum3_7_5_3, classSum3_7_5_4, classSum3_7_5_5]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_6_1 : classSum order3 betas3 21 10 1 [7, 6, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_6_2 : classSum order3 betas3 21 9 2 [7, 6, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_6_3 : classSum order3 betas3 21 8 3 [7, 6, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_6_4 : classSum order3 betas3 21 7 4 [7, 6, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_6_5 : classSum order3 betas3 21 6 5 [7, 6, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_6_6 : classSum order3 betas3 21 5 6 [7, 6, 6] = (0) := by
  decide +kernel

private theorem classSum3_7_6 : classSum order3 betas3 22 11 6 [7, 6] = (0) := by
  change ([classSum order3 betas3 21 10 1 [7, 6, 1],
    classSum order3 betas3 21 9 2 [7, 6, 2],
    classSum order3 betas3 21 8 3 [7, 6, 3],
    classSum order3 betas3 21 7 4 [7, 6, 4],
    classSum order3 betas3 21 6 5 [7, 6, 5],
    classSum order3 betas3 21 5 6 [7, 6, 6]] : List ℤ).sum = _
  rw [classSum3_7_6_1, classSum3_7_6_2, classSum3_7_6_3, classSum3_7_6_4, classSum3_7_6_5, classSum3_7_6_6]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_7_1 : classSum order3 betas3 21 9 1 [7, 7, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_7_2 : classSum order3 betas3 21 8 2 [7, 7, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_7_3 : classSum order3 betas3 21 7 3 [7, 7, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_7_4 : classSum order3 betas3 21 6 4 [7, 7, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_7_5 : classSum order3 betas3 21 5 5 [7, 7, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_7_6 : classSum order3 betas3 21 4 6 [7, 7, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_7_7_7 : classSum order3 betas3 21 3 7 [7, 7, 7] = (0) := by
  decide +kernel

private theorem classSum3_7_7 : classSum order3 betas3 22 10 7 [7, 7] = (0) := by
  change ([classSum order3 betas3 21 9 1 [7, 7, 1],
    classSum order3 betas3 21 8 2 [7, 7, 2],
    classSum order3 betas3 21 7 3 [7, 7, 3],
    classSum order3 betas3 21 6 4 [7, 7, 4],
    classSum order3 betas3 21 5 5 [7, 7, 5],
    classSum order3 betas3 21 4 6 [7, 7, 6],
    classSum order3 betas3 21 3 7 [7, 7, 7]] : List ℤ).sum = _
  rw [classSum3_7_7_1, classSum3_7_7_2, classSum3_7_7_3, classSum3_7_7_4, classSum3_7_7_5, classSum3_7_7_6, classSum3_7_7_7]
  norm_num

private theorem classSum3_7 : classSum order3 betas3 23 17 7 [7] = (3200725881957187584000000) := by
  change ([classSum order3 betas3 22 16 1 [7, 1],
    classSum order3 betas3 22 15 2 [7, 2],
    classSum order3 betas3 22 14 3 [7, 3],
    classSum order3 betas3 22 13 4 [7, 4],
    classSum order3 betas3 22 12 5 [7, 5],
    classSum order3 betas3 22 11 6 [7, 6],
    classSum order3 betas3 22 10 7 [7, 7]] : List ℤ).sum = _
  rw [classSum3_7_1, classSum3_7_2, classSum3_7_3, classSum3_7_4, classSum3_7_5, classSum3_7_6, classSum3_7_7]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_1 : classSum order3 betas3 22 15 1 [8, 1] = (1499059411133072076288000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_2 : classSum order3 betas3 22 14 2 [8, 2] = (66851500060272569241600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_3 : classSum order3 betas3 22 13 3 [8, 3] = (119166626541742940160000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_4_1 : classSum order3 betas3 21 11 1 [8, 4, 1] = (-7337504504036612505600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_4_2 : classSum order3 betas3 21 10 2 [8, 4, 2] = (36796037158346283417600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_4_3 : classSum order3 betas3 21 9 3 [8, 4, 3] = (-7915185371905523712000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_4_4 : classSum order3 betas3 21 8 4 [8, 4, 4] = (29083518831245598720000) := by
  decide +kernel

private theorem classSum3_8_4 : classSum order3 betas3 22 12 4 [8, 4] = (50626866113649745920000) := by
  change ([classSum order3 betas3 21 11 1 [8, 4, 1],
    classSum order3 betas3 21 10 2 [8, 4, 2],
    classSum order3 betas3 21 9 3 [8, 4, 3],
    classSum order3 betas3 21 8 4 [8, 4, 4]] : List ℤ).sum = _
  rw [classSum3_8_4_1, classSum3_8_4_2, classSum3_8_4_3, classSum3_8_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_5_1 : classSum order3 betas3 21 10 1 [8, 5, 1] = (-153508317913397551104000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_5_2 : classSum order3 betas3 21 9 2 [8, 5, 2] = (5663506630018690252800) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_5_3 : classSum order3 betas3 21 8 3 [8, 5, 3] = (-4165047141264801792000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_5_4 : classSum order3 betas3 21 7 4 [8, 5, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_5_5 : classSum order3 betas3 21 6 5 [8, 5, 5] = (6204484017332394393600) := by
  decide +kernel

private theorem classSum3_8_5 : classSum order3 betas3 22 11 5 [8, 5] = (-145805374407311268249600) := by
  change ([classSum order3 betas3 21 10 1 [8, 5, 1],
    classSum order3 betas3 21 9 2 [8, 5, 2],
    classSum order3 betas3 21 8 3 [8, 5, 3],
    classSum order3 betas3 21 7 4 [8, 5, 4],
    classSum order3 betas3 21 6 5 [8, 5, 5]] : List ℤ).sum = _
  rw [classSum3_8_5_1, classSum3_8_5_2, classSum3_8_5_3, classSum3_8_5_4, classSum3_8_5_5]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_6_1 : classSum order3 betas3 21 9 1 [8, 6, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_6_2 : classSum order3 betas3 21 8 2 [8, 6, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_6_3 : classSum order3 betas3 21 7 3 [8, 6, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_6_4 : classSum order3 betas3 21 6 4 [8, 6, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_6_5 : classSum order3 betas3 21 5 5 [8, 6, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_6_6 : classSum order3 betas3 21 4 6 [8, 6, 6] = (0) := by
  decide +kernel

private theorem classSum3_8_6 : classSum order3 betas3 22 10 6 [8, 6] = (0) := by
  change ([classSum order3 betas3 21 9 1 [8, 6, 1],
    classSum order3 betas3 21 8 2 [8, 6, 2],
    classSum order3 betas3 21 7 3 [8, 6, 3],
    classSum order3 betas3 21 6 4 [8, 6, 4],
    classSum order3 betas3 21 5 5 [8, 6, 5],
    classSum order3 betas3 21 4 6 [8, 6, 6]] : List ℤ).sum = _
  rw [classSum3_8_6_1, classSum3_8_6_2, classSum3_8_6_3, classSum3_8_6_4, classSum3_8_6_5, classSum3_8_6_6]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_7_1 : classSum order3 betas3 21 8 1 [8, 7, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_7_2 : classSum order3 betas3 21 7 2 [8, 7, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_7_3 : classSum order3 betas3 21 6 3 [8, 7, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_7_4 : classSum order3 betas3 21 5 4 [8, 7, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_7_5 : classSum order3 betas3 21 4 5 [8, 7, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_7_6 : classSum order3 betas3 21 3 6 [8, 7, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_7_7 : classSum order3 betas3 21 2 7 [8, 7, 7] = (0) := by
  decide +kernel

private theorem classSum3_8_7 : classSum order3 betas3 22 9 7 [8, 7] = (0) := by
  change ([classSum order3 betas3 21 8 1 [8, 7, 1],
    classSum order3 betas3 21 7 2 [8, 7, 2],
    classSum order3 betas3 21 6 3 [8, 7, 3],
    classSum order3 betas3 21 5 4 [8, 7, 4],
    classSum order3 betas3 21 4 5 [8, 7, 5],
    classSum order3 betas3 21 3 6 [8, 7, 6],
    classSum order3 betas3 21 2 7 [8, 7, 7]] : List ℤ).sum = _
  rw [classSum3_8_7_1, classSum3_8_7_2, classSum3_8_7_3, classSum3_8_7_4, classSum3_8_7_5, classSum3_8_7_6, classSum3_8_7_7]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_8_8 : classSum order3 betas3 22 8 8 [8, 8] = (-19389012554163732480000) := by
  decide +kernel

private theorem classSum3_8 : classSum order3 betas3 23 16 8 [8] = (1570510016887262330880000) := by
  change ([classSum order3 betas3 22 15 1 [8, 1],
    classSum order3 betas3 22 14 2 [8, 2],
    classSum order3 betas3 22 13 3 [8, 3],
    classSum order3 betas3 22 12 4 [8, 4],
    classSum order3 betas3 22 11 5 [8, 5],
    classSum order3 betas3 22 10 6 [8, 6],
    classSum order3 betas3 22 9 7 [8, 7],
    classSum order3 betas3 22 8 8 [8, 8]] : List ℤ).sum = _
  rw [classSum3_8_1, classSum3_8_2, classSum3_8_3, classSum3_8_4, classSum3_8_5, classSum3_8_6, classSum3_8_7, classSum3_8_8]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_9_1 : classSum order3 betas3 22 14 1 [9, 1] = (3635285168091665088000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_9_2 : classSum order3 betas3 22 13 2 [9, 2] = (-163643546172637859328000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_9_3 : classSum order3 betas3 22 12 3 [9, 3] = (-2162482613847908352000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_9_4_1 : classSum order3 betas3 21 10 1 [9, 4, 1] = (-24337665706919685120000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_9_4_2 : classSum order3 betas3 21 9 2 [9, 4, 2] = (4210594032895810560000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_9_4_3 : classSum order3 betas3 21 8 3 [9, 4, 3] = (12694616861594443776000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_9_4_4 : classSum order3 betas3 21 7 4 [9, 4, 4] = (-7232409444807106560000) := by
  decide +kernel

private theorem classSum3_9_4 : classSum order3 betas3 22 11 4 [9, 4] = (-14664864257236537344000) := by
  change ([classSum order3 betas3 21 10 1 [9, 4, 1],
    classSum order3 betas3 21 9 2 [9, 4, 2],
    classSum order3 betas3 21 8 3 [9, 4, 3],
    classSum order3 betas3 21 7 4 [9, 4, 4]] : List ℤ).sum = _
  rw [classSum3_9_4_1, classSum3_9_4_2, classSum3_9_4_3, classSum3_9_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_9_5_1 : classSum order3 betas3 21 9 1 [9, 5, 1] = (-12502835476395264000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_9_5_2 : classSum order3 betas3 21 8 2 [9, 5, 2] = (7414502023027427328000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_9_5_3 : classSum order3 betas3 21 7 3 [9, 5, 3] = (164139788818317312000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_9_5_4 : classSum order3 betas3 21 6 4 [9, 5, 4] = (6893871130369327104000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_9_5_5 : classSum order3 betas3 21 5 5 [9, 5, 5] = (0) := by
  decide +kernel

private theorem classSum3_9_5 : classSum order3 betas3 22 10 5 [9, 5] = (1969677465819807744000) := by
  change ([classSum order3 betas3 21 9 1 [9, 5, 1],
    classSum order3 betas3 21 8 2 [9, 5, 2],
    classSum order3 betas3 21 7 3 [9, 5, 3],
    classSum order3 betas3 21 6 4 [9, 5, 4],
    classSum order3 betas3 21 5 5 [9, 5, 5]] : List ℤ).sum = _
  rw [classSum3_9_5_1, classSum3_9_5_2, classSum3_9_5_3, classSum3_9_5_4, classSum3_9_5_5]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_9_6_1 : classSum order3 betas3 21 8 1 [9, 6, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_9_6_2 : classSum order3 betas3 21 7 2 [9, 6, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_9_6_3 : classSum order3 betas3 21 6 3 [9, 6, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_9_6_4 : classSum order3 betas3 21 5 4 [9, 6, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_9_6_5 : classSum order3 betas3 21 4 5 [9, 6, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_9_6_6 : classSum order3 betas3 21 3 6 [9, 6, 6] = (0) := by
  decide +kernel

private theorem classSum3_9_6 : classSum order3 betas3 22 9 6 [9, 6] = (0) := by
  change ([classSum order3 betas3 21 8 1 [9, 6, 1],
    classSum order3 betas3 21 7 2 [9, 6, 2],
    classSum order3 betas3 21 6 3 [9, 6, 3],
    classSum order3 betas3 21 5 4 [9, 6, 4],
    classSum order3 betas3 21 4 5 [9, 6, 5],
    classSum order3 betas3 21 3 6 [9, 6, 6]] : List ℤ).sum = _
  rw [classSum3_9_6_1, classSum3_9_6_2, classSum3_9_6_3, classSum3_9_6_4, classSum3_9_6_5, classSum3_9_6_6]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_9_7 : classSum order3 betas3 22 8 7 [9, 7] = (-9848387329099038720000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_9_8 : classSum order3 betas3 22 7 8 [9, 8] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_9_9 : classSum order3 betas3 22 6 9 [9, 9] = (0) := by
  decide +kernel

private theorem classSum3_9 : classSum order3 betas3 23 15 9 [9] = (3446935565184663552000000) := by
  change ([classSum order3 betas3 22 14 1 [9, 1],
    classSum order3 betas3 22 13 2 [9, 2],
    classSum order3 betas3 22 12 3 [9, 3],
    classSum order3 betas3 22 11 4 [9, 4],
    classSum order3 betas3 22 10 5 [9, 5],
    classSum order3 betas3 22 9 6 [9, 6],
    classSum order3 betas3 22 8 7 [9, 7],
    classSum order3 betas3 22 7 8 [9, 8],
    classSum order3 betas3 22 6 9 [9, 9]] : List ℤ).sum = _
  rw [classSum3_9_1, classSum3_9_2, classSum3_9_3, classSum3_9_4, classSum3_9_5, classSum3_9_6, classSum3_9_7, classSum3_9_8, classSum3_9_9]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_10_1 : classSum order3 betas3 22 13 1 [10, 1] = (-619509246437647133568000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_10_2 : classSum order3 betas3 22 12 2 [10, 2] = (147420644575204025625600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_10_3 : classSum order3 betas3 22 11 3 [10, 3] = (14877220109020235366400) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_10_4 : classSum order3 betas3 22 10 4 [10, 4] = (12556693844601274368000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_10_5 : classSum order3 betas3 22 9 5 [10, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_10_6 : classSum order3 betas3 22 8 6 [10, 6] = (10340806695553990656000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_10_7 : classSum order3 betas3 22 7 7 [10, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_10_8 : classSum order3 betas3 22 6 8 [10, 8] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_10_9 : classSum order3 betas3 22 5 9 [10, 9] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_10_10 : classSum order3 betas3 22 4 10 [10, 10] = (0) := by
  decide +kernel

private theorem classSum3_10 : classSum order3 betas3 23 14 10 [10] = (-434313881213267607552000) := by
  change ([classSum order3 betas3 22 13 1 [10, 1],
    classSum order3 betas3 22 12 2 [10, 2],
    classSum order3 betas3 22 11 3 [10, 3],
    classSum order3 betas3 22 10 4 [10, 4],
    classSum order3 betas3 22 9 5 [10, 5],
    classSum order3 betas3 22 8 6 [10, 6],
    classSum order3 betas3 22 7 7 [10, 7],
    classSum order3 betas3 22 6 8 [10, 8],
    classSum order3 betas3 22 5 9 [10, 9],
    classSum order3 betas3 22 4 10 [10, 10]] : List ℤ).sum = _
  rw [classSum3_10_1, classSum3_10_2, classSum3_10_3, classSum3_10_4, classSum3_10_5, classSum3_10_6, classSum3_10_7, classSum3_10_8, classSum3_10_9, classSum3_10_10]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_11_1 : classSum order3 betas3 22 12 1 [11, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_11_2 : classSum order3 betas3 22 11 2 [11, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_11_3 : classSum order3 betas3 22 10 3 [11, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_11_4 : classSum order3 betas3 22 9 4 [11, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_11_5 : classSum order3 betas3 22 8 5 [11, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_11_6 : classSum order3 betas3 22 7 6 [11, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_11_7 : classSum order3 betas3 22 6 7 [11, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_11_8 : classSum order3 betas3 22 5 8 [11, 8] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_11_9 : classSum order3 betas3 22 4 9 [11, 9] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_11_10 : classSum order3 betas3 22 3 10 [11, 10] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_11_11 : classSum order3 betas3 22 2 11 [11, 11] = (0) := by
  decide +kernel

private theorem classSum3_11 : classSum order3 betas3 23 13 11 [11] = (0) := by
  change ([classSum order3 betas3 22 12 1 [11, 1],
    classSum order3 betas3 22 11 2 [11, 2],
    classSum order3 betas3 22 10 3 [11, 3],
    classSum order3 betas3 22 9 4 [11, 4],
    classSum order3 betas3 22 8 5 [11, 5],
    classSum order3 betas3 22 7 6 [11, 6],
    classSum order3 betas3 22 6 7 [11, 7],
    classSum order3 betas3 22 5 8 [11, 8],
    classSum order3 betas3 22 4 9 [11, 9],
    classSum order3 betas3 22 3 10 [11, 10],
    classSum order3 betas3 22 2 11 [11, 11]] : List ℤ).sum = _
  rw [classSum3_11_1, classSum3_11_2, classSum3_11_3, classSum3_11_4, classSum3_11_5, classSum3_11_6, classSum3_11_7, classSum3_11_8, classSum3_11_9, classSum3_11_10, classSum3_11_11]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_12_1 : classSum order3 betas3 22 11 1 [12, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_12_2 : classSum order3 betas3 22 10 2 [12, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_12_3 : classSum order3 betas3 22 9 3 [12, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_12_4 : classSum order3 betas3 22 8 4 [12, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_12_5 : classSum order3 betas3 22 7 5 [12, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_12_6 : classSum order3 betas3 22 6 6 [12, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_12_7 : classSum order3 betas3 22 5 7 [12, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_12_8 : classSum order3 betas3 22 4 8 [12, 8] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_12_9 : classSum order3 betas3 22 3 9 [12, 9] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_12_10 : classSum order3 betas3 22 2 10 [12, 10] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_12_11 : classSum order3 betas3 22 1 11 [12, 11] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_12_12 : classSum order3 betas3 22 0 12 [12, 12] = (0) := by
  decide +kernel

private theorem classSum3_12 : classSum order3 betas3 23 12 12 [12] = (0) := by
  change ([classSum order3 betas3 22 11 1 [12, 1],
    classSum order3 betas3 22 10 2 [12, 2],
    classSum order3 betas3 22 9 3 [12, 3],
    classSum order3 betas3 22 8 4 [12, 4],
    classSum order3 betas3 22 7 5 [12, 5],
    classSum order3 betas3 22 6 6 [12, 6],
    classSum order3 betas3 22 5 7 [12, 7],
    classSum order3 betas3 22 4 8 [12, 8],
    classSum order3 betas3 22 3 9 [12, 9],
    classSum order3 betas3 22 2 10 [12, 10],
    classSum order3 betas3 22 1 11 [12, 11],
    classSum order3 betas3 22 0 12 [12, 12]] : List ℤ).sum = _
  rw [classSum3_12_1, classSum3_12_2, classSum3_12_3, classSum3_12_4, classSum3_12_5, classSum3_12_6, classSum3_12_7, classSum3_12_8, classSum3_12_9, classSum3_12_10, classSum3_12_11, classSum3_12_12]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_13_1 : classSum order3 betas3 22 10 1 [13, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_13_2 : classSum order3 betas3 22 9 2 [13, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_13_3 : classSum order3 betas3 22 8 3 [13, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_13_4 : classSum order3 betas3 22 7 4 [13, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_13_5 : classSum order3 betas3 22 6 5 [13, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_13_6 : classSum order3 betas3 22 5 6 [13, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_13_7 : classSum order3 betas3 22 4 7 [13, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_13_8 : classSum order3 betas3 22 3 8 [13, 8] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_13_9 : classSum order3 betas3 22 2 9 [13, 9] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_13_10 : classSum order3 betas3 22 1 10 [13, 10] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_13_11 : classSum order3 betas3 22 0 11 [13, 11] = (0) := by
  decide +kernel

private theorem classSum3_13 : classSum order3 betas3 23 11 13 [13] = (0) := by
  change ([classSum order3 betas3 22 10 1 [13, 1],
    classSum order3 betas3 22 9 2 [13, 2],
    classSum order3 betas3 22 8 3 [13, 3],
    classSum order3 betas3 22 7 4 [13, 4],
    classSum order3 betas3 22 6 5 [13, 5],
    classSum order3 betas3 22 5 6 [13, 6],
    classSum order3 betas3 22 4 7 [13, 7],
    classSum order3 betas3 22 3 8 [13, 8],
    classSum order3 betas3 22 2 9 [13, 9],
    classSum order3 betas3 22 1 10 [13, 10],
    classSum order3 betas3 22 0 11 [13, 11]] : List ℤ).sum = _
  rw [classSum3_13_1, classSum3_13_2, classSum3_13_3, classSum3_13_4, classSum3_13_5, classSum3_13_6, classSum3_13_7, classSum3_13_8, classSum3_13_9, classSum3_13_10, classSum3_13_11]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_14_1 : classSum order3 betas3 22 9 1 [14, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_14_2 : classSum order3 betas3 22 8 2 [14, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_14_3 : classSum order3 betas3 22 7 3 [14, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_14_4 : classSum order3 betas3 22 6 4 [14, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_14_5 : classSum order3 betas3 22 5 5 [14, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_14_6 : classSum order3 betas3 22 4 6 [14, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_14_7 : classSum order3 betas3 22 3 7 [14, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_14_8 : classSum order3 betas3 22 2 8 [14, 8] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_14_9 : classSum order3 betas3 22 1 9 [14, 9] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_14_10 : classSum order3 betas3 22 0 10 [14, 10] = (0) := by
  decide +kernel

private theorem classSum3_14 : classSum order3 betas3 23 10 14 [14] = (0) := by
  change ([classSum order3 betas3 22 9 1 [14, 1],
    classSum order3 betas3 22 8 2 [14, 2],
    classSum order3 betas3 22 7 3 [14, 3],
    classSum order3 betas3 22 6 4 [14, 4],
    classSum order3 betas3 22 5 5 [14, 5],
    classSum order3 betas3 22 4 6 [14, 6],
    classSum order3 betas3 22 3 7 [14, 7],
    classSum order3 betas3 22 2 8 [14, 8],
    classSum order3 betas3 22 1 9 [14, 9],
    classSum order3 betas3 22 0 10 [14, 10]] : List ℤ).sum = _
  rw [classSum3_14_1, classSum3_14_2, classSum3_14_3, classSum3_14_4, classSum3_14_5, classSum3_14_6, classSum3_14_7, classSum3_14_8, classSum3_14_9, classSum3_14_10]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_15_1 : classSum order3 betas3 22 8 1 [15, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_15_2 : classSum order3 betas3 22 7 2 [15, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_15_3 : classSum order3 betas3 22 6 3 [15, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_15_4 : classSum order3 betas3 22 5 4 [15, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_15_5 : classSum order3 betas3 22 4 5 [15, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_15_6 : classSum order3 betas3 22 3 6 [15, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_15_7 : classSum order3 betas3 22 2 7 [15, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_15_8 : classSum order3 betas3 22 1 8 [15, 8] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_15_9 : classSum order3 betas3 22 0 9 [15, 9] = (0) := by
  decide +kernel

private theorem classSum3_15 : classSum order3 betas3 23 9 15 [15] = (0) := by
  change ([classSum order3 betas3 22 8 1 [15, 1],
    classSum order3 betas3 22 7 2 [15, 2],
    classSum order3 betas3 22 6 3 [15, 3],
    classSum order3 betas3 22 5 4 [15, 4],
    classSum order3 betas3 22 4 5 [15, 5],
    classSum order3 betas3 22 3 6 [15, 6],
    classSum order3 betas3 22 2 7 [15, 7],
    classSum order3 betas3 22 1 8 [15, 8],
    classSum order3 betas3 22 0 9 [15, 9]] : List ℤ).sum = _
  rw [classSum3_15_1, classSum3_15_2, classSum3_15_3, classSum3_15_4, classSum3_15_5, classSum3_15_6, classSum3_15_7, classSum3_15_8, classSum3_15_9]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_16 : classSum order3 betas3 23 8 16 [16] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_17 : classSum order3 betas3 23 7 17 [17] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_18 : classSum order3 betas3 23 6 18 [18] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_19 : classSum order3 betas3 23 5 19 [19] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_20 : classSum order3 betas3 23 4 20 [20] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_21 : classSum order3 betas3 23 3 21 [21] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_22 : classSum order3 betas3 23 2 22 [22] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_23 : classSum order3 betas3 23 1 23 [23] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum3_24 : classSum order3 betas3 23 0 24 [24] = (0) := by
  decide +kernel

private theorem classSum3 : classSum order3 betas3 24 24 24 [] = (620448401733239439360000) := by
  change ([classSum order3 betas3 23 23 1 [1],
    classSum order3 betas3 23 22 2 [2],
    classSum order3 betas3 23 21 3 [3],
    classSum order3 betas3 23 20 4 [4],
    classSum order3 betas3 23 19 5 [5],
    classSum order3 betas3 23 18 6 [6],
    classSum order3 betas3 23 17 7 [7],
    classSum order3 betas3 23 16 8 [8],
    classSum order3 betas3 23 15 9 [9],
    classSum order3 betas3 23 14 10 [10],
    classSum order3 betas3 23 13 11 [11],
    classSum order3 betas3 23 12 12 [12],
    classSum order3 betas3 23 11 13 [13],
    classSum order3 betas3 23 10 14 [14],
    classSum order3 betas3 23 9 15 [15],
    classSum order3 betas3 23 8 16 [16],
    classSum order3 betas3 23 7 17 [17],
    classSum order3 betas3 23 6 18 [18],
    classSum order3 betas3 23 5 19 [19],
    classSum order3 betas3 23 4 20 [20],
    classSum order3 betas3 23 3 21 [21],
    classSum order3 betas3 23 2 22 [22],
    classSum order3 betas3 23 1 23 [23],
    classSum order3 betas3 23 0 24 [24]] : List ℤ).sum = _
  rw [classSum3_1, classSum3_2, classSum3_3, classSum3_4, classSum3_5, classSum3_6, classSum3_7, classSum3_8, classSum3_9, classSum3_10, classSum3_11, classSum3_12, classSum3_13, classSum3_14, classSum3_15, classSum3_16, classSum3_17, classSum3_18, classSum3_19, classSum3_20, classSum3_21, classSum3_22, classSum3_23, classSum3_24]
  norm_num

private theorem coefficient₃ : shiftedCoefficient 4 3 witness 3 = 1 := by
  change ((classSum order3 betas3 24 24 24 [] : ℤ) : ℚ) / 620448401733239439360000 = _
  rw [classSum3]
  norm_num

private abbrev order4 : ℕ := 304888344611713860501504000000
private abbrev betas4 : List (List ℕ) := [[11, 10, 7, 6], [11, 10, 9, 4], [19, 6, 5, 4]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_1 : classSum order4 betas4 27 27 1 [1] = (93256954174230721598355231600000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_2 : classSum order4 betas4 27 26 2 [2] = (-75267916588782019694787661065600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_3_1 : classSum order4 betas4 26 24 1 [3, 1] = (15000394029715652840117035200000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_3_2 : classSum order4 betas4 26 23 2 [3, 2] = (-3337863774752399152849222233600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_3_3_1 : classSum order4 betas4 25 21 1 [3, 3, 1] = (4493836942401256446186359769600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_3_3_2 : classSum order4 betas4 25 20 2 [3, 3, 2] = (-2047709770172337082082093222400) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_3_3_3_1 : classSum order4 betas4 24 18 1 [3, 3, 3, 1] = (-1563624283130701422478848000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_3_3_3_2 : classSum order4 betas4 24 17 2 [3, 3, 3, 2] = (-116530759502109851616926208000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_3_3_3_3_1 : classSum order4 betas4 23 15 1 [3, 3, 3, 3, 1] = (383494392782111004389259264000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_3_3_3_3_2 : classSum order4 betas4 23 14 2 [3, 3, 3, 3, 2] = (-57260904309531733619128320000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_3_3_3_3_3 : classSum order4 betas4 23 13 3 [3, 3, 3, 3, 3] = (-466794134291184860160000000000) := by
  decide +kernel

private theorem classSum4_3_3_3_3 : classSum order4 betas4 24 16 3 [3, 3, 3, 3] = (-140560645818605589389869056000) := by
  change ([classSum order4 betas4 23 15 1 [3, 3, 3, 3, 1],
    classSum order4 betas4 23 14 2 [3, 3, 3, 3, 2],
    classSum order4 betas4 23 13 3 [3, 3, 3, 3, 3]] : List ℤ).sum = _
  rw [classSum4_3_3_3_3_1, classSum4_3_3_3_3_2, classSum4_3_3_3_3_3]
  norm_num

private theorem classSum4_3_3_3 : classSum order4 betas4 25 19 3 [3, 3, 3] = (-258655029603846142429274112000) := by
  change ([classSum order4 betas4 24 18 1 [3, 3, 3, 1],
    classSum order4 betas4 24 17 2 [3, 3, 3, 2],
    classSum order4 betas4 24 16 3 [3, 3, 3, 3]] : List ℤ).sum = _
  rw [classSum4_3_3_3_1, classSum4_3_3_3_2, classSum4_3_3_3_3]
  norm_num

private theorem classSum4_3_3 : classSum order4 betas4 26 22 3 [3, 3] = (2187472142625073221674992435200) := by
  change ([classSum order4 betas4 25 21 1 [3, 3, 1],
    classSum order4 betas4 25 20 2 [3, 3, 2],
    classSum order4 betas4 25 19 3 [3, 3, 3]] : List ℤ).sum = _
  rw [classSum4_3_3_1, classSum4_3_3_2, classSum4_3_3_3]
  norm_num

private theorem classSum4_3 : classSum order4 betas4 27 25 3 [3] = (13850002397588326908942805401600) := by
  change ([classSum order4 betas4 26 24 1 [3, 1],
    classSum order4 betas4 26 23 2 [3, 2],
    classSum order4 betas4 26 22 3 [3, 3]] : List ℤ).sum = _
  rw [classSum4_3_1, classSum4_3_2, classSum4_3_3]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_4_1 : classSum order4 betas4 26 23 1 [4, 1] = (-98966923983295876921801343155200) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_4_2 : classSum order4 betas4 26 22 2 [4, 2] = (68726630884972263867708460416000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_4_3_1 : classSum order4 betas4 25 20 1 [4, 3, 1] = (-1654869949269353508774155673600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_4_3_2 : classSum order4 betas4 25 19 2 [4, 3, 2] = (971270600139679449694436352000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_4_3_3_1 : classSum order4 betas4 24 17 1 [4, 3, 3, 1] = (-142827418476523513724479488000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_4_3_3_2 : classSum order4 betas4 24 16 2 [4, 3, 3, 2] = (341731537439136474611165184000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_4_3_3_3_1 : classSum order4 betas4 23 14 1 [4, 3, 3, 3, 1] = (-856195527468000645583257600000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_4_3_3_3_2 : classSum order4 betas4 23 13 2 [4, 3, 3, 3, 2] = (-101503708204022892245237760000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_4_3_3_3_3 : classSum order4 betas4 23 12 3 [4, 3, 3, 3, 3] = (8220507012952823855185920000) := by
  decide +kernel

private theorem classSum4_4_3_3_3 : classSum order4 betas4 24 15 3 [4, 3, 3, 3] = (-949478728659070713973309440000) := by
  change ([classSum order4 betas4 23 14 1 [4, 3, 3, 3, 1],
    classSum order4 betas4 23 13 2 [4, 3, 3, 3, 2],
    classSum order4 betas4 23 12 3 [4, 3, 3, 3, 3]] : List ℤ).sum = _
  rw [classSum4_4_3_3_3_1, classSum4_4_3_3_3_2, classSum4_4_3_3_3_3]
  norm_num

private theorem classSum4_4_3_3 : classSum order4 betas4 25 18 3 [4, 3, 3] = (-750574609696457753086623744000) := by
  change ([classSum order4 betas4 24 17 1 [4, 3, 3, 1],
    classSum order4 betas4 24 16 2 [4, 3, 3, 2],
    classSum order4 betas4 24 15 3 [4, 3, 3, 3]] : List ℤ).sum = _
  rw [classSum4_4_3_3_1, classSum4_4_3_3_2, classSum4_4_3_3_3]
  norm_num

private theorem classSum4_4_3 : classSum order4 betas4 26 21 3 [4, 3] = (-1434173958826131812166343065600) := by
  change ([classSum order4 betas4 25 20 1 [4, 3, 1],
    classSum order4 betas4 25 19 2 [4, 3, 2],
    classSum order4 betas4 25 18 3 [4, 3, 3]] : List ℤ).sum = _
  rw [classSum4_4_3_1, classSum4_4_3_2, classSum4_4_3_3]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_4_4_1 : classSum order4 betas4 25 19 1 [4, 4, 1] = (4228866680379253056172828800000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_4_4_2 : classSum order4 betas4 25 18 2 [4, 4, 2] = (459277532467188760505980800000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_4_4_3_1 : classSum order4 betas4 24 16 1 [4, 4, 3, 1] = (344906743477556953729580544000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_4_4_3_2 : classSum order4 betas4 24 15 2 [4, 4, 3, 2] = (169851682300830596978655744000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_4_4_3_3 : classSum order4 betas4 24 14 3 [4, 4, 3, 3] = (70142993132042881659248640000) := by
  decide +kernel

private theorem classSum4_4_4_3 : classSum order4 betas4 25 17 3 [4, 4, 3] = (584901418910430432367484928000) := by
  change ([classSum order4 betas4 24 16 1 [4, 4, 3, 1],
    classSum order4 betas4 24 15 2 [4, 4, 3, 2],
    classSum order4 betas4 24 14 3 [4, 4, 3, 3]] : List ℤ).sum = _
  rw [classSum4_4_4_3_1, classSum4_4_4_3_2, classSum4_4_4_3_3]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_4_4_4_1 : classSum order4 betas4 24 15 1 [4, 4, 4, 1] = (-44420041748249919603371520000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_4_4_4_2 : classSum order4 betas4 24 14 2 [4, 4, 4, 2] = (-283599588730706815384097280000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_4_4_4_3 : classSum order4 betas4 24 13 3 [4, 4, 4, 3] = (-5946532594311800096686080000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_4_4_4_4_1 : classSum order4 betas4 23 11 1 [4, 4, 4, 4, 1] = (37086607935732328022649600000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_4_4_4_4_2 : classSum order4 betas4 23 10 2 [4, 4, 4, 4, 2] = (32592704403324970986681600000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_4_4_4_4_3 : classSum order4 betas4 23 9 3 [4, 4, 4, 4, 3] = (-11228201406381910183833600000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_4_4_4_4_4 : classSum order4 betas4 23 8 4 [4, 4, 4, 4, 4] = (0) := by
  decide +kernel

private theorem classSum4_4_4_4_4 : classSum order4 betas4 24 12 4 [4, 4, 4, 4] = (58451110932675388825497600000) := by
  change ([classSum order4 betas4 23 11 1 [4, 4, 4, 4, 1],
    classSum order4 betas4 23 10 2 [4, 4, 4, 4, 2],
    classSum order4 betas4 23 9 3 [4, 4, 4, 4, 3],
    classSum order4 betas4 23 8 4 [4, 4, 4, 4, 4]] : List ℤ).sum = _
  rw [classSum4_4_4_4_4_1, classSum4_4_4_4_4_2, classSum4_4_4_4_4_3, classSum4_4_4_4_4_4]
  norm_num

private theorem classSum4_4_4_4 : classSum order4 betas4 25 16 4 [4, 4, 4] = (-275515052140593146258657280000) := by
  change ([classSum order4 betas4 24 15 1 [4, 4, 4, 1],
    classSum order4 betas4 24 14 2 [4, 4, 4, 2],
    classSum order4 betas4 24 13 3 [4, 4, 4, 3],
    classSum order4 betas4 24 12 4 [4, 4, 4, 4]] : List ℤ).sum = _
  rw [classSum4_4_4_4_1, classSum4_4_4_4_2, classSum4_4_4_4_3, classSum4_4_4_4_4]
  norm_num

private theorem classSum4_4_4 : classSum order4 betas4 26 20 4 [4, 4] = (4997530579616279102787637248000) := by
  change ([classSum order4 betas4 25 19 1 [4, 4, 1],
    classSum order4 betas4 25 18 2 [4, 4, 2],
    classSum order4 betas4 25 17 3 [4, 4, 3],
    classSum order4 betas4 25 16 4 [4, 4, 4]] : List ℤ).sum = _
  rw [classSum4_4_4_1, classSum4_4_4_2, classSum4_4_4_3, classSum4_4_4_4]
  norm_num

private theorem classSum4_4 : classSum order4 betas4 27 24 4 [4] = (-26676936477533465763471588556800) := by
  change ([classSum order4 betas4 26 23 1 [4, 1],
    classSum order4 betas4 26 22 2 [4, 2],
    classSum order4 betas4 26 21 3 [4, 3],
    classSum order4 betas4 26 20 4 [4, 4]] : List ℤ).sum = _
  rw [classSum4_4_1, classSum4_4_2, classSum4_4_3, classSum4_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_1 : classSum order4 betas4 26 22 1 [5, 1] = (13892256813106028035711992960000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_2 : classSum order4 betas4 26 21 2 [5, 2] = (-24810283548020431967552536089600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_3_1 : classSum order4 betas4 25 19 1 [5, 3, 1] = (4683804159650946772702740480000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_3_2 : classSum order4 betas4 25 18 2 [5, 3, 2] = (-448303683219540081222146457600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_3_3_1 : classSum order4 betas4 24 16 1 [5, 3, 3, 1] = (550900438983613410426672537600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_3_3_2 : classSum order4 betas4 24 15 2 [5, 3, 3, 2] = (267197916778411357581876633600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_3_3_3 : classSum order4 betas4 24 14 3 [5, 3, 3, 3] = (-163731857180074075473444864000) := by
  decide +kernel

private theorem classSum4_5_3_3 : classSum order4 betas4 25 17 3 [5, 3, 3] = (654366498581950692535104307200) := by
  change ([classSum order4 betas4 24 16 1 [5, 3, 3, 1],
    classSum order4 betas4 24 15 2 [5, 3, 3, 2],
    classSum order4 betas4 24 14 3 [5, 3, 3, 3]] : List ℤ).sum = _
  rw [classSum4_5_3_3_1, classSum4_5_3_3_2, classSum4_5_3_3_3]
  norm_num

private theorem classSum4_5_3 : classSum order4 betas4 26 20 3 [5, 3] = (4889866975013357384015698329600) := by
  change ([classSum order4 betas4 25 19 1 [5, 3, 1],
    classSum order4 betas4 25 18 2 [5, 3, 2],
    classSum order4 betas4 25 17 3 [5, 3, 3]] : List ℤ).sum = _
  rw [classSum4_5_3_1, classSum4_5_3_2, classSum4_5_3_3]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_4_1 : classSum order4 betas4 25 18 1 [5, 4, 1] = (-268151034872989020297620275200) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_4_2 : classSum order4 betas4 25 17 2 [5, 4, 2] = (57237418583431816049768448000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_4_3_1 : classSum order4 betas4 24 15 1 [5, 4, 3, 1] = (100622053902732177602897510400) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_4_3_2 : classSum order4 betas4 24 14 2 [5, 4, 3, 2] = (108391365862132553889841152000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_4_3_3 : classSum order4 betas4 24 13 3 [5, 4, 3, 3] = (49850499028560943409528832000) := by
  decide +kernel

private theorem classSum4_5_4_3 : classSum order4 betas4 25 16 3 [5, 4, 3] = (258863918793425674902267494400) := by
  change ([classSum order4 betas4 24 15 1 [5, 4, 3, 1],
    classSum order4 betas4 24 14 2 [5, 4, 3, 2],
    classSum order4 betas4 24 13 3 [5, 4, 3, 3]] : List ℤ).sum = _
  rw [classSum4_5_4_3_1, classSum4_5_4_3_2, classSum4_5_4_3_3]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_4_4_1 : classSum order4 betas4 24 14 1 [5, 4, 4, 1] = (-2578045916442726611481600000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_4_4_2 : classSum order4 betas4 24 13 2 [5, 4, 4, 2] = (15749292979674462541132800000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_4_4_3 : classSum order4 betas4 24 12 3 [5, 4, 4, 3] = (-1297306139009059887611904000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_4_4_4_1 : classSum order4 betas4 23 10 1 [5, 4, 4, 4, 1] = (-107660293919308201254543360000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_4_4_4_2 : classSum order4 betas4 23 9 2 [5, 4, 4, 4, 2] = (-457105665470687075082240000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_4_4_4_3 : classSum order4 betas4 23 8 3 [5, 4, 4, 4, 3] = (-825739266656725038858240000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_4_4_4_4 : classSum order4 betas4 23 7 4 [5, 4, 4, 4, 4] = (459374179939524231782400000) := by
  decide +kernel

private theorem classSum4_5_4_4_4 : classSum order4 betas4 24 11 4 [5, 4, 4, 4] = (-108483764671496089136701440000) := by
  change ([classSum order4 betas4 23 10 1 [5, 4, 4, 4, 1],
    classSum order4 betas4 23 9 2 [5, 4, 4, 4, 2],
    classSum order4 betas4 23 8 3 [5, 4, 4, 4, 3],
    classSum order4 betas4 23 7 4 [5, 4, 4, 4, 4]] : List ℤ).sum = _
  rw [classSum4_5_4_4_4_1, classSum4_5_4_4_4_2, classSum4_5_4_4_4_3, classSum4_5_4_4_4_4]
  norm_num

private theorem classSum4_5_4_4 : classSum order4 betas4 25 15 4 [5, 4, 4] = (-96609823747273413094662144000) := by
  change ([classSum order4 betas4 24 14 1 [5, 4, 4, 1],
    classSum order4 betas4 24 13 2 [5, 4, 4, 2],
    classSum order4 betas4 24 12 3 [5, 4, 4, 3],
    classSum order4 betas4 24 11 4 [5, 4, 4, 4]] : List ℤ).sum = _
  rw [classSum4_5_4_4_1, classSum4_5_4_4_2, classSum4_5_4_4_3, classSum4_5_4_4_4]
  norm_num

private theorem classSum4_5_4 : classSum order4 betas4 26 19 4 [5, 4] = (-48659521243404942440246476800) := by
  change ([classSum order4 betas4 25 18 1 [5, 4, 1],
    classSum order4 betas4 25 17 2 [5, 4, 2],
    classSum order4 betas4 25 16 3 [5, 4, 3],
    classSum order4 betas4 25 15 4 [5, 4, 4]] : List ℤ).sum = _
  rw [classSum4_5_4_1, classSum4_5_4_2, classSum4_5_4_3, classSum4_5_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_5_1 : classSum order4 betas4 25 17 1 [5, 5, 1] = (3287818194832612257835898880000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_5_2 : classSum order4 betas4 25 16 2 [5, 5, 2] = (-197512127097146880222261657600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_5_3_1 : classSum order4 betas4 24 14 1 [5, 5, 3, 1] = (-14163722143347991985971200000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_5_3_2 : classSum order4 betas4 24 13 2 [5, 5, 3, 2] = (-7747745965490177394293145600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_5_3_3 : classSum order4 betas4 24 12 3 [5, 5, 3, 3] = (31502594928529686746411827200) := by
  decide +kernel

private theorem classSum4_5_5_3 : classSum order4 betas4 25 15 3 [5, 5, 3] = (9591126819691517366147481600) := by
  change ([classSum order4 betas4 24 14 1 [5, 5, 3, 1],
    classSum order4 betas4 24 13 2 [5, 5, 3, 2],
    classSum order4 betas4 24 12 3 [5, 5, 3, 3]] : List ℤ).sum = _
  rw [classSum4_5_5_3_1, classSum4_5_5_3_2, classSum4_5_5_3_3]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_5_4_1 : classSum order4 betas4 24 13 1 [5, 5, 4, 1] = (-7158678852922630215185203200) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_5_4_2 : classSum order4 betas4 24 12 2 [5, 5, 4, 2] = (1507234620717167462055936000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_5_4_3 : classSum order4 betas4 24 11 3 [5, 5, 4, 3] = (15750084229119287501252198400) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_5_4_4 : classSum order4 betas4 24 10 4 [5, 5, 4, 4] = (73745775758745824871481344000) := by
  decide +kernel

private theorem classSum4_5_5_4 : classSum order4 betas4 25 14 4 [5, 5, 4] = (83844415755659649619604275200) := by
  change ([classSum order4 betas4 24 13 1 [5, 5, 4, 1],
    classSum order4 betas4 24 12 2 [5, 5, 4, 2],
    classSum order4 betas4 24 11 3 [5, 5, 4, 3],
    classSum order4 betas4 24 10 4 [5, 5, 4, 4]] : List ℤ).sum = _
  rw [classSum4_5_5_4_1, classSum4_5_5_4_2, classSum4_5_5_4_3, classSum4_5_5_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_5_5_1 : classSum order4 betas4 24 12 1 [5, 5, 5, 1] = (135449911234017375992156160000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_5_5_2 : classSum order4 betas4 24 11 2 [5, 5, 5, 2] = (3997024191797420495558246400) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_5_5_3 : classSum order4 betas4 24 10 3 [5, 5, 5, 3] = (-34794011137844013870573158400) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_5_5_4 : classSum order4 betas4 24 9 4 [5, 5, 5, 4] = (-35547803207835752464043212800) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_5_5_5_5 : classSum order4 betas4 24 8 5 [5, 5, 5, 5] = (15052773128258330027045683200) := by
  decide +kernel

private theorem classSum4_5_5_5 : classSum order4 betas4 25 13 5 [5, 5, 5] = (84157894208393360180143718400) := by
  change ([classSum order4 betas4 24 12 1 [5, 5, 5, 1],
    classSum order4 betas4 24 11 2 [5, 5, 5, 2],
    classSum order4 betas4 24 10 3 [5, 5, 5, 3],
    classSum order4 betas4 24 9 4 [5, 5, 5, 4],
    classSum order4 betas4 24 8 5 [5, 5, 5, 5]] : List ℤ).sum = _
  rw [classSum4_5_5_5_1, classSum4_5_5_5_2, classSum4_5_5_5_3, classSum4_5_5_5_4, classSum4_5_5_5_5]
  norm_num

private theorem classSum4_5_5 : classSum order4 betas4 26 18 5 [5, 5] = (3267899504519209904779532697600) := by
  change ([classSum order4 betas4 25 17 1 [5, 5, 1],
    classSum order4 betas4 25 16 2 [5, 5, 2],
    classSum order4 betas4 25 15 3 [5, 5, 3],
    classSum order4 betas4 25 14 4 [5, 5, 4],
    classSum order4 betas4 25 13 5 [5, 5, 5]] : List ℤ).sum = _
  rw [classSum4_5_5_1, classSum4_5_5_2, classSum4_5_5_3, classSum4_5_5_4, classSum4_5_5_5]
  norm_num

private theorem classSum4_5 : classSum order4 betas4 27 23 5 [5] = (-2808919776625241585485558579200) := by
  change ([classSum order4 betas4 26 22 1 [5, 1],
    classSum order4 betas4 26 21 2 [5, 2],
    classSum order4 betas4 26 20 3 [5, 3],
    classSum order4 betas4 26 19 4 [5, 4],
    classSum order4 betas4 26 18 5 [5, 5]] : List ℤ).sum = _
  rw [classSum4_5_1, classSum4_5_2, classSum4_5_3, classSum4_5_4, classSum4_5_5]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_1 : classSum order4 betas4 26 21 1 [6, 1] = (-21027634633785287818383929856000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_2 : classSum order4 betas4 26 20 2 [6, 2] = (-535327404095044185460932096000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_3_1 : classSum order4 betas4 25 18 1 [6, 3, 1] = (-3496465532824184709709240320000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_3_2 : classSum order4 betas4 25 17 2 [6, 3, 2] = (258383503313855814387677184000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_3_3_1 : classSum order4 betas4 24 15 1 [6, 3, 3, 1] = (94685074892868630861250560000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_3_3_2 : classSum order4 betas4 24 14 2 [6, 3, 3, 2] = (-12761830509312042314956800000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_3_3_3 : classSum order4 betas4 24 13 3 [6, 3, 3, 3] = (256748986358178467358965760000) := by
  decide +kernel

private theorem classSum4_6_3_3 : classSum order4 betas4 25 16 3 [6, 3, 3] = (338672230741735055905259520000) := by
  change ([classSum order4 betas4 24 15 1 [6, 3, 3, 1],
    classSum order4 betas4 24 14 2 [6, 3, 3, 2],
    classSum order4 betas4 24 13 3 [6, 3, 3, 3]] : List ℤ).sum = _
  rw [classSum4_6_3_3_1, classSum4_6_3_3_2, classSum4_6_3_3_3]
  norm_num

private theorem classSum4_6_3 : classSum order4 betas4 26 19 3 [6, 3] = (-2899409798768593839416303616000) := by
  change ([classSum order4 betas4 25 18 1 [6, 3, 1],
    classSum order4 betas4 25 17 2 [6, 3, 2],
    classSum order4 betas4 25 16 3 [6, 3, 3]] : List ℤ).sum = _
  rw [classSum4_6_3_1, classSum4_6_3_2, classSum4_6_3_3]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_4_1 : classSum order4 betas4 25 17 1 [6, 4, 1] = (35472276350125776683698176000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_4_2 : classSum order4 betas4 25 16 2 [6, 4, 2] = (-62308556437766348492310528000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_4_3_1 : classSum order4 betas4 24 14 1 [6, 4, 3, 1] = (-471001601574640610614812672000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_4_3_2 : classSum order4 betas4 24 13 2 [6, 4, 3, 2] = (-26460974996345145827450880000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_4_3_3 : classSum order4 betas4 24 12 3 [6, 4, 3, 3] = (-15312395906502342271303680000) := by
  decide +kernel

private theorem classSum4_6_4_3 : classSum order4 betas4 25 15 3 [6, 4, 3] = (-512774972477488098713567232000) := by
  change ([classSum order4 betas4 24 14 1 [6, 4, 3, 1],
    classSum order4 betas4 24 13 2 [6, 4, 3, 2],
    classSum order4 betas4 24 12 3 [6, 4, 3, 3]] : List ℤ).sum = _
  rw [classSum4_6_4_3_1, classSum4_6_4_3_2, classSum4_6_4_3_3]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_4_4_1 : classSum order4 betas4 24 13 1 [6, 4, 4, 1] = (20494225741406673181685760000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_4_4_2 : classSum order4 betas4 24 12 2 [6, 4, 4, 2] = (10766166304799015095265280000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_4_4_3 : classSum order4 betas4 24 11 3 [6, 4, 4, 3] = (-7162959615257607159398400000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_4_4_4 : classSum order4 betas4 24 10 4 [6, 4, 4, 4] = (-1925401655425536749260800000) := by
  decide +kernel

private theorem classSum4_6_4_4 : classSum order4 betas4 25 14 4 [6, 4, 4] = (22172030775522544368291840000) := by
  change ([classSum order4 betas4 24 13 1 [6, 4, 4, 1],
    classSum order4 betas4 24 12 2 [6, 4, 4, 2],
    classSum order4 betas4 24 11 3 [6, 4, 4, 3],
    classSum order4 betas4 24 10 4 [6, 4, 4, 4]] : List ℤ).sum = _
  rw [classSum4_6_4_4_1, classSum4_6_4_4_2, classSum4_6_4_4_3, classSum4_6_4_4_4]
  norm_num

private theorem classSum4_6_4 : classSum order4 betas4 26 18 4 [6, 4] = (-517439221789606126153887744000) := by
  change ([classSum order4 betas4 25 17 1 [6, 4, 1],
    classSum order4 betas4 25 16 2 [6, 4, 2],
    classSum order4 betas4 25 15 3 [6, 4, 3],
    classSum order4 betas4 25 14 4 [6, 4, 4]] : List ℤ).sum = _
  rw [classSum4_6_4_1, classSum4_6_4_2, classSum4_6_4_3, classSum4_6_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_5_1 : classSum order4 betas4 25 16 1 [6, 5, 1] = (-2241716503258264513851482112000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_5_2 : classSum order4 betas4 25 15 2 [6, 5, 2] = (252182905696606963229319168000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_5_3 : classSum order4 betas4 25 14 3 [6, 5, 3] = (173895678288083775546851328000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_5_4_1 : classSum order4 betas4 24 12 1 [6, 5, 4, 1] = (-30690194526949724188950528000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_5_4_2 : classSum order4 betas4 24 11 2 [6, 5, 4, 2] = (-1813484074010183616577536000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_5_4_3 : classSum order4 betas4 24 10 3 [6, 5, 4, 3] = (-4172453456815861905752064000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_5_4_4 : classSum order4 betas4 24 9 4 [6, 5, 4, 4] = (7120110746190222496235520000) := by
  decide +kernel

private theorem classSum4_6_5_4 : classSum order4 betas4 25 13 4 [6, 5, 4] = (-29556021311585547215044608000) := by
  change ([classSum order4 betas4 24 12 1 [6, 5, 4, 1],
    classSum order4 betas4 24 11 2 [6, 5, 4, 2],
    classSum order4 betas4 24 10 3 [6, 5, 4, 3],
    classSum order4 betas4 24 9 4 [6, 5, 4, 4]] : List ℤ).sum = _
  rw [classSum4_6_5_4_1, classSum4_6_5_4_2, classSum4_6_5_4_3, classSum4_6_5_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_5_5_1 : classSum order4 betas4 24 11 1 [6, 5, 5, 1] = (-44542640076916351012651008000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_5_5_2 : classSum order4 betas4 24 10 2 [6, 5, 5, 2] = (-927788810132636539895808000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_5_5_3 : classSum order4 betas4 24 9 3 [6, 5, 5, 3] = (1018736635886979535798272000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_5_5_4 : classSum order4 betas4 24 8 4 [6, 5, 5, 4] = (481227535989322174660608000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_5_5_5 : classSum order4 betas4 24 7 5 [6, 5, 5, 5] = (5487990203010849489027072000) := by
  decide +kernel

private theorem classSum4_6_5_5 : classSum order4 betas4 25 12 5 [6, 5, 5] = (-38482474512161836353060864000) := by
  change ([classSum order4 betas4 24 11 1 [6, 5, 5, 1],
    classSum order4 betas4 24 10 2 [6, 5, 5, 2],
    classSum order4 betas4 24 9 3 [6, 5, 5, 3],
    classSum order4 betas4 24 8 4 [6, 5, 5, 4],
    classSum order4 betas4 24 7 5 [6, 5, 5, 5]] : List ℤ).sum = _
  rw [classSum4_6_5_5_1, classSum4_6_5_5_2, classSum4_6_5_5_3, classSum4_6_5_5_4, classSum4_6_5_5_5]
  norm_num

private theorem classSum4_6_5 : classSum order4 betas4 26 17 5 [6, 5] = (-1883676415097321158643417088000) := by
  change ([classSum order4 betas4 25 16 1 [6, 5, 1],
    classSum order4 betas4 25 15 2 [6, 5, 2],
    classSum order4 betas4 25 14 3 [6, 5, 3],
    classSum order4 betas4 25 13 4 [6, 5, 4],
    classSum order4 betas4 25 12 5 [6, 5, 5]] : List ℤ).sum = _
  rw [classSum4_6_5_1, classSum4_6_5_2, classSum4_6_5_3, classSum4_6_5_4, classSum4_6_5_5]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_6_1 : classSum order4 betas4 25 15 1 [6, 6, 1] = (704375062762227147393822720000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_6_2 : classSum order4 betas4 25 14 2 [6, 6, 2] = (-381674989799104506047262720000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_6_3 : classSum order4 betas4 25 13 3 [6, 6, 3] = (-19590243694977111697981440000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_6_4_1 : classSum order4 betas4 24 11 1 [6, 6, 4, 1] = (-45716261171867023004467200000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_6_4_2 : classSum order4 betas4 24 10 2 [6, 6, 4, 2] = (7699842221559718097387520000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_6_4_3 : classSum order4 betas4 24 9 3 [6, 6, 4, 3] = (-3122334770564919464755200000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_6_4_4 : classSum order4 betas4 24 8 4 [6, 6, 4, 4] = (-5187336418740964987699200000) := by
  decide +kernel

private theorem classSum4_6_6_4 : classSum order4 betas4 25 12 4 [6, 6, 4] = (-46326090139613189359534080000) := by
  change ([classSum order4 betas4 24 11 1 [6, 6, 4, 1],
    classSum order4 betas4 24 10 2 [6, 6, 4, 2],
    classSum order4 betas4 24 9 3 [6, 6, 4, 3],
    classSum order4 betas4 24 8 4 [6, 6, 4, 4]] : List ℤ).sum = _
  rw [classSum4_6_6_4_1, classSum4_6_6_4_2, classSum4_6_6_4_3, classSum4_6_6_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_6_5_1 : classSum order4 betas4 24 10 1 [6, 6, 5, 1] = (26757716293315072911605760000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_6_5_2 : classSum order4 betas4 24 9 2 [6, 6, 5, 2] = (10537781828426468254679040000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_6_5_3 : classSum order4 betas4 24 8 3 [6, 6, 5, 3] = (3949119607676417184890880000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_6_5_4 : classSum order4 betas4 24 7 4 [6, 6, 5, 4] = (762220861529284651253760000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_6_5_5 : classSum order4 betas4 24 6 5 [6, 6, 5, 5] = (2710118618770789871124480000) := by
  decide +kernel

private theorem classSum4_6_6_5 : classSum order4 betas4 25 11 5 [6, 6, 5] = (44716957209718032873553920000) := by
  change ([classSum order4 betas4 24 10 1 [6, 6, 5, 1],
    classSum order4 betas4 24 9 2 [6, 6, 5, 2],
    classSum order4 betas4 24 8 3 [6, 6, 5, 3],
    classSum order4 betas4 24 7 4 [6, 6, 5, 4],
    classSum order4 betas4 24 6 5 [6, 6, 5, 5]] : List ℤ).sum = _
  rw [classSum4_6_6_5_1, classSum4_6_6_5_2, classSum4_6_6_5_3, classSum4_6_6_5_4, classSum4_6_6_5_5]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_6_6_1 : classSum order4 betas4 24 9 1 [6, 6, 6, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_6_6_2 : classSum order4 betas4 24 8 2 [6, 6, 6, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_6_6_3 : classSum order4 betas4 24 7 3 [6, 6, 6, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_6_6_4 : classSum order4 betas4 24 6 4 [6, 6, 6, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_6_6_5 : classSum order4 betas4 24 5 5 [6, 6, 6, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_6_6_6_6 : classSum order4 betas4 24 4 6 [6, 6, 6, 6] = (0) := by
  decide +kernel

private theorem classSum4_6_6_6 : classSum order4 betas4 25 10 6 [6, 6, 6] = (0) := by
  change ([classSum order4 betas4 24 9 1 [6, 6, 6, 1],
    classSum order4 betas4 24 8 2 [6, 6, 6, 2],
    classSum order4 betas4 24 7 3 [6, 6, 6, 3],
    classSum order4 betas4 24 6 4 [6, 6, 6, 4],
    classSum order4 betas4 24 5 5 [6, 6, 6, 5],
    classSum order4 betas4 24 4 6 [6, 6, 6, 6]] : List ℤ).sum = _
  rw [classSum4_6_6_6_1, classSum4_6_6_6_2, classSum4_6_6_6_3, classSum4_6_6_6_4, classSum4_6_6_6_5, classSum4_6_6_6_6]
  norm_num

private theorem classSum4_6_6 : classSum order4 betas4 26 16 6 [6, 6] = (301500696338250373162598400000) := by
  change ([classSum order4 betas4 25 15 1 [6, 6, 1],
    classSum order4 betas4 25 14 2 [6, 6, 2],
    classSum order4 betas4 25 13 3 [6, 6, 3],
    classSum order4 betas4 25 12 4 [6, 6, 4],
    classSum order4 betas4 25 11 5 [6, 6, 5],
    classSum order4 betas4 25 10 6 [6, 6, 6]] : List ℤ).sum = _
  rw [classSum4_6_6_1, classSum4_6_6_2, classSum4_6_6_3, classSum4_6_6_4, classSum4_6_6_5, classSum4_6_6_6]
  norm_num

private theorem classSum4_6 : classSum order4 betas4 27 22 6 [6] = (-26561986777197602754895872000000) := by
  change ([classSum order4 betas4 26 21 1 [6, 1],
    classSum order4 betas4 26 20 2 [6, 2],
    classSum order4 betas4 26 19 3 [6, 3],
    classSum order4 betas4 26 18 4 [6, 4],
    classSum order4 betas4 26 17 5 [6, 5],
    classSum order4 betas4 26 16 6 [6, 6]] : List ℤ).sum = _
  rw [classSum4_6_1, classSum4_6_2, classSum4_6_3, classSum4_6_4, classSum4_6_5, classSum4_6_6]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_1 : classSum order4 betas4 26 20 1 [7, 1] = (40791923054759495606081930035200) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_2 : classSum order4 betas4 26 19 2 [7, 2] = (-22716252937681505275325091840000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_3_1 : classSum order4 betas4 25 17 1 [7, 3, 1] = (-214067507387316145481318400000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_3_2 : classSum order4 betas4 25 16 2 [7, 3, 2] = (31986924187746463792496640000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_3_3_1 : classSum order4 betas4 24 14 1 [7, 3, 3, 1] = (-679599500817313960060649472000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_3_3_2 : classSum order4 betas4 24 13 2 [7, 3, 3, 2] = (25890888597239245243023360000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_3_3_3 : classSum order4 betas4 24 12 3 [7, 3, 3, 3] = (-14900872652588954891059200000) := by
  decide +kernel

private theorem classSum4_7_3_3 : classSum order4 betas4 25 15 3 [7, 3, 3] = (-668609484872663669708685312000) := by
  change ([classSum order4 betas4 24 14 1 [7, 3, 3, 1],
    classSum order4 betas4 24 13 2 [7, 3, 3, 2],
    classSum order4 betas4 24 12 3 [7, 3, 3, 3]] : List ℤ).sum = _
  rw [classSum4_7_3_3_1, classSum4_7_3_3_2, classSum4_7_3_3_3]
  norm_num

private theorem classSum4_7_3 : classSum order4 betas4 26 18 3 [7, 3] = (-850690068072233351397507072000) := by
  change ([classSum order4 betas4 25 17 1 [7, 3, 1],
    classSum order4 betas4 25 16 2 [7, 3, 2],
    classSum order4 betas4 25 15 3 [7, 3, 3]] : List ℤ).sum = _
  rw [classSum4_7_3_1, classSum4_7_3_2, classSum4_7_3_3]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_4_1 : classSum order4 betas4 25 16 1 [7, 4, 1] = (-51066706581552526271447040000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_4_2 : classSum order4 betas4 25 15 2 [7, 4, 2] = (-86276940714434751849824256000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_4_3 : classSum order4 betas4 25 14 3 [7, 4, 3] = (152927415959680958579343360000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_4_4_1 : classSum order4 betas4 24 12 1 [7, 4, 4, 1] = (-16329103222907459432448000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_4_4_2 : classSum order4 betas4 24 11 2 [7, 4, 4, 2] = (-4799336425515409815797760000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_4_4_3 : classSum order4 betas4 24 10 3 [7, 4, 4, 3] = (-2318925901477982404608000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_4_4_4 : classSum order4 betas4 24 9 4 [7, 4, 4, 4] = (9527760769116058140672000000) := by
  decide +kernel

private theorem classSum4_7_4_4 : classSum order4 betas4 25 13 4 [7, 4, 4] = (-13919604780784793512181760000) := by
  change ([classSum order4 betas4 24 12 1 [7, 4, 4, 1],
    classSum order4 betas4 24 11 2 [7, 4, 4, 2],
    classSum order4 betas4 24 10 3 [7, 4, 4, 3],
    classSum order4 betas4 24 9 4 [7, 4, 4, 4]] : List ℤ).sum = _
  rw [classSum4_7_4_4_1, classSum4_7_4_4_2, classSum4_7_4_4_3, classSum4_7_4_4_4]
  norm_num

private theorem classSum4_7_4 : classSum order4 betas4 26 17 4 [7, 4] = (1664163882908886945890304000) := by
  change ([classSum order4 betas4 25 16 1 [7, 4, 1],
    classSum order4 betas4 25 15 2 [7, 4, 2],
    classSum order4 betas4 25 14 3 [7, 4, 3],
    classSum order4 betas4 25 13 4 [7, 4, 4]] : List ℤ).sum = _
  rw [classSum4_7_4_1, classSum4_7_4_2, classSum4_7_4_3, classSum4_7_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_5_1 : classSum order4 betas4 25 15 1 [7, 5, 1] = (-10453976504920652106616012800) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_5_2 : classSum order4 betas4 25 14 2 [7, 5, 2] = (116749545749534133891366912000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_5_3 : classSum order4 betas4 25 13 3 [7, 5, 3] = (-8649511460548570801373184000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_5_4_1 : classSum order4 betas4 24 11 1 [7, 5, 4, 1] = (-46336424483304558628945920000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_5_4_2 : classSum order4 betas4 24 10 2 [7, 5, 4, 2] = (-17274603249707906069839872000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_5_4_3 : classSum order4 betas4 24 9 3 [7, 5, 4, 3] = (-2122657390396367661957120000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_5_4_4 : classSum order4 betas4 24 8 4 [7, 5, 4, 4] = (21759590785086007067934720000) := by
  decide +kernel

private theorem classSum4_7_5_4 : classSum order4 betas4 25 12 4 [7, 5, 4] = (-43974094338322825292808192000) := by
  change ([classSum order4 betas4 24 11 1 [7, 5, 4, 1],
    classSum order4 betas4 24 10 2 [7, 5, 4, 2],
    classSum order4 betas4 24 9 3 [7, 5, 4, 3],
    classSum order4 betas4 24 8 4 [7, 5, 4, 4]] : List ℤ).sum = _
  rw [classSum4_7_5_4_1, classSum4_7_5_4_2, classSum4_7_5_4_3, classSum4_7_5_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_5_5_1 : classSum order4 betas4 24 10 1 [7, 5, 5, 1] = (26297866565527636890678067200) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_5_5_2 : classSum order4 betas4 24 9 2 [7, 5, 5, 2] = (575379288351504315334656000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_5_5_3 : classSum order4 betas4 24 8 3 [7, 5, 5, 3] = (3529203576318925916995584000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_5_5_4 : classSum order4 betas4 24 7 4 [7, 5, 5, 4] = (-5273842437152621896531968000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_5_5_5 : classSum order4 betas4 24 6 5 [7, 5, 5, 5] = (1881596641032291253380710400) := by
  decide +kernel

private theorem classSum4_7_5_5 : classSum order4 betas4 25 11 5 [7, 5, 5] = (27010203634077736479857049600) := by
  change ([classSum order4 betas4 24 10 1 [7, 5, 5, 1],
    classSum order4 betas4 24 9 2 [7, 5, 5, 2],
    classSum order4 betas4 24 8 3 [7, 5, 5, 3],
    classSum order4 betas4 24 7 4 [7, 5, 5, 4],
    classSum order4 betas4 24 6 5 [7, 5, 5, 5]] : List ℤ).sum = _
  rw [classSum4_7_5_5_1, classSum4_7_5_5_2, classSum4_7_5_5_3, classSum4_7_5_5_4, classSum4_7_5_5_5]
  norm_num

private theorem classSum4_7_5 : classSum order4 betas4 26 16 5 [7, 5] = (80682167079819822170426572800) := by
  change ([classSum order4 betas4 25 15 1 [7, 5, 1],
    classSum order4 betas4 25 14 2 [7, 5, 2],
    classSum order4 betas4 25 13 3 [7, 5, 3],
    classSum order4 betas4 25 12 4 [7, 5, 4],
    classSum order4 betas4 25 11 5 [7, 5, 5]] : List ℤ).sum = _
  rw [classSum4_7_5_1, classSum4_7_5_2, classSum4_7_5_3, classSum4_7_5_4, classSum4_7_5_5]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_6_1 : classSum order4 betas4 25 14 1 [7, 6, 1] = (-8246065653307213008076800000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_6_2 : classSum order4 betas4 25 13 2 [7, 6, 2] = (34285450149658816437288960000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_6_3 : classSum order4 betas4 25 12 3 [7, 6, 3] = (-57044432027765044692910080000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_6_4_1 : classSum order4 betas4 24 10 1 [7, 6, 4, 1] = (19164410232736299802951680000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_6_4_2 : classSum order4 betas4 24 9 2 [7, 6, 4, 2] = (2240508117370031308800000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_6_4_3 : classSum order4 betas4 24 8 3 [7, 6, 4, 3] = (-3652028231313151033344000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_6_4_4 : classSum order4 betas4 24 7 4 [7, 6, 4, 4] = (-362962315013945072025600000) := by
  decide +kernel

private theorem classSum4_7_6_4 : classSum order4 betas4 25 11 4 [7, 6, 4] = (17389927803779235006382080000) := by
  change ([classSum order4 betas4 24 10 1 [7, 6, 4, 1],
    classSum order4 betas4 24 9 2 [7, 6, 4, 2],
    classSum order4 betas4 24 8 3 [7, 6, 4, 3],
    classSum order4 betas4 24 7 4 [7, 6, 4, 4]] : List ℤ).sum = _
  rw [classSum4_7_6_4_1, classSum4_7_6_4_2, classSum4_7_6_4_3, classSum4_7_6_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_6_5_1 : classSum order4 betas4 24 9 1 [7, 6, 5, 1] = (2359255047590642968166400000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_6_5_2 : classSum order4 betas4 24 8 2 [7, 6, 5, 2] = (2437896882510331067105280000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_6_5_3 : classSum order4 betas4 24 7 3 [7, 6, 5, 3] = (-1839009062737321698263040000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_6_5_4 : classSum order4 betas4 24 6 4 [7, 6, 5, 4] = (235925504759064296816640000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_6_5_5 : classSum order4 betas4 24 5 5 [7, 6, 5, 5] = (-145184926005578028810240000) := by
  decide +kernel

private theorem classSum4_7_6_5 : classSum order4 betas4 25 10 5 [7, 6, 5] = (3048883446117138605015040000) := by
  change ([classSum order4 betas4 24 9 1 [7, 6, 5, 1],
    classSum order4 betas4 24 8 2 [7, 6, 5, 2],
    classSum order4 betas4 24 7 3 [7, 6, 5, 3],
    classSum order4 betas4 24 6 4 [7, 6, 5, 4],
    classSum order4 betas4 24 5 5 [7, 6, 5, 5]] : List ℤ).sum = _
  rw [classSum4_7_6_5_1, classSum4_7_6_5_2, classSum4_7_6_5_3, classSum4_7_6_5_4, classSum4_7_6_5_5]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_6_6_1 : classSum order4 betas4 24 8 1 [7, 6, 6, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_6_6_2 : classSum order4 betas4 24 7 2 [7, 6, 6, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_6_6_3 : classSum order4 betas4 24 6 3 [7, 6, 6, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_6_6_4 : classSum order4 betas4 24 5 4 [7, 6, 6, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_6_6_5 : classSum order4 betas4 24 4 5 [7, 6, 6, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_6_6_6 : classSum order4 betas4 24 3 6 [7, 6, 6, 6] = (0) := by
  decide +kernel

private theorem classSum4_7_6_6 : classSum order4 betas4 25 9 6 [7, 6, 6] = (0) := by
  change ([classSum order4 betas4 24 8 1 [7, 6, 6, 1],
    classSum order4 betas4 24 7 2 [7, 6, 6, 2],
    classSum order4 betas4 24 6 3 [7, 6, 6, 3],
    classSum order4 betas4 24 5 4 [7, 6, 6, 4],
    classSum order4 betas4 24 4 5 [7, 6, 6, 5],
    classSum order4 betas4 24 3 6 [7, 6, 6, 6]] : List ℤ).sum = _
  rw [classSum4_7_6_6_1, classSum4_7_6_6_2, classSum4_7_6_6_3, classSum4_7_6_6_4, classSum4_7_6_6_5, classSum4_7_6_6_6]
  norm_num

private theorem classSum4_7_6 : classSum order4 betas4 26 15 6 [7, 6] = (-10566236281517067652300800000) := by
  change ([classSum order4 betas4 25 14 1 [7, 6, 1],
    classSum order4 betas4 25 13 2 [7, 6, 2],
    classSum order4 betas4 25 12 3 [7, 6, 3],
    classSum order4 betas4 25 11 4 [7, 6, 4],
    classSum order4 betas4 25 10 5 [7, 6, 5],
    classSum order4 betas4 25 9 6 [7, 6, 6]] : List ℤ).sum = _
  rw [classSum4_7_6_1, classSum4_7_6_2, classSum4_7_6_3, classSum4_7_6_4, classSum4_7_6_5, classSum4_7_6_6]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_7_1 : classSum order4 betas4 25 13 1 [7, 7, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_7_2 : classSum order4 betas4 25 12 2 [7, 7, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_7_3 : classSum order4 betas4 25 11 3 [7, 7, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_7_4 : classSum order4 betas4 25 10 4 [7, 7, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_7_5 : classSum order4 betas4 25 9 5 [7, 7, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_7_6 : classSum order4 betas4 25 8 6 [7, 7, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_7_7_7 : classSum order4 betas4 25 7 7 [7, 7, 7] = (0) := by
  decide +kernel

private theorem classSum4_7_7 : classSum order4 betas4 26 14 7 [7, 7] = (0) := by
  change ([classSum order4 betas4 25 13 1 [7, 7, 1],
    classSum order4 betas4 25 12 2 [7, 7, 2],
    classSum order4 betas4 25 11 3 [7, 7, 3],
    classSum order4 betas4 25 10 4 [7, 7, 4],
    classSum order4 betas4 25 9 5 [7, 7, 5],
    classSum order4 betas4 25 8 6 [7, 7, 6],
    classSum order4 betas4 25 7 7 [7, 7, 7]] : List ℤ).sum = _
  rw [classSum4_7_7_1, classSum4_7_7_2, classSum4_7_7_3, classSum4_7_7_4, classSum4_7_7_5, classSum4_7_7_6, classSum4_7_7_7]
  norm_num

private theorem classSum4_7 : classSum order4 betas4 27 21 7 [7] = (17296760143686968620823347200000) := by
  change ([classSum order4 betas4 26 20 1 [7, 1],
    classSum order4 betas4 26 19 2 [7, 2],
    classSum order4 betas4 26 18 3 [7, 3],
    classSum order4 betas4 26 17 4 [7, 4],
    classSum order4 betas4 26 16 5 [7, 5],
    classSum order4 betas4 26 15 6 [7, 6],
    classSum order4 betas4 26 14 7 [7, 7]] : List ℤ).sum = _
  rw [classSum4_7_1, classSum4_7_2, classSum4_7_3, classSum4_7_4, classSum4_7_5, classSum4_7_6, classSum4_7_7]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_1 : classSum order4 betas4 26 19 1 [8, 1] = (1053994337083243742692746240000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_2 : classSum order4 betas4 26 18 2 [8, 2] = (4842569178968412674802539520000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_3_1 : classSum order4 betas4 25 16 1 [8, 3, 1] = (916110602416277663767916544000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_3_2 : classSum order4 betas4 25 15 2 [8, 3, 2] = (-224470698786030240259043328000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_3_3 : classSum order4 betas4 25 14 3 [8, 3, 3] = (136607094849651735921131520000) := by
  decide +kernel

private theorem classSum4_8_3 : classSum order4 betas4 26 17 3 [8, 3] = (828246998479899159430004736000) := by
  change ([classSum order4 betas4 25 16 1 [8, 3, 1],
    classSum order4 betas4 25 15 2 [8, 3, 2],
    classSum order4 betas4 25 14 3 [8, 3, 3]] : List ℤ).sum = _
  rw [classSum4_8_3_1, classSum4_8_3_2, classSum4_8_3_3]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_4_1 : classSum order4 betas4 25 15 1 [8, 4, 1] = (16369728769573147073064960000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_4_2 : classSum order4 betas4 25 14 2 [8, 4, 2] = (180966533797176240165212160000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_4_3 : classSum order4 betas4 25 13 3 [8, 4, 3] = (-5171914254533067938856960000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_4_4_1 : classSum order4 betas4 24 11 1 [8, 4, 4, 1] = (-5204980420165253984256000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_4_4_2 : classSum order4 betas4 24 10 2 [8, 4, 4, 2] = (-6616500534108373708800000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_4_4_3 : classSum order4 betas4 24 9 3 [8, 4, 4, 3] = (-10568756853149108937523200000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_4_4_4 : classSum order4 betas4 24 8 4 [8, 4, 4, 4] = (0) := by
  decide +kernel

private theorem classSum4_8_4_4 : classSum order4 betas4 25 12 4 [8, 4, 4] = (-22390237807422736630579200000) := by
  change ([classSum order4 betas4 24 11 1 [8, 4, 4, 1],
    classSum order4 betas4 24 10 2 [8, 4, 4, 2],
    classSum order4 betas4 24 9 3 [8, 4, 4, 3],
    classSum order4 betas4 24 8 4 [8, 4, 4, 4]] : List ℤ).sum = _
  rw [classSum4_8_4_4_1, classSum4_8_4_4_2, classSum4_8_4_4_3, classSum4_8_4_4_4]
  norm_num

private theorem classSum4_8_4 : classSum order4 betas4 26 16 4 [8, 4] = (169774110504793582668840960000) := by
  change ([classSum order4 betas4 25 15 1 [8, 4, 1],
    classSum order4 betas4 25 14 2 [8, 4, 2],
    classSum order4 betas4 25 13 3 [8, 4, 3],
    classSum order4 betas4 25 12 4 [8, 4, 4]] : List ℤ).sum = _
  rw [classSum4_8_4_1, classSum4_8_4_2, classSum4_8_4_3, classSum4_8_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_5_1 : classSum order4 betas4 25 14 1 [8, 5, 1] = (-388199939055452151926538240000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_5_2 : classSum order4 betas4 25 13 2 [8, 5, 2] = (19380117697768051124060160000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_5_3 : classSum order4 betas4 25 12 3 [8, 5, 3] = (-6754499200062950799310848000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_5_4_1 : classSum order4 betas4 24 10 1 [8, 5, 4, 1] = (33304817088487909900615680000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_5_4_2 : classSum order4 betas4 24 9 2 [8, 5, 4, 2] = (63518405127440387604480000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_5_4_3 : classSum order4 betas4 24 8 3 [8, 5, 4, 3] = (-592838447856110284308480000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_5_4_4 : classSum order4 betas4 24 7 4 [8, 5, 4, 4] = (952776076911605814067200000) := by
  decide +kernel

private theorem classSum4_8_5_4 : classSum order4 betas4 25 11 4 [8, 5, 4] = (33728273122670845817978880000) := by
  change ([classSum order4 betas4 24 10 1 [8, 5, 4, 1],
    classSum order4 betas4 24 9 2 [8, 5, 4, 2],
    classSum order4 betas4 24 8 3 [8, 5, 4, 3],
    classSum order4 betas4 24 7 4 [8, 5, 4, 4]] : List ℤ).sum = _
  rw [classSum4_8_5_4_1, classSum4_8_5_4_2, classSum4_8_5_4_3, classSum4_8_5_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_5_5_1 : classSum order4 betas4 24 9 1 [8, 5, 5, 1] = (-22104404984349254886359040000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_5_5_2 : classSum order4 betas4 24 8 2 [8, 5, 5, 2] = (1355059309385394935562240000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_5_5_3 : classSum order4 betas4 24 7 3 [8, 5, 5, 3] = (525085482386840537530368000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_5_5_4 : classSum order4 betas4 24 6 4 [8, 5, 5, 4] = (2667773015352496279388160000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_5_5_5 : classSum order4 betas4 24 5 5 [8, 5, 5, 5] = (-2743995101505424744513536000) := by
  decide +kernel

private theorem classSum4_8_5_5 : classSum order4 betas4 25 10 5 [8, 5, 5] = (-20300482278729947878391808000) := by
  change ([classSum order4 betas4 24 9 1 [8, 5, 5, 1],
    classSum order4 betas4 24 8 2 [8, 5, 5, 2],
    classSum order4 betas4 24 7 3 [8, 5, 5, 3],
    classSum order4 betas4 24 6 4 [8, 5, 5, 4],
    classSum order4 betas4 24 5 5 [8, 5, 5, 5]] : List ℤ).sum = _
  rw [classSum4_8_5_5_1, classSum4_8_5_5_2, classSum4_8_5_5_3, classSum4_8_5_5_4, classSum4_8_5_5_5]
  norm_num

private theorem classSum4_8_5 : classSum order4 betas4 26 15 5 [8, 5] = (-362146529713806153662201856000) := by
  change ([classSum order4 betas4 25 14 1 [8, 5, 1],
    classSum order4 betas4 25 13 2 [8, 5, 2],
    classSum order4 betas4 25 12 3 [8, 5, 3],
    classSum order4 betas4 25 11 4 [8, 5, 4],
    classSum order4 betas4 25 10 5 [8, 5, 5]] : List ℤ).sum = _
  rw [classSum4_8_5_1, classSum4_8_5_2, classSum4_8_5_3, classSum4_8_5_4, classSum4_8_5_5]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_6_1 : classSum order4 betas4 25 13 1 [8, 6, 1] = (162885565607984041950167040000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_6_2 : classSum order4 betas4 25 12 2 [8, 6, 2] = (15353875387569708096307200000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_6_3 : classSum order4 betas4 25 11 3 [8, 6, 3] = (1478828711969111081779200000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_6_4 : classSum order4 betas4 25 10 4 [8, 6, 4] = (2381940192279014535168000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_6_5 : classSum order4 betas4 25 9 5 [8, 6, 5] = (-1143331292293926976880640000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_6_6 : classSum order4 betas4 25 8 6 [8, 6, 6] = (0) := by
  decide +kernel

private theorem classSum4_8_6 : classSum order4 betas4 26 14 6 [8, 6] = (180956878607507948686540800000) := by
  change ([classSum order4 betas4 25 13 1 [8, 6, 1],
    classSum order4 betas4 25 12 2 [8, 6, 2],
    classSum order4 betas4 25 11 3 [8, 6, 3],
    classSum order4 betas4 25 10 4 [8, 6, 4],
    classSum order4 betas4 25 9 5 [8, 6, 5],
    classSum order4 betas4 25 8 6 [8, 6, 6]] : List ℤ).sum = _
  rw [classSum4_8_6_1, classSum4_8_6_2, classSum4_8_6_3, classSum4_8_6_4, classSum4_8_6_5, classSum4_8_6_6]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_7_1 : classSum order4 betas4 25 12 1 [8, 7, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_7_2 : classSum order4 betas4 25 11 2 [8, 7, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_7_3 : classSum order4 betas4 25 10 3 [8, 7, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_7_4 : classSum order4 betas4 25 9 4 [8, 7, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_7_5 : classSum order4 betas4 25 8 5 [8, 7, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_7_6 : classSum order4 betas4 25 7 6 [8, 7, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_7_7 : classSum order4 betas4 25 6 7 [8, 7, 7] = (0) := by
  decide +kernel

private theorem classSum4_8_7 : classSum order4 betas4 26 13 7 [8, 7] = (0) := by
  change ([classSum order4 betas4 25 12 1 [8, 7, 1],
    classSum order4 betas4 25 11 2 [8, 7, 2],
    classSum order4 betas4 25 10 3 [8, 7, 3],
    classSum order4 betas4 25 9 4 [8, 7, 4],
    classSum order4 betas4 25 8 5 [8, 7, 5],
    classSum order4 betas4 25 7 6 [8, 7, 6],
    classSum order4 betas4 25 6 7 [8, 7, 7]] : List ℤ).sum = _
  rw [classSum4_8_7_1, classSum4_8_7_2, classSum4_8_7_3, classSum4_8_7_4, classSum4_8_7_5, classSum4_8_7_6, classSum4_8_7_7]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_8_1 : classSum order4 betas4 25 11 1 [8, 8, 1] = (-19190057049092319880089600000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_8_2 : classSum order4 betas4 25 10 2 [8, 8, 2] = (-19697322090040628531097600000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_8_3 : classSum order4 betas4 25 9 3 [8, 8, 3] = (1093928088305917786521600000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_8_4 : classSum order4 betas4 25 8 4 [8, 8, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_8_5 : classSum order4 betas4 25 7 5 [8, 8, 5] = (-1905552153823211628134400000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_8_6 : classSum order4 betas4 25 6 6 [8, 8, 6] = (1587960128186009690112000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_8_7 : classSum order4 betas4 25 5 7 [8, 8, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_8_8_8 : classSum order4 betas4 25 4 8 [8, 8, 8] = (0) := by
  decide +kernel

private theorem classSum4_8_8 : classSum order4 betas4 26 12 8 [8, 8] = (-38111043076464232562688000000) := by
  change ([classSum order4 betas4 25 11 1 [8, 8, 1],
    classSum order4 betas4 25 10 2 [8, 8, 2],
    classSum order4 betas4 25 9 3 [8, 8, 3],
    classSum order4 betas4 25 8 4 [8, 8, 4],
    classSum order4 betas4 25 7 5 [8, 8, 5],
    classSum order4 betas4 25 6 6 [8, 8, 6],
    classSum order4 betas4 25 5 7 [8, 8, 7],
    classSum order4 betas4 25 4 8 [8, 8, 8]] : List ℤ).sum = _
  rw [classSum4_8_8_1, classSum4_8_8_2, classSum4_8_8_3, classSum4_8_8_4, classSum4_8_8_5, classSum4_8_8_6, classSum4_8_8_7, classSum4_8_8_8]
  norm_num

private theorem classSum4_8 : classSum order4 betas4 27 20 8 [8] = (6675283930853586722055782400000) := by
  change ([classSum order4 betas4 26 19 1 [8, 1],
    classSum order4 betas4 26 18 2 [8, 2],
    classSum order4 betas4 26 17 3 [8, 3],
    classSum order4 betas4 26 16 4 [8, 4],
    classSum order4 betas4 26 15 5 [8, 5],
    classSum order4 betas4 26 14 6 [8, 6],
    classSum order4 betas4 26 13 7 [8, 7],
    classSum order4 betas4 26 12 8 [8, 8]] : List ℤ).sum = _
  rw [classSum4_8_1, classSum4_8_2, classSum4_8_3, classSum4_8_4, classSum4_8_5, classSum4_8_6, classSum4_8_7, classSum4_8_8]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_1 : classSum order4 betas4 26 18 1 [9, 1] = (5108053714791836341397889024000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_2 : classSum order4 betas4 26 17 2 [9, 2] = (56140498924084877905354752000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_3_1 : classSum order4 betas4 25 15 1 [9, 3, 1] = (-1357063491507179922681126912000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_3_2 : classSum order4 betas4 25 14 2 [9, 3, 2] = (434841349924458055292313600000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_3_3 : classSum order4 betas4 25 13 3 [9, 3, 3] = (6119045495715633146265600000) := by
  decide +kernel

private theorem classSum4_9_3 : classSum order4 betas4 26 16 3 [9, 3] = (-916103096087006234242547712000) := by
  change ([classSum order4 betas4 25 15 1 [9, 3, 1],
    classSum order4 betas4 25 14 2 [9, 3, 2],
    classSum order4 betas4 25 13 3 [9, 3, 3]] : List ℤ).sum = _
  rw [classSum4_9_3_1, classSum4_9_3_2, classSum4_9_3_3]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_4_1 : classSum order4 betas4 25 14 1 [9, 4, 1] = (198973146679131635306496000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_4_2 : classSum order4 betas4 25 13 2 [9, 4, 2] = (-9121699791011036771942400000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_4_3 : classSum order4 betas4 25 12 3 [9, 4, 3] = (-1552143116476385995161600000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_4_4_1 : classSum order4 betas4 24 10 1 [9, 4, 4, 1] = (-16081247012423399718912000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_4_4_2 : classSum order4 betas4 24 9 2 [9, 4, 4, 2] = (-393209174598440494694400000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_4_4_3 : classSum order4 betas4 24 8 3 [9, 4, 4, 3] = (-4887388394528052046233600000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_4_4_4 : classSum order4 betas4 24 7 4 [9, 4, 4, 4] = (-1020831510976720515072000000) := by
  decide +kernel

private theorem classSum4_9_4_4 : classSum order4 betas4 25 11 4 [9, 4, 4] = (-22382676092526612774912000000) := by
  change ([classSum order4 betas4 24 10 1 [9, 4, 4, 1],
    classSum order4 betas4 24 9 2 [9, 4, 4, 2],
    classSum order4 betas4 24 8 3 [9, 4, 4, 3],
    classSum order4 betas4 24 7 4 [9, 4, 4, 4]] : List ℤ).sum = _
  rw [classSum4_9_4_4_1, classSum4_9_4_4_2, classSum4_9_4_4_3, classSum4_9_4_4_4]
  norm_num

private theorem classSum4_9_4 : classSum order4 betas4 26 15 4 [9, 4] = (165916627679117599764480000000) := by
  change ([classSum order4 betas4 25 14 1 [9, 4, 1],
    classSum order4 betas4 25 13 2 [9, 4, 2],
    classSum order4 betas4 25 12 3 [9, 4, 3],
    classSum order4 betas4 25 11 4 [9, 4, 4]] : List ℤ).sum = _
  rw [classSum4_9_4_1, classSum4_9_4_2, classSum4_9_4_3, classSum4_9_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_5_1 : classSum order4 betas4 25 13 1 [9, 5, 1] = (52516762501569361630322688000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_5_2 : classSum order4 betas4 25 12 2 [9, 5, 2] = (-11914035411057134782242816000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_5_3 : classSum order4 betas4 25 11 3 [9, 5, 3] = (4016230294152040856027136000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_5_4 : classSum order4 betas4 25 10 4 [9, 5, 4] = (27978345115658265968640000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_5_5 : classSum order4 betas4 25 9 5 [9, 5, 5] = (-406517792815618480668672000) := by
  decide +kernel

private theorem classSum4_9_5 : classSum order4 betas4 26 14 5 [9, 5] = (72190784707506915192078336000) := by
  change ([classSum order4 betas4 25 13 1 [9, 5, 1],
    classSum order4 betas4 25 12 2 [9, 5, 2],
    classSum order4 betas4 25 11 3 [9, 5, 3],
    classSum order4 betas4 25 10 4 [9, 5, 4],
    classSum order4 betas4 25 9 5 [9, 5, 5]] : List ℤ).sum = _
  rw [classSum4_9_5_1, classSum4_9_5_2, classSum4_9_5_3, classSum4_9_5_4, classSum4_9_5_5]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_6_1 : classSum order4 betas4 25 12 1 [9, 6, 1] = (-236432354891101981387776000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_6_2 : classSum order4 betas4 25 11 2 [9, 6, 2] = (36162462275428612451328000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_6_3 : classSum order4 betas4 25 10 3 [9, 6, 3] = (-4386520730345428426752000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_6_4 : classSum order4 betas4 25 9 4 [9, 6, 4] = (-6477869094346103021568000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_6_5 : classSum order4 betas4 25 8 5 [9, 6, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_6_6 : classSum order4 betas4 25 7 6 [9, 6, 6] = (0) := by
  decide +kernel

private theorem classSum4_9_6 : classSum order4 betas4 26 13 6 [9, 6] = (-211134282440364900384768000000) := by
  change ([classSum order4 betas4 25 12 1 [9, 6, 1],
    classSum order4 betas4 25 11 2 [9, 6, 2],
    classSum order4 betas4 25 10 3 [9, 6, 3],
    classSum order4 betas4 25 9 4 [9, 6, 4],
    classSum order4 betas4 25 8 5 [9, 6, 5],
    classSum order4 betas4 25 7 6 [9, 6, 6]] : List ℤ).sum = _
  rw [classSum4_9_6_1, classSum4_9_6_2, classSum4_9_6_3, classSum4_9_6_4, classSum4_9_6_5, classSum4_9_6_6]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_7_1 : classSum order4 betas4 25 11 1 [9, 7, 1] = (-8448405319023534599454720000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_7_2 : classSum order4 betas4 25 10 2 [9, 7, 2] = (-3585737197390465231994880000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_7_3 : classSum order4 betas4 25 9 3 [9, 7, 3] = (3877572715128400851763200000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_7_4 : classSum order4 betas4 25 8 4 [9, 7, 4] = (-715842343499725003161600000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_7_5 : classSum order4 betas4 25 7 5 [9, 7, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_7_6 : classSum order4 betas4 25 6 6 [9, 7, 6] = (4032914611266056355840000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_7_7 : classSum order4 betas4 25 5 7 [9, 7, 7] = (0) := by
  decide +kernel

private theorem classSum4_9_7 : classSum order4 betas4 26 12 7 [9, 7] = (-4839497533519267627008000000) := by
  change ([classSum order4 betas4 25 11 1 [9, 7, 1],
    classSum order4 betas4 25 10 2 [9, 7, 2],
    classSum order4 betas4 25 9 3 [9, 7, 3],
    classSum order4 betas4 25 8 4 [9, 7, 4],
    classSum order4 betas4 25 7 5 [9, 7, 5],
    classSum order4 betas4 25 6 6 [9, 7, 6],
    classSum order4 betas4 25 5 7 [9, 7, 7]] : List ℤ).sum = _
  rw [classSum4_9_7_1, classSum4_9_7_2, classSum4_9_7_3, classSum4_9_7_4, classSum4_9_7_5, classSum4_9_7_6, classSum4_9_7_7]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_8_1 : classSum order4 betas4 25 10 1 [9, 8, 1] = (22772524504948998222643200000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_8_2 : classSum order4 betas4 25 9 2 [9, 8, 2] = (-799861397901101177241600000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_8_3 : classSum order4 betas4 25 8 3 [9, 8, 3] = (-3411173608695872667648000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_8_4 : classSum order4 betas4 25 7 4 [9, 8, 4] = (1058640085457339793408000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_8_5 : classSum order4 betas4 25 6 5 [9, 8, 5] = (846912068365871834726400000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_8_6 : classSum order4 betas4 25 5 6 [9, 8, 6] = (705760056971559862272000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_8_7 : classSum order4 betas4 25 4 7 [9, 8, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_8_8 : classSum order4 betas4 25 3 8 [9, 8, 8] = (0) := by
  decide +kernel

private theorem classSum4_9_8 : classSum order4 betas4 26 11 8 [9, 8] = (21172801709146795868160000000) := by
  change ([classSum order4 betas4 25 10 1 [9, 8, 1],
    classSum order4 betas4 25 9 2 [9, 8, 2],
    classSum order4 betas4 25 8 3 [9, 8, 3],
    classSum order4 betas4 25 7 4 [9, 8, 4],
    classSum order4 betas4 25 6 5 [9, 8, 5],
    classSum order4 betas4 25 5 6 [9, 8, 6],
    classSum order4 betas4 25 4 7 [9, 8, 7],
    classSum order4 betas4 25 3 8 [9, 8, 8]] : List ℤ).sum = _
  rw [classSum4_9_8_1, classSum4_9_8_2, classSum4_9_8_3, classSum4_9_8_4, classSum4_9_8_5, classSum4_9_8_6, classSum4_9_8_7, classSum4_9_8_8]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_9_1 : classSum order4 betas4 25 9 1 [9, 9, 1] = (-29406669040481660928000000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_9_2 : classSum order4 betas4 25 8 2 [9, 9, 2] = (967152670664730181632000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_9_3 : classSum order4 betas4 25 7 3 [9, 9, 3] = (-418228181909072510976000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_9_4 : classSum order4 betas4 25 6 4 [9, 9, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_9_5 : classSum order4 betas4 25 5 5 [9, 9, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_9_6 : classSum order4 betas4 25 4 6 [9, 9, 6] = (-1254684545727217532928000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_9_7 : classSum order4 betas4 25 3 7 [9, 9, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_9_8 : classSum order4 betas4 25 2 8 [9, 9, 8] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_9_9_9 : classSum order4 betas4 25 1 9 [9, 9, 9] = (0) := by
  decide +kernel

private theorem classSum4_9_9 : classSum order4 betas4 26 10 9 [9, 9] = (-30112429097453220790272000000) := by
  change ([classSum order4 betas4 25 9 1 [9, 9, 1],
    classSum order4 betas4 25 8 2 [9, 9, 2],
    classSum order4 betas4 25 7 3 [9, 9, 3],
    classSum order4 betas4 25 6 4 [9, 9, 4],
    classSum order4 betas4 25 5 5 [9, 9, 5],
    classSum order4 betas4 25 4 6 [9, 9, 6],
    classSum order4 betas4 25 3 7 [9, 9, 7],
    classSum order4 betas4 25 2 8 [9, 9, 8],
    classSum order4 betas4 25 1 9 [9, 9, 9]] : List ℤ).sum = _
  rw [classSum4_9_9_1, classSum4_9_9_2, classSum4_9_9_3, classSum4_9_9_4, classSum4_9_9_5, classSum4_9_9_6, classSum4_9_9_7, classSum4_9_9_8, classSum4_9_9_9]
  norm_num

private theorem classSum4_9 : classSum order4 betas4 27 19 9 [9] = (4261285122653348907083366400000) := by
  change ([classSum order4 betas4 26 18 1 [9, 1],
    classSum order4 betas4 26 17 2 [9, 2],
    classSum order4 betas4 26 16 3 [9, 3],
    classSum order4 betas4 26 15 4 [9, 4],
    classSum order4 betas4 26 14 5 [9, 5],
    classSum order4 betas4 26 13 6 [9, 6],
    classSum order4 betas4 26 12 7 [9, 7],
    classSum order4 betas4 26 11 8 [9, 8],
    classSum order4 betas4 26 10 9 [9, 9]] : List ℤ).sum = _
  rw [classSum4_9_1, classSum4_9_2, classSum4_9_3, classSum4_9_4, classSum4_9_5, classSum4_9_6, classSum4_9_7, classSum4_9_8, classSum4_9_9]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_1 : classSum order4 betas4 26 17 1 [10, 1] = (-4551548200449536549149286400000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_2 : classSum order4 betas4 26 16 2 [10, 2] = (868645375190105944614543360000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_3_1 : classSum order4 betas4 25 14 1 [10, 3, 1] = (90200546281321422647500800000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_3_2 : classSum order4 betas4 25 13 2 [10, 3, 2] = (3924319983452277650841600000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_3_3 : classSum order4 betas4 25 12 3 [10, 3, 3] = (1076956239316839799357440000) := by
  decide +kernel

private theorem classSum4_10_3 : classSum order4 betas4 26 15 3 [10, 3] = (95201822504090540097699840000) := by
  change ([classSum order4 betas4 25 14 1 [10, 3, 1],
    classSum order4 betas4 25 13 2 [10, 3, 2],
    classSum order4 betas4 25 12 3 [10, 3, 3]] : List ℤ).sum = _
  rw [classSum4_10_3_1, classSum4_10_3_2, classSum4_10_3_3]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_4_1 : classSum order4 betas4 25 13 1 [10, 4, 1] = (-166999868543703662501658624000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_4_2 : classSum order4 betas4 25 12 2 [10, 4, 2] = (3168661010071740478783488000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_4_3 : classSum order4 betas4 25 11 3 [10, 4, 3] = (-10104265912796540896739328000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_4_4 : classSum order4 betas4 25 10 4 [10, 4, 4] = (9505075624427686573670400000) := by
  decide +kernel

private theorem classSum4_10_4 : classSum order4 betas4 26 14 4 [10, 4] = (-164430397822000776345944064000) := by
  change ([classSum order4 betas4 25 13 1 [10, 4, 1],
    classSum order4 betas4 25 12 2 [10, 4, 2],
    classSum order4 betas4 25 11 3 [10, 4, 3],
    classSum order4 betas4 25 10 4 [10, 4, 4]] : List ℤ).sum = _
  rw [classSum4_10_4_1, classSum4_10_4_2, classSum4_10_4_3, classSum4_10_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_5_1 : classSum order4 betas4 25 12 1 [10, 5, 1] = (-35077990220513886585139200000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_5_2 : classSum order4 betas4 25 11 2 [10, 5, 2] = (-2924724288475504963768320000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_5_3 : classSum order4 betas4 25 10 3 [10, 5, 3] = (-168822286643831859118080000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_5_4 : classSum order4 betas4 25 9 4 [10, 5, 4] = (-3419105007431362578481152000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_5_5 : classSum order4 betas4 25 8 5 [10, 5, 5] = (5575101158614196306313216000) := by
  decide +kernel

private theorem classSum4_10_5 : classSum order4 betas4 26 13 5 [10, 5] = (-36015540644450389680193536000) := by
  change ([classSum order4 betas4 25 12 1 [10, 5, 1],
    classSum order4 betas4 25 11 2 [10, 5, 2],
    classSum order4 betas4 25 10 3 [10, 5, 3],
    classSum order4 betas4 25 9 4 [10, 5, 4],
    classSum order4 betas4 25 8 5 [10, 5, 5]] : List ℤ).sum = _
  rw [classSum4_10_5_1, classSum4_10_5_2, classSum4_10_5_3, classSum4_10_5_4, classSum4_10_5_5]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_6_1 : classSum order4 betas4 25 11 1 [10, 6, 1] = (5858841907233083783798784000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_6_2 : classSum order4 betas4 25 10 2 [10, 6, 2] = (1520719678948588337995776000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_6_3 : classSum order4 betas4 25 9 3 [10, 6, 3] = (3950912014170313209937920000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_6_4 : classSum order4 betas4 25 8 4 [10, 6, 4] = (2564933692765211842314240000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_6_5 : classSum order4 betas4 25 7 5 [10, 6, 5] = (1016294482039046201671680000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_6_6 : classSum order4 betas4 25 6 6 [10, 6, 6] = (3387648273463487338905600000) := by
  decide +kernel

private theorem classSum4_10_6 : classSum order4 betas4 26 12 6 [10, 6] = (18299350048619730714624000000) := by
  change ([classSum order4 betas4 25 11 1 [10, 6, 1],
    classSum order4 betas4 25 10 2 [10, 6, 2],
    classSum order4 betas4 25 9 3 [10, 6, 3],
    classSum order4 betas4 25 8 4 [10, 6, 4],
    classSum order4 betas4 25 7 5 [10, 6, 5],
    classSum order4 betas4 25 6 6 [10, 6, 6]] : List ℤ).sum = _
  rw [classSum4_10_6_1, classSum4_10_6_2, classSum4_10_6_3, classSum4_10_6_4, classSum4_10_6_5, classSum4_10_6_6]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_7_1 : classSum order4 betas4 25 10 1 [10, 7, 1] = (38007750050983180694274048000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_7_2 : classSum order4 betas4 25 9 2 [10, 7, 2] = (1003439566715635647037440000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_7_3 : classSum order4 betas4 25 8 3 [10, 7, 3] = (1542589838809266556108800000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_7_4 : classSum order4 betas4 25 7 4 [10, 7, 4] = (417406662266036832829440000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_7_5 : classSum order4 betas4 25 6 5 [10, 7, 5] = (-1045331467240161807433728000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_7_6 : classSum order4 betas4 25 5 6 [10, 7, 6] = (-725924630027890144051200000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_7_7 : classSum order4 betas4 25 4 7 [10, 7, 7] = (0) := by
  decide +kernel

private theorem classSum4_10_7 : classSum order4 betas4 26 11 7 [10, 7] = (39199930021506067778764800000) := by
  change ([classSum order4 betas4 25 10 1 [10, 7, 1],
    classSum order4 betas4 25 9 2 [10, 7, 2],
    classSum order4 betas4 25 8 3 [10, 7, 3],
    classSum order4 betas4 25 7 4 [10, 7, 4],
    classSum order4 betas4 25 6 5 [10, 7, 5],
    classSum order4 betas4 25 5 6 [10, 7, 6],
    classSum order4 betas4 25 4 7 [10, 7, 7]] : List ℤ).sum = _
  rw [classSum4_10_7_1, classSum4_10_7_2, classSum4_10_7_3, classSum4_10_7_4, classSum4_10_7_5, classSum4_10_7_6, classSum4_10_7_7]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_8_1 : classSum order4 betas4 25 9 1 [10, 8, 1] = (-1693824136731743669452800000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_8_2 : classSum order4 betas4 25 8 2 [10, 8, 2] = (7579863011874552920801280000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_8_3 : classSum order4 betas4 25 7 3 [10, 8, 3] = (2371353791424441137233920000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_8_4 : classSum order4 betas4 25 6 4 [10, 8, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_8_5 : classSum order4 betas4 25 5 5 [10, 8, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_8_6 : classSum order4 betas4 25 4 6 [10, 8, 6] = (-635184051274403876044800000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_8_7 : classSum order4 betas4 25 3 7 [10, 8, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_8_8 : classSum order4 betas4 25 2 8 [10, 8, 8] = (0) := by
  decide +kernel

private theorem classSum4_10_8 : classSum order4 betas4 26 10 8 [10, 8] = (7622208615292846512537600000) := by
  change ([classSum order4 betas4 25 9 1 [10, 8, 1],
    classSum order4 betas4 25 8 2 [10, 8, 2],
    classSum order4 betas4 25 7 3 [10, 8, 3],
    classSum order4 betas4 25 6 4 [10, 8, 4],
    classSum order4 betas4 25 5 5 [10, 8, 5],
    classSum order4 betas4 25 4 6 [10, 8, 6],
    classSum order4 betas4 25 3 7 [10, 8, 7],
    classSum order4 betas4 25 2 8 [10, 8, 8]] : List ℤ).sum = _
  rw [classSum4_10_8_1, classSum4_10_8_2, classSum4_10_8_3, classSum4_10_8_4, classSum4_10_8_5, classSum4_10_8_6, classSum4_10_8_7, classSum4_10_8_8]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_9_1 : classSum order4 betas4 25 8 1 [10, 9, 1] = (2568966607376477898670080000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_9_2 : classSum order4 betas4 25 7 2 [10, 9, 2] = (366995229625211128381440000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_9_3 : classSum order4 betas4 25 6 3 [10, 9, 3] = (-225843218230899155927040000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_9_4 : classSum order4 betas4 25 5 4 [10, 9, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_9_5 : classSum order4 betas4 25 4 5 [10, 9, 5] = (677529654692697467781120000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_9_6 : classSum order4 betas4 25 3 6 [10, 9, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_9_7 : classSum order4 betas4 25 2 7 [10, 9, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_9_8 : classSum order4 betas4 25 1 8 [10, 9, 8] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_9_9 : classSum order4 betas4 25 0 9 [10, 9, 9] = (0) := by
  decide +kernel

private theorem classSum4_10_9 : classSum order4 betas4 26 9 9 [10, 9] = (3387648273463487338905600000) := by
  change ([classSum order4 betas4 25 8 1 [10, 9, 1],
    classSum order4 betas4 25 7 2 [10, 9, 2],
    classSum order4 betas4 25 6 3 [10, 9, 3],
    classSum order4 betas4 25 5 4 [10, 9, 4],
    classSum order4 betas4 25 4 5 [10, 9, 5],
    classSum order4 betas4 25 3 6 [10, 9, 6],
    classSum order4 betas4 25 2 7 [10, 9, 7],
    classSum order4 betas4 25 1 8 [10, 9, 8],
    classSum order4 betas4 25 0 9 [10, 9, 9]] : List ℤ).sum = _
  rw [classSum4_10_9_1, classSum4_10_9_2, classSum4_10_9_3, classSum4_10_9_4, classSum4_10_9_5, classSum4_10_9_6, classSum4_10_9_7, classSum4_10_9_8, classSum4_10_9_9]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_10_10 : classSum order4 betas4 26 8 10 [10, 10] = (0) := by
  decide +kernel

private theorem classSum4_10 : classSum order4 betas4 27 18 10 [10] = (-3719637804262909098118348800000) := by
  change ([classSum order4 betas4 26 17 1 [10, 1],
    classSum order4 betas4 26 16 2 [10, 2],
    classSum order4 betas4 26 15 3 [10, 3],
    classSum order4 betas4 26 14 4 [10, 4],
    classSum order4 betas4 26 13 5 [10, 5],
    classSum order4 betas4 26 12 6 [10, 6],
    classSum order4 betas4 26 11 7 [10, 7],
    classSum order4 betas4 26 10 8 [10, 8],
    classSum order4 betas4 26 9 9 [10, 9],
    classSum order4 betas4 26 8 10 [10, 10]] : List ℤ).sum = _
  rw [classSum4_10_1, classSum4_10_2, classSum4_10_3, classSum4_10_4, classSum4_10_5, classSum4_10_6, classSum4_10_7, classSum4_10_8, classSum4_10_9, classSum4_10_10]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_1 : classSum order4 betas4 26 16 1 [11, 1] = (263312705811130213587148800000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_2 : classSum order4 betas4 26 15 2 [11, 2] = (6476144157698923253145600000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_3 : classSum order4 betas4 26 14 3 [11, 3] = (5625304835047774971494400000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_4_1 : classSum order4 betas4 25 12 1 [11, 4, 1] = (8590528217268706918809600000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_4_2 : classSum order4 betas4 25 11 2 [11, 4, 2] = (-4462901217404735603097600000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_4_3 : classSum order4 betas4 25 10 3 [11, 4, 3] = (-1306419914982852801331200000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_4_4 : classSum order4 betas4 25 9 4 [11, 4, 4] = (-1328112107210117195366400000) := by
  decide +kernel

private theorem classSum4_11_4 : classSum order4 betas4 26 13 4 [11, 4] = (1493094977671001319014400000) := by
  change ([classSum order4 betas4 25 12 1 [11, 4, 1],
    classSum order4 betas4 25 11 2 [11, 4, 2],
    classSum order4 betas4 25 10 3 [11, 4, 3],
    classSum order4 betas4 25 9 4 [11, 4, 4]] : List ℤ).sum = _
  rw [classSum4_11_4_1, classSum4_11_4_2, classSum4_11_4_3, classSum4_11_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_5_1 : classSum order4 betas4 25 11 1 [11, 5, 1] = (19630211870337529312051200000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_5_2 : classSum order4 betas4 25 10 2 [11, 5, 2] = (-1614082416008983009689600000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_5_3 : classSum order4 betas4 25 9 3 [11, 5, 3] = (-1905552153823211628134400000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_5_4 : classSum order4 betas4 25 8 4 [11, 5, 4] = (-173232013983928329830400000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_5_5 : classSum order4 betas4 25 7 5 [11, 5, 5] = (0) := by
  decide +kernel

private theorem classSum4_11_5 : classSum order4 betas4 26 12 5 [11, 5] = (15937345286521406344396800000) := by
  change ([classSum order4 betas4 25 11 1 [11, 5, 1],
    classSum order4 betas4 25 10 2 [11, 5, 2],
    classSum order4 betas4 25 9 3 [11, 5, 3],
    classSum order4 betas4 25 8 4 [11, 5, 4],
    classSum order4 betas4 25 7 5 [11, 5, 5]] : List ℤ).sum = _
  rw [classSum4_11_5_1, classSum4_11_5_2, classSum4_11_5_3, classSum4_11_5_4, classSum4_11_5_5]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_6_1 : classSum order4 betas4 25 10 1 [11, 6, 1] = (2620134211506915988684800000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_6_2 : classSum order4 betas4 25 9 2 [11, 6, 2] = (3924186316774820916019200000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_6_3 : classSum order4 betas4 25 8 3 [11, 6, 3] = (-481200038844245360640000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_6_4 : classSum order4 betas4 25 7 4 [11, 6, 4] = (-1443600116532736081920000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_6_5 : classSum order4 betas4 25 6 5 [11, 6, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_6_6 : classSum order4 betas4 25 5 6 [11, 6, 6] = (0) := by
  decide +kernel

private theorem classSum4_11_6 : classSum order4 betas4 26 11 6 [11, 6] = (4619520372904755462144000000) := by
  change ([classSum order4 betas4 25 10 1 [11, 6, 1],
    classSum order4 betas4 25 9 2 [11, 6, 2],
    classSum order4 betas4 25 8 3 [11, 6, 3],
    classSum order4 betas4 25 7 4 [11, 6, 4],
    classSum order4 betas4 25 6 5 [11, 6, 5],
    classSum order4 betas4 25 5 6 [11, 6, 6]] : List ℤ).sum = _
  rw [classSum4_11_6_1, classSum4_11_6_2, classSum4_11_6_3, classSum4_11_6_4, classSum4_11_6_5, classSum4_11_6_6]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_7_1 : classSum order4 betas4 25 9 1 [11, 7, 1] = (-3753360302985113812992000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_7_2 : classSum order4 betas4 25 8 2 [11, 7, 2] = (4743257525750418554880000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_7_3 : classSum order4 betas4 25 7 3 [11, 7, 3] = (1979794445530609483776000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_7_4 : classSum order4 betas4 25 6 4 [11, 7, 4] = (989897222765304741888000000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_7_5 : classSum order4 betas4 25 5 5 [11, 7, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_7_6 : classSum order4 betas4 25 4 6 [11, 7, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_7_7 : classSum order4 betas4 25 3 7 [11, 7, 7] = (0) := by
  decide +kernel

private theorem classSum4_11_7 : classSum order4 betas4 26 10 7 [11, 7] = (3959588891061218967552000000) := by
  change ([classSum order4 betas4 25 9 1 [11, 7, 1],
    classSum order4 betas4 25 8 2 [11, 7, 2],
    classSum order4 betas4 25 7 3 [11, 7, 3],
    classSum order4 betas4 25 6 4 [11, 7, 4],
    classSum order4 betas4 25 5 5 [11, 7, 5],
    classSum order4 betas4 25 4 6 [11, 7, 6],
    classSum order4 betas4 25 3 7 [11, 7, 7]] : List ℤ).sum = _
  rw [classSum4_11_7_1, classSum4_11_7_2, classSum4_11_7_3, classSum4_11_7_4, classSum4_11_7_5, classSum4_11_7_6, classSum4_11_7_7]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_8_1 : classSum order4 betas4 25 8 1 [11, 8, 1] = (2627352212089579669094400000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_8_2 : classSum order4 betas4 25 7 2 [11, 8, 2] = (375336030298511381299200000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_8_3 : classSum order4 betas4 25 6 3 [11, 8, 3] = (-230976018645237773107200000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_8_4 : classSum order4 betas4 25 5 4 [11, 8, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_8_5 : classSum order4 betas4 25 4 5 [11, 8, 5] = (692928055935713319321600000) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_8_6 : classSum order4 betas4 25 3 6 [11, 8, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_8_7 : classSum order4 betas4 25 2 7 [11, 8, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_8_8 : classSum order4 betas4 25 1 8 [11, 8, 8] = (0) := by
  decide +kernel

private theorem classSum4_11_8 : classSum order4 betas4 26 9 8 [11, 8] = (3464640279678566596608000000) := by
  change ([classSum order4 betas4 25 8 1 [11, 8, 1],
    classSum order4 betas4 25 7 2 [11, 8, 2],
    classSum order4 betas4 25 6 3 [11, 8, 3],
    classSum order4 betas4 25 5 4 [11, 8, 4],
    classSum order4 betas4 25 4 5 [11, 8, 5],
    classSum order4 betas4 25 3 6 [11, 8, 6],
    classSum order4 betas4 25 2 7 [11, 8, 7],
    classSum order4 betas4 25 1 8 [11, 8, 8]] : List ℤ).sum = _
  rw [classSum4_11_8_1, classSum4_11_8_2, classSum4_11_8_3, classSum4_11_8_4, classSum4_11_8_5, classSum4_11_8_6, classSum4_11_8_7, classSum4_11_8_8]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_9 : classSum order4 betas4 26 8 9 [11, 9] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_10 : classSum order4 betas4 26 7 10 [11, 10] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_11_11 : classSum order4 betas4 26 6 11 [11, 11] = (0) := by
  decide +kernel

private theorem classSum4_11 : classSum order4 betas4 27 17 11 [11] = (304888344611713860501504000000) := by
  change ([classSum order4 betas4 26 16 1 [11, 1],
    classSum order4 betas4 26 15 2 [11, 2],
    classSum order4 betas4 26 14 3 [11, 3],
    classSum order4 betas4 26 13 4 [11, 4],
    classSum order4 betas4 26 12 5 [11, 5],
    classSum order4 betas4 26 11 6 [11, 6],
    classSum order4 betas4 26 10 7 [11, 7],
    classSum order4 betas4 26 9 8 [11, 8],
    classSum order4 betas4 26 8 9 [11, 9],
    classSum order4 betas4 26 7 10 [11, 10],
    classSum order4 betas4 26 6 11 [11, 11]] : List ℤ).sum = _
  rw [classSum4_11_1, classSum4_11_2, classSum4_11_3, classSum4_11_4, classSum4_11_5, classSum4_11_6, classSum4_11_7, classSum4_11_8, classSum4_11_9, classSum4_11_10, classSum4_11_11]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_1 : classSum order4 betas4 26 15 1 [12, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_2 : classSum order4 betas4 26 14 2 [12, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_3 : classSum order4 betas4 26 13 3 [12, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_4_1 : classSum order4 betas4 25 11 1 [12, 4, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_4_2 : classSum order4 betas4 25 10 2 [12, 4, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_4_3 : classSum order4 betas4 25 9 3 [12, 4, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_4_4 : classSum order4 betas4 25 8 4 [12, 4, 4] = (0) := by
  decide +kernel

private theorem classSum4_12_4 : classSum order4 betas4 26 12 4 [12, 4] = (0) := by
  change ([classSum order4 betas4 25 11 1 [12, 4, 1],
    classSum order4 betas4 25 10 2 [12, 4, 2],
    classSum order4 betas4 25 9 3 [12, 4, 3],
    classSum order4 betas4 25 8 4 [12, 4, 4]] : List ℤ).sum = _
  rw [classSum4_12_4_1, classSum4_12_4_2, classSum4_12_4_3, classSum4_12_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_5_1 : classSum order4 betas4 25 10 1 [12, 5, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_5_2 : classSum order4 betas4 25 9 2 [12, 5, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_5_3 : classSum order4 betas4 25 8 3 [12, 5, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_5_4 : classSum order4 betas4 25 7 4 [12, 5, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_5_5 : classSum order4 betas4 25 6 5 [12, 5, 5] = (0) := by
  decide +kernel

private theorem classSum4_12_5 : classSum order4 betas4 26 11 5 [12, 5] = (0) := by
  change ([classSum order4 betas4 25 10 1 [12, 5, 1],
    classSum order4 betas4 25 9 2 [12, 5, 2],
    classSum order4 betas4 25 8 3 [12, 5, 3],
    classSum order4 betas4 25 7 4 [12, 5, 4],
    classSum order4 betas4 25 6 5 [12, 5, 5]] : List ℤ).sum = _
  rw [classSum4_12_5_1, classSum4_12_5_2, classSum4_12_5_3, classSum4_12_5_4, classSum4_12_5_5]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_6_1 : classSum order4 betas4 25 9 1 [12, 6, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_6_2 : classSum order4 betas4 25 8 2 [12, 6, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_6_3 : classSum order4 betas4 25 7 3 [12, 6, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_6_4 : classSum order4 betas4 25 6 4 [12, 6, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_6_5 : classSum order4 betas4 25 5 5 [12, 6, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_6_6 : classSum order4 betas4 25 4 6 [12, 6, 6] = (0) := by
  decide +kernel

private theorem classSum4_12_6 : classSum order4 betas4 26 10 6 [12, 6] = (0) := by
  change ([classSum order4 betas4 25 9 1 [12, 6, 1],
    classSum order4 betas4 25 8 2 [12, 6, 2],
    classSum order4 betas4 25 7 3 [12, 6, 3],
    classSum order4 betas4 25 6 4 [12, 6, 4],
    classSum order4 betas4 25 5 5 [12, 6, 5],
    classSum order4 betas4 25 4 6 [12, 6, 6]] : List ℤ).sum = _
  rw [classSum4_12_6_1, classSum4_12_6_2, classSum4_12_6_3, classSum4_12_6_4, classSum4_12_6_5, classSum4_12_6_6]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_7_1 : classSum order4 betas4 25 8 1 [12, 7, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_7_2 : classSum order4 betas4 25 7 2 [12, 7, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_7_3 : classSum order4 betas4 25 6 3 [12, 7, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_7_4 : classSum order4 betas4 25 5 4 [12, 7, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_7_5 : classSum order4 betas4 25 4 5 [12, 7, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_7_6 : classSum order4 betas4 25 3 6 [12, 7, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_7_7 : classSum order4 betas4 25 2 7 [12, 7, 7] = (0) := by
  decide +kernel

private theorem classSum4_12_7 : classSum order4 betas4 26 9 7 [12, 7] = (0) := by
  change ([classSum order4 betas4 25 8 1 [12, 7, 1],
    classSum order4 betas4 25 7 2 [12, 7, 2],
    classSum order4 betas4 25 6 3 [12, 7, 3],
    classSum order4 betas4 25 5 4 [12, 7, 4],
    classSum order4 betas4 25 4 5 [12, 7, 5],
    classSum order4 betas4 25 3 6 [12, 7, 6],
    classSum order4 betas4 25 2 7 [12, 7, 7]] : List ℤ).sum = _
  rw [classSum4_12_7_1, classSum4_12_7_2, classSum4_12_7_3, classSum4_12_7_4, classSum4_12_7_5, classSum4_12_7_6, classSum4_12_7_7]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_8 : classSum order4 betas4 26 8 8 [12, 8] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_9 : classSum order4 betas4 26 7 9 [12, 9] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_10 : classSum order4 betas4 26 6 10 [12, 10] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_11 : classSum order4 betas4 26 5 11 [12, 11] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_12_12 : classSum order4 betas4 26 4 12 [12, 12] = (0) := by
  decide +kernel

private theorem classSum4_12 : classSum order4 betas4 27 16 12 [12] = (0) := by
  change ([classSum order4 betas4 26 15 1 [12, 1],
    classSum order4 betas4 26 14 2 [12, 2],
    classSum order4 betas4 26 13 3 [12, 3],
    classSum order4 betas4 26 12 4 [12, 4],
    classSum order4 betas4 26 11 5 [12, 5],
    classSum order4 betas4 26 10 6 [12, 6],
    classSum order4 betas4 26 9 7 [12, 7],
    classSum order4 betas4 26 8 8 [12, 8],
    classSum order4 betas4 26 7 9 [12, 9],
    classSum order4 betas4 26 6 10 [12, 10],
    classSum order4 betas4 26 5 11 [12, 11],
    classSum order4 betas4 26 4 12 [12, 12]] : List ℤ).sum = _
  rw [classSum4_12_1, classSum4_12_2, classSum4_12_3, classSum4_12_4, classSum4_12_5, classSum4_12_6, classSum4_12_7, classSum4_12_8, classSum4_12_9, classSum4_12_10, classSum4_12_11, classSum4_12_12]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_1 : classSum order4 betas4 26 14 1 [13, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_2 : classSum order4 betas4 26 13 2 [13, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_3 : classSum order4 betas4 26 12 3 [13, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_4_1 : classSum order4 betas4 25 10 1 [13, 4, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_4_2 : classSum order4 betas4 25 9 2 [13, 4, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_4_3 : classSum order4 betas4 25 8 3 [13, 4, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_4_4 : classSum order4 betas4 25 7 4 [13, 4, 4] = (0) := by
  decide +kernel

private theorem classSum4_13_4 : classSum order4 betas4 26 11 4 [13, 4] = (0) := by
  change ([classSum order4 betas4 25 10 1 [13, 4, 1],
    classSum order4 betas4 25 9 2 [13, 4, 2],
    classSum order4 betas4 25 8 3 [13, 4, 3],
    classSum order4 betas4 25 7 4 [13, 4, 4]] : List ℤ).sum = _
  rw [classSum4_13_4_1, classSum4_13_4_2, classSum4_13_4_3, classSum4_13_4_4]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_5_1 : classSum order4 betas4 25 9 1 [13, 5, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_5_2 : classSum order4 betas4 25 8 2 [13, 5, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_5_3 : classSum order4 betas4 25 7 3 [13, 5, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_5_4 : classSum order4 betas4 25 6 4 [13, 5, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_5_5 : classSum order4 betas4 25 5 5 [13, 5, 5] = (0) := by
  decide +kernel

private theorem classSum4_13_5 : classSum order4 betas4 26 10 5 [13, 5] = (0) := by
  change ([classSum order4 betas4 25 9 1 [13, 5, 1],
    classSum order4 betas4 25 8 2 [13, 5, 2],
    classSum order4 betas4 25 7 3 [13, 5, 3],
    classSum order4 betas4 25 6 4 [13, 5, 4],
    classSum order4 betas4 25 5 5 [13, 5, 5]] : List ℤ).sum = _
  rw [classSum4_13_5_1, classSum4_13_5_2, classSum4_13_5_3, classSum4_13_5_4, classSum4_13_5_5]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_6_1 : classSum order4 betas4 25 8 1 [13, 6, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_6_2 : classSum order4 betas4 25 7 2 [13, 6, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_6_3 : classSum order4 betas4 25 6 3 [13, 6, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_6_4 : classSum order4 betas4 25 5 4 [13, 6, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_6_5 : classSum order4 betas4 25 4 5 [13, 6, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_6_6 : classSum order4 betas4 25 3 6 [13, 6, 6] = (0) := by
  decide +kernel

private theorem classSum4_13_6 : classSum order4 betas4 26 9 6 [13, 6] = (0) := by
  change ([classSum order4 betas4 25 8 1 [13, 6, 1],
    classSum order4 betas4 25 7 2 [13, 6, 2],
    classSum order4 betas4 25 6 3 [13, 6, 3],
    classSum order4 betas4 25 5 4 [13, 6, 4],
    classSum order4 betas4 25 4 5 [13, 6, 5],
    classSum order4 betas4 25 3 6 [13, 6, 6]] : List ℤ).sum = _
  rw [classSum4_13_6_1, classSum4_13_6_2, classSum4_13_6_3, classSum4_13_6_4, classSum4_13_6_5, classSum4_13_6_6]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_7 : classSum order4 betas4 26 8 7 [13, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_8 : classSum order4 betas4 26 7 8 [13, 8] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_9 : classSum order4 betas4 26 6 9 [13, 9] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_10 : classSum order4 betas4 26 5 10 [13, 10] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_11 : classSum order4 betas4 26 4 11 [13, 11] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_12 : classSum order4 betas4 26 3 12 [13, 12] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_13_13 : classSum order4 betas4 26 2 13 [13, 13] = (0) := by
  decide +kernel

private theorem classSum4_13 : classSum order4 betas4 27 15 13 [13] = (0) := by
  change ([classSum order4 betas4 26 14 1 [13, 1],
    classSum order4 betas4 26 13 2 [13, 2],
    classSum order4 betas4 26 12 3 [13, 3],
    classSum order4 betas4 26 11 4 [13, 4],
    classSum order4 betas4 26 10 5 [13, 5],
    classSum order4 betas4 26 9 6 [13, 6],
    classSum order4 betas4 26 8 7 [13, 7],
    classSum order4 betas4 26 7 8 [13, 8],
    classSum order4 betas4 26 6 9 [13, 9],
    classSum order4 betas4 26 5 10 [13, 10],
    classSum order4 betas4 26 4 11 [13, 11],
    classSum order4 betas4 26 3 12 [13, 12],
    classSum order4 betas4 26 2 13 [13, 13]] : List ℤ).sum = _
  rw [classSum4_13_1, classSum4_13_2, classSum4_13_3, classSum4_13_4, classSum4_13_5, classSum4_13_6, classSum4_13_7, classSum4_13_8, classSum4_13_9, classSum4_13_10, classSum4_13_11, classSum4_13_12, classSum4_13_13]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_14_1 : classSum order4 betas4 26 13 1 [14, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_14_2 : classSum order4 betas4 26 12 2 [14, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_14_3 : classSum order4 betas4 26 11 3 [14, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_14_4 : classSum order4 betas4 26 10 4 [14, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_14_5 : classSum order4 betas4 26 9 5 [14, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_14_6 : classSum order4 betas4 26 8 6 [14, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_14_7 : classSum order4 betas4 26 7 7 [14, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_14_8 : classSum order4 betas4 26 6 8 [14, 8] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_14_9 : classSum order4 betas4 26 5 9 [14, 9] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_14_10 : classSum order4 betas4 26 4 10 [14, 10] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_14_11 : classSum order4 betas4 26 3 11 [14, 11] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_14_12 : classSum order4 betas4 26 2 12 [14, 12] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_14_13 : classSum order4 betas4 26 1 13 [14, 13] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_14_14 : classSum order4 betas4 26 0 14 [14, 14] = (0) := by
  decide +kernel

private theorem classSum4_14 : classSum order4 betas4 27 14 14 [14] = (0) := by
  change ([classSum order4 betas4 26 13 1 [14, 1],
    classSum order4 betas4 26 12 2 [14, 2],
    classSum order4 betas4 26 11 3 [14, 3],
    classSum order4 betas4 26 10 4 [14, 4],
    classSum order4 betas4 26 9 5 [14, 5],
    classSum order4 betas4 26 8 6 [14, 6],
    classSum order4 betas4 26 7 7 [14, 7],
    classSum order4 betas4 26 6 8 [14, 8],
    classSum order4 betas4 26 5 9 [14, 9],
    classSum order4 betas4 26 4 10 [14, 10],
    classSum order4 betas4 26 3 11 [14, 11],
    classSum order4 betas4 26 2 12 [14, 12],
    classSum order4 betas4 26 1 13 [14, 13],
    classSum order4 betas4 26 0 14 [14, 14]] : List ℤ).sum = _
  rw [classSum4_14_1, classSum4_14_2, classSum4_14_3, classSum4_14_4, classSum4_14_5, classSum4_14_6, classSum4_14_7, classSum4_14_8, classSum4_14_9, classSum4_14_10, classSum4_14_11, classSum4_14_12, classSum4_14_13, classSum4_14_14]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_15_1 : classSum order4 betas4 26 12 1 [15, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_15_2 : classSum order4 betas4 26 11 2 [15, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_15_3 : classSum order4 betas4 26 10 3 [15, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_15_4 : classSum order4 betas4 26 9 4 [15, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_15_5 : classSum order4 betas4 26 8 5 [15, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_15_6 : classSum order4 betas4 26 7 6 [15, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_15_7 : classSum order4 betas4 26 6 7 [15, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_15_8 : classSum order4 betas4 26 5 8 [15, 8] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_15_9 : classSum order4 betas4 26 4 9 [15, 9] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_15_10 : classSum order4 betas4 26 3 10 [15, 10] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_15_11 : classSum order4 betas4 26 2 11 [15, 11] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_15_12 : classSum order4 betas4 26 1 12 [15, 12] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_15_13 : classSum order4 betas4 26 0 13 [15, 13] = (0) := by
  decide +kernel

private theorem classSum4_15 : classSum order4 betas4 27 13 15 [15] = (0) := by
  change ([classSum order4 betas4 26 12 1 [15, 1],
    classSum order4 betas4 26 11 2 [15, 2],
    classSum order4 betas4 26 10 3 [15, 3],
    classSum order4 betas4 26 9 4 [15, 4],
    classSum order4 betas4 26 8 5 [15, 5],
    classSum order4 betas4 26 7 6 [15, 6],
    classSum order4 betas4 26 6 7 [15, 7],
    classSum order4 betas4 26 5 8 [15, 8],
    classSum order4 betas4 26 4 9 [15, 9],
    classSum order4 betas4 26 3 10 [15, 10],
    classSum order4 betas4 26 2 11 [15, 11],
    classSum order4 betas4 26 1 12 [15, 12],
    classSum order4 betas4 26 0 13 [15, 13]] : List ℤ).sum = _
  rw [classSum4_15_1, classSum4_15_2, classSum4_15_3, classSum4_15_4, classSum4_15_5, classSum4_15_6, classSum4_15_7, classSum4_15_8, classSum4_15_9, classSum4_15_10, classSum4_15_11, classSum4_15_12, classSum4_15_13]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_16_1 : classSum order4 betas4 26 11 1 [16, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_16_2 : classSum order4 betas4 26 10 2 [16, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_16_3 : classSum order4 betas4 26 9 3 [16, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_16_4 : classSum order4 betas4 26 8 4 [16, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_16_5 : classSum order4 betas4 26 7 5 [16, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_16_6 : classSum order4 betas4 26 6 6 [16, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_16_7 : classSum order4 betas4 26 5 7 [16, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_16_8 : classSum order4 betas4 26 4 8 [16, 8] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_16_9 : classSum order4 betas4 26 3 9 [16, 9] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_16_10 : classSum order4 betas4 26 2 10 [16, 10] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_16_11 : classSum order4 betas4 26 1 11 [16, 11] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_16_12 : classSum order4 betas4 26 0 12 [16, 12] = (0) := by
  decide +kernel

private theorem classSum4_16 : classSum order4 betas4 27 12 16 [16] = (0) := by
  change ([classSum order4 betas4 26 11 1 [16, 1],
    classSum order4 betas4 26 10 2 [16, 2],
    classSum order4 betas4 26 9 3 [16, 3],
    classSum order4 betas4 26 8 4 [16, 4],
    classSum order4 betas4 26 7 5 [16, 5],
    classSum order4 betas4 26 6 6 [16, 6],
    classSum order4 betas4 26 5 7 [16, 7],
    classSum order4 betas4 26 4 8 [16, 8],
    classSum order4 betas4 26 3 9 [16, 9],
    classSum order4 betas4 26 2 10 [16, 10],
    classSum order4 betas4 26 1 11 [16, 11],
    classSum order4 betas4 26 0 12 [16, 12]] : List ℤ).sum = _
  rw [classSum4_16_1, classSum4_16_2, classSum4_16_3, classSum4_16_4, classSum4_16_5, classSum4_16_6, classSum4_16_7, classSum4_16_8, classSum4_16_9, classSum4_16_10, classSum4_16_11, classSum4_16_12]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_17_1 : classSum order4 betas4 26 10 1 [17, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_17_2 : classSum order4 betas4 26 9 2 [17, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_17_3 : classSum order4 betas4 26 8 3 [17, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_17_4 : classSum order4 betas4 26 7 4 [17, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_17_5 : classSum order4 betas4 26 6 5 [17, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_17_6 : classSum order4 betas4 26 5 6 [17, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_17_7 : classSum order4 betas4 26 4 7 [17, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_17_8 : classSum order4 betas4 26 3 8 [17, 8] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_17_9 : classSum order4 betas4 26 2 9 [17, 9] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_17_10 : classSum order4 betas4 26 1 10 [17, 10] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_17_11 : classSum order4 betas4 26 0 11 [17, 11] = (0) := by
  decide +kernel

private theorem classSum4_17 : classSum order4 betas4 27 11 17 [17] = (0) := by
  change ([classSum order4 betas4 26 10 1 [17, 1],
    classSum order4 betas4 26 9 2 [17, 2],
    classSum order4 betas4 26 8 3 [17, 3],
    classSum order4 betas4 26 7 4 [17, 4],
    classSum order4 betas4 26 6 5 [17, 5],
    classSum order4 betas4 26 5 6 [17, 6],
    classSum order4 betas4 26 4 7 [17, 7],
    classSum order4 betas4 26 3 8 [17, 8],
    classSum order4 betas4 26 2 9 [17, 9],
    classSum order4 betas4 26 1 10 [17, 10],
    classSum order4 betas4 26 0 11 [17, 11]] : List ℤ).sum = _
  rw [classSum4_17_1, classSum4_17_2, classSum4_17_3, classSum4_17_4, classSum4_17_5, classSum4_17_6, classSum4_17_7, classSum4_17_8, classSum4_17_9, classSum4_17_10, classSum4_17_11]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_18_1 : classSum order4 betas4 26 9 1 [18, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_18_2 : classSum order4 betas4 26 8 2 [18, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_18_3 : classSum order4 betas4 26 7 3 [18, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_18_4 : classSum order4 betas4 26 6 4 [18, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_18_5 : classSum order4 betas4 26 5 5 [18, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_18_6 : classSum order4 betas4 26 4 6 [18, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_18_7 : classSum order4 betas4 26 3 7 [18, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_18_8 : classSum order4 betas4 26 2 8 [18, 8] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_18_9 : classSum order4 betas4 26 1 9 [18, 9] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_18_10 : classSum order4 betas4 26 0 10 [18, 10] = (0) := by
  decide +kernel

private theorem classSum4_18 : classSum order4 betas4 27 10 18 [18] = (0) := by
  change ([classSum order4 betas4 26 9 1 [18, 1],
    classSum order4 betas4 26 8 2 [18, 2],
    classSum order4 betas4 26 7 3 [18, 3],
    classSum order4 betas4 26 6 4 [18, 4],
    classSum order4 betas4 26 5 5 [18, 5],
    classSum order4 betas4 26 4 6 [18, 6],
    classSum order4 betas4 26 3 7 [18, 7],
    classSum order4 betas4 26 2 8 [18, 8],
    classSum order4 betas4 26 1 9 [18, 9],
    classSum order4 betas4 26 0 10 [18, 10]] : List ℤ).sum = _
  rw [classSum4_18_1, classSum4_18_2, classSum4_18_3, classSum4_18_4, classSum4_18_5, classSum4_18_6, classSum4_18_7, classSum4_18_8, classSum4_18_9, classSum4_18_10]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_19_1 : classSum order4 betas4 26 8 1 [19, 1] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_19_2 : classSum order4 betas4 26 7 2 [19, 2] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_19_3 : classSum order4 betas4 26 6 3 [19, 3] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_19_4 : classSum order4 betas4 26 5 4 [19, 4] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_19_5 : classSum order4 betas4 26 4 5 [19, 5] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_19_6 : classSum order4 betas4 26 3 6 [19, 6] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_19_7 : classSum order4 betas4 26 2 7 [19, 7] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_19_8 : classSum order4 betas4 26 1 8 [19, 8] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_19_9 : classSum order4 betas4 26 0 9 [19, 9] = (0) := by
  decide +kernel

private theorem classSum4_19 : classSum order4 betas4 27 9 19 [19] = (0) := by
  change ([classSum order4 betas4 26 8 1 [19, 1],
    classSum order4 betas4 26 7 2 [19, 2],
    classSum order4 betas4 26 6 3 [19, 3],
    classSum order4 betas4 26 5 4 [19, 4],
    classSum order4 betas4 26 4 5 [19, 5],
    classSum order4 betas4 26 3 6 [19, 6],
    classSum order4 betas4 26 2 7 [19, 7],
    classSum order4 betas4 26 1 8 [19, 8],
    classSum order4 betas4 26 0 9 [19, 9]] : List ℤ).sum = _
  rw [classSum4_19_1, classSum4_19_2, classSum4_19_3, classSum4_19_4, classSum4_19_5, classSum4_19_6, classSum4_19_7, classSum4_19_8, classSum4_19_9]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_20 : classSum order4 betas4 27 8 20 [20] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_21 : classSum order4 betas4 27 7 21 [21] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_22 : classSum order4 betas4 27 6 22 [22] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_23 : classSum order4 betas4 27 5 23 [23] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_24 : classSum order4 betas4 27 4 24 [24] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_25 : classSum order4 betas4 27 3 25 [25] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_26 : classSum order4 betas4 27 2 26 [26] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_27 : classSum order4 betas4 27 1 27 [27] = (0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem classSum4_28 : classSum order4 betas4 27 0 28 [28] = (0) := by
  decide +kernel

private theorem classSum4 : classSum order4 betas4 28 28 28 [] = (609776689223427721003008000000) := by
  change ([classSum order4 betas4 27 27 1 [1],
    classSum order4 betas4 27 26 2 [2],
    classSum order4 betas4 27 25 3 [3],
    classSum order4 betas4 27 24 4 [4],
    classSum order4 betas4 27 23 5 [5],
    classSum order4 betas4 27 22 6 [6],
    classSum order4 betas4 27 21 7 [7],
    classSum order4 betas4 27 20 8 [8],
    classSum order4 betas4 27 19 9 [9],
    classSum order4 betas4 27 18 10 [10],
    classSum order4 betas4 27 17 11 [11],
    classSum order4 betas4 27 16 12 [12],
    classSum order4 betas4 27 15 13 [13],
    classSum order4 betas4 27 14 14 [14],
    classSum order4 betas4 27 13 15 [15],
    classSum order4 betas4 27 12 16 [16],
    classSum order4 betas4 27 11 17 [17],
    classSum order4 betas4 27 10 18 [18],
    classSum order4 betas4 27 9 19 [19],
    classSum order4 betas4 27 8 20 [20],
    classSum order4 betas4 27 7 21 [21],
    classSum order4 betas4 27 6 22 [22],
    classSum order4 betas4 27 5 23 [23],
    classSum order4 betas4 27 4 24 [24],
    classSum order4 betas4 27 3 25 [25],
    classSum order4 betas4 27 2 26 [26],
    classSum order4 betas4 27 1 27 [27],
    classSum order4 betas4 27 0 28 [28]] : List ℤ).sum = _
  rw [classSum4_1, classSum4_2, classSum4_3, classSum4_4, classSum4_5, classSum4_6, classSum4_7, classSum4_8, classSum4_9, classSum4_10, classSum4_11, classSum4_12, classSum4_13, classSum4_14, classSum4_15, classSum4_16, classSum4_17, classSum4_18, classSum4_19, classSum4_20, classSum4_21, classSum4_22, classSum4_23, classSum4_24, classSum4_25, classSum4_26, classSum4_27, classSum4_28]
  norm_num

private theorem coefficient₄ : shiftedCoefficient 4 3 witness 4 = 2 := by
  change ((classSum order4 betas4 28 28 28 [] : ℤ) : ℚ) / 304888344611713860501504000000 = _
  rw [classSum4]
  norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_17054.main) := by
  intro h
  have hw := h 3 4 12 witness (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
    witnessParts
  have h₀ : UnimodalOn (shiftedCoefficient 4 3 witness) 0 4 := by
    convert hw using 1 <;> decide
  obtain ⟨t, -, -, hInc, hDec⟩ := h₀
  by_cases ht : 2 < t
  · have hc := hInc 2 (by decide) ht
    norm_num [coefficient₂, coefficient₃] at hc
  · have hc := hDec 3 (by omega) (by decide)
    norm_num [coefficient₃, coefficient₄] at hc
