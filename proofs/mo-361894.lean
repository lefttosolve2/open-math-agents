import OMAStatements.S_mo_361894

namespace OMA.P_mo_361894

open OMA.S_mo_361894

lemma radOf (n r : ℕ)
    (h : rad n = r := by simp only [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]; decide) :
    rad n = r := h

lemma rad_2 : rad 2 = 2 := radOf 2 2


lemma rad_6 : rad 6 = 6 := radOf 6 6


lemma rad_12 : rad 12 = 6 := radOf 12 6


lemma rad_20 : rad 20 = 10 := radOf 20 10


lemma rad_30 : rad 30 = 30 := radOf 30 30


lemma rad_42 : rad 42 = 42 := radOf 42 42


lemma rad_72 : rad 72 = 6 := radOf 72 6


lemma rad_84 : rad 84 = 42 := radOf 84 42


lemma rad_90 : rad 90 = 30 := radOf 90 30


lemma rad_156 : rad 156 = 78 := radOf 156 78


lemma rad_198 : rad 198 = 66 := radOf 198 66


lemma rad_264 : rad 264 = 66 := radOf 264 66


lemma rad_272 : rad 272 = 34 := radOf 272 34


lemma rad_342 : rad 342 = 114 := radOf 342 114


lemma rad_468 : rad 468 = 78 := radOf 468 78


lemma rad_600 : rad 600 = 30 := radOf 600 30


lemma rad_912 : rad 912 = 114 := radOf 912 114


lemma rad_1056 : rad 1056 = 66 := radOf 1056 66


lemma rad_1224 : rad 1224 = 102 := radOf 1224 102


lemma rad_1332 : rad 1332 = 222 := radOf 1332 222


lemma rad_2352 : rad 2352 = 42 := radOf 2352 42


lemma rad_3360 : rad 3360 = 210 := radOf 3360 210


lemma rad_3600 : rad 3600 = 30 := radOf 3600 30


lemma rad_4160 : rad 4160 = 130 := radOf 4160 130


lemma rad_5256 : rad 5256 = 438 := radOf 5256 438


lemma rad_9312 : rad 9312 = 582 := radOf 9312 582


lemma rad_11808 : rad 11808 = 246 := radOf 11808 246


lemma rad_12864 : rad 12864 = 402 := radOf 12864 402


lemma rad_16512 : rad 16512 = 258 := radOf 16512 258


lemma rad_20880 : rad 20880 = 870 := radOf 20880 870


lemma rad_37056 : rad 37056 = 1158 := radOf 37056 1158


lemma rad_42048 : rad 42048 = 438 := radOf 42048 438


lemma rad_50304 : rad 50304 = 786 := radOf 50304 786


lemma rad_83232 : rad 83232 = 102 := radOf 83232 102


lemma rad_147840 : rad 147840 = 2310 := radOf 147840 2310


lemma rad_332352 : rad 332352 = 3462 := radOf 332352 3462


lemma rad_1328256 : rad 1328256 = 6918 := radOf 1328256 6918


/-- The finite set of positive integers carrying the test vector. -/
def S : Finset ℕ := [1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 32, 36, 48, 64, 72, 96, 144, 192, 288, 384, 576, 1152].toFinset

/-- The integer test vector. -/
noncomputable def c (a : ℕ) : ℝ :=
  if a = 1 then (-4 : ℝ) else (if a = 2 then (5 : ℝ) else (if a = 3 then (6 : ℝ) else (if a = 4 then (-5 : ℝ) else (if a = 6 then (-8 : ℝ) else (if a = 8 then (6 : ℝ) else (if a = 9 then (-4 : ℝ) else (if a = 12 then (7 : ℝ) else (if a = 16 then (-5 : ℝ) else (if a = 18 then (5 : ℝ) else (if a = 24 then (-10 : ℝ) else (if a = 32 then (5 : ℝ) else (if a = 36 then (-5 : ℝ) else (if a = 48 then (9 : ℝ) else (if a = 64 then (-4 : ℝ) else (if a = 72 then (7 : ℝ) else (if a = 96 then (-7 : ℝ) else (if a = 144 then (-7 : ℝ) else (if a = 192 then (8 : ℝ) else (if a = 288 then (5 : ℝ) else (if a = 384 then (-5 : ℝ) else (if a = 576 then (-5 : ℝ) else (if a = 1152 then (4 : ℝ) else (0)))))))))))))))))))))))

lemma inner_1 : ∑ b ∈ S, c b * k 1 b = (-81549123412363784292 : ℝ) / 1577114955000762512335 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_42, rad_72, rad_90, rad_156, rad_272, rad_342, rad_600, rad_1056, rad_1332, rad_2352, rad_4160, rad_5256, rad_9312, rad_20880, rad_37056, rad_83232, rad_147840, rad_332352, rad_1328256]
  norm_num

lemma inner_2 : ∑ b ∈ S, c b * k 2 b = (-37141111923910252 : ℝ) / 586215446041666155 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_90, rad_156, rad_198, rad_272, rad_342, rad_600, rad_1056, rad_1332, rad_2352, rad_5256, rad_9312, rad_20880, rad_37056, rad_83232, rad_332352]
  norm_num

lemma inner_3 : ∑ b ∈ S, c b * k 3 b = (-51369890857618 : ℝ) / 261577364893845 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_156, rad_264, rad_272, rad_600, rad_912, rad_1056, rad_2352, rad_3360, rad_4160, rad_9312, rad_12864, rad_16512, rad_37056, rad_147840]
  norm_num

lemma inner_4 : ∑ b ∈ S, c b * k 4 b = (-1832012738099 : ℝ) / 36848700373485 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_90, rad_156, rad_198, rad_272, rad_342, rad_468, rad_600, rad_1332, rad_2352, rad_5256, rad_9312, rad_20880, rad_83232]
  norm_num

lemma inner_6 : ∑ b ∈ S, c b * k 6 b = (-21958653697 : ℝ) / 90793948245 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_156, rad_264, rad_272, rad_600, rad_912, rad_1056, rad_2352, rad_3360, rad_4160, rad_9312, rad_37056]
  norm_num

lemma inner_8 : ∑ b ∈ S, c b * k 8 b = (-47096223487 : ℝ) / 379883509005 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_90, rad_156, rad_198, rad_264, rad_342, rad_468, rad_600, rad_1224, rad_1332, rad_2352, rad_5256, rad_20880]
  norm_num

lemma inner_9 : ∑ b ∈ S, c b * k 9 b = (-4537280656378 : ℝ) / 71147296882155 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_72, rad_84, rad_90, rad_198, rad_264, rad_272, rad_468, rad_912, rad_1056, rad_1224, rad_3360, rad_3600, rad_4160, rad_11808, rad_12864, rad_16512, rad_42048, rad_50304]
  norm_num

lemma inner_12 : ∑ b ∈ S, c b * k 12 b = (-12041657 : ℝ) / 42766815 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_156, rad_264, rad_272, rad_600, rad_912, rad_1056, rad_2352, rad_9312]
  norm_num

lemma inner_16 : ∑ b ∈ S, c b * k 16 b = (-38809437 : ℝ) / 623782445 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_90, rad_156, rad_198, rad_264, rad_272, rad_342, rad_468, rad_600, rad_912, rad_1224, rad_1332, rad_3600, rad_5256]
  norm_num

lemma inner_18 : ∑ b ∈ S, c b * k 18 b = (-2998705477 : ℝ) / 13322524215 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_90, rad_198, rad_264, rad_272, rad_342, rad_468, rad_912, rad_1056, rad_1224, rad_3360, rad_3600, rad_4160, rad_11808, rad_12864]
  norm_num

lemma inner_24 : ∑ b ∈ S, c b * k 24 b = (-15089 : ℝ) / 255255 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_156, rad_264, rad_272, rad_600, rad_2352]
  norm_num

lemma inner_32 : ∑ b ∈ S, c b * k 32 b = (80969908 : ℝ) / 490480991 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_90, rad_156, rad_198, rad_264, rad_272, rad_342, rad_468, rad_912, rad_1056, rad_1224, rad_1332, rad_3360, rad_3600, rad_11808]
  norm_num

lemma inner_36 : ∑ b ∈ S, c b * k 36 b = (-1513146 : ℝ) / 8544965 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_90, rad_156, rad_198, rad_264, rad_272, rad_342, rad_468, rad_912, rad_1056, rad_1224, rad_1332, rad_3360, rad_3600]
  norm_num

lemma inner_48 : ∑ b ∈ S, c b * k 48 b = (-418192 : ℝ) / 1616615 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_156, rad_264, rad_272, rad_600, rad_912, rad_2352]
  norm_num

lemma inner_64 : ∑ b ∈ S, c b * k 64 b = (476299420 : ℝ) / 5894207683 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_90, rad_198, rad_264, rad_272, rad_342, rad_468, rad_912, rad_1056, rad_1224, rad_3360, rad_3600, rad_4160, rad_11808, rad_12864, rad_42048]
  norm_num

lemma inner_72 : ∑ b ∈ S, c b * k 72 b = (27713729 : ℝ) / 623782445 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_90, rad_156, rad_198, rad_264, rad_272, rad_342, rad_468, rad_600, rad_912, rad_1224, rad_1332, rad_5256]
  norm_num

lemma inner_96 : ∑ b ∈ S, c b * k 96 b = (16771647 : ℝ) / 156811655 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_156, rad_264, rad_272, rad_600, rad_912, rad_1056, rad_2352, rad_3360, rad_9312]
  norm_num

lemma inner_144 : ∑ b ∈ S, c b * k 144 b = (-3926172436 : ℝ) / 34534864455 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_90, rad_156, rad_198, rad_264, rad_272, rad_342, rad_468, rad_600, rad_1332, rad_2352, rad_5256, rad_20880]
  norm_num

lemma inner_192 : ∑ b ∈ S, c b * k 192 b = (1073623052917 : ℝ) / 6083194532415 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_156, rad_264, rad_272, rad_600, rad_912, rad_1056, rad_2352, rad_3360, rad_4160, rad_9312, rad_12864, rad_37056]
  norm_num

lemma inner_288 : ∑ b ∈ S, c b * k 288 b = (216949386917 : ℝ) / 12282900124495 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_90, rad_156, rad_198, rad_272, rad_342, rad_600, rad_1056, rad_1332, rad_2352, rad_5256, rad_9312, rad_20880, rad_83232]
  norm_num

lemma inner_384 : ∑ b ∈ S, c b * k 384 b = (-1096835431217363 : ℝ) / 11422211600364565 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_156, rad_264, rad_272, rad_600, rad_912, rad_1056, rad_2352, rad_3360, rad_4160, rad_9312, rad_12864, rad_16512, rad_37056, rad_50304, rad_147840]
  norm_num

lemma inner_576 : ∑ b ∈ S, c b * k 576 b = (145715153009215316 : ℝ) / 586215446041666155 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_90, rad_156, rad_272, rad_342, rad_600, rad_1056, rad_1332, rad_2352, rad_4160, rad_5256, rad_9312, rad_20880, rad_37056, rad_83232, rad_332352]
  norm_num

lemma inner_1152 : ∑ b ∈ S, c b * k 1152 b = (-5095339204575710873149 : ℝ) / 67815943065032788030405 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_42, rad_72, rad_156, rad_272, rad_342, rad_600, rad_1056, rad_1332, rad_2352, rad_4160, rad_5256, rad_9312, rad_16512, rad_20880, rad_37056, rad_83232, rad_147840, rad_332352, rad_1328256]
  norm_num

lemma outer_sum (f : ℕ → ℝ) : ∑ a ∈ S, f a = (([1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 32, 36, 48, 64, 72, 96, 144, 192, 288, 384, 576, 1152] : List ℕ).map f).sum := by
  rw [S, List.sum_toFinset _ (by decide)]

lemma key : ∑ a ∈ S, ∑ b ∈ S, c a * c b * k a b < 0 := by
  have h1 : ∀ a, ∑ b ∈ S, c a * c b * k a b = c a * ∑ b ∈ S, c b * k a b := by
    intro a
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  simp only [h1]
  rw [outer_sum]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [inner_1, inner_2, inner_3, inner_4, inner_6, inner_8, inner_9, inner_12, inner_16, inner_18, inner_24, inner_32, inner_36, inner_48, inner_64, inner_72, inner_96, inner_144, inner_192, inner_288, inner_384, inner_576, inner_1152]
  simp only [c]
  norm_num

lemma S_pos : ∀ a ∈ S, 1 ≤ a := by
  intro a ha
  rw [S] at ha
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega

end OMA.P_mo_361894

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361894.main) := by
  intro h
  have h1 := h OMA.P_mo_361894.S OMA.P_mo_361894.c OMA.P_mo_361894.S_pos
  linarith [OMA.P_mo_361894.key]
