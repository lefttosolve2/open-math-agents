import OMAStatements.S_arxiv_2106_08716

namespace OMA.S_arxiv_2106_08716

private def representatives : List Triple := [
  [[0,3,2,1,5,4], [0,3,2,1,5,4], [4,0,2,5,1,3]],
  [[0,3,2,1,5,4], [0,3,2,5,1,4], [4,0,2,1,5,3]],
  [[0,3,2,1,5,4], [0,4,2,1,5,3], [3,0,2,5,1,4]],
  [[0,3,2,1,5,4], [0,4,2,5,1,3], [3,0,2,1,5,4]],
  [[0,3,2,5,1,4], [0,4,2,1,5,3], [3,0,2,1,5,4]],
  [[1,0,4,3,2,5], [1,0,4,3,2,5], [2,4,0,3,5,1]],
  [[1,0,4,3,2,5], [1,0,4,3,5,2], [2,4,0,3,1,5]],
  [[1,0,4,3,2,5], [1,4,0,3,2,5], [2,0,4,3,5,1]],
  [[1,0,4,3,2,5], [1,4,0,3,5,2], [2,0,4,3,1,5]],
  [[1,0,4,3,5,2], [1,4,0,3,2,5], [2,0,4,3,1,5]]]

set_option maxRecDepth 15000 in
private theorem closed_under_moves : representatives.all
    (fun ws => (neighbors ws).all (representatives.contains ·)) = true := by cbv

private theorem reachable_is_listed (ws : Triple)
    (h : Relation.ReflTransGen (fun a b => b ∈ neighbors a) [u, u, c] ws) :
    ws ∈ representatives := by
  induction h with
  | refl => decide
  | @tail a b _ hab ha =>
    have h := List.all_eq_true.mp closed_under_moves a ha
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h b hab)

private def checkedMasks : Permutation → List ℕ
  | [0, 1, 2, 3, 5, 4] => [16, 256, 2048, 8192, 16384]
  | [0, 1, 4, 3, 2, 5] => [140, 200, 276, 336, 1036, 1216, 1544, 1664, 2068, 2368, 2576, 2816, 4108, 4120, 4288, 4480, 5632, 7168, 8212, 8216, 8512, 8576, 10752, 11264]
  | [0, 1, 4, 3, 5, 2] => [8472, 8592, 10264, 10624, 11280, 11520, 16660, 16720, 18452, 18752, 18960, 19200, 24596, 24600, 24896, 24960, 27136, 27648]
  | [0, 3, 2, 1, 4, 5] => [70, 100, 138, 168, 274, 304, 518, 524, 532, 608, 704, 832, 1034, 1036, 1048, 1184, 1216, 1408, 2066, 2068, 2072, 2336, 2368, 2432]
  | [0, 3, 2, 1, 5, 4] => [86, 154, 356, 424, 534, 540, 864, 960, 1050, 1052, 1440, 1472, 2572, 2580, 2752, 2880, 3084, 3096, 3264, 3456, 8330, 8360, 8466, 8496, 9226, 9240, 9376, 9600, 10258, 10264, 10528, 10624, 16454, 16484, 16658, 16688, 16902, 16916, 16992, 17216, 18450, 18452, 18720, 18752]
  | [0, 3, 2, 5, 1, 4] => [1180, 1480, 2332, 2512, 3212, 3272, 3348, 3408, 4250, 4520, 5146, 5148, 5536, 5568, 7180, 7192, 7360, 7552, 8474, 8624, 10266, 10268, 10656, 10688, 11284, 11288, 11584, 11648, 12426, 12456, 12562, 12592, 13322, 13336, 13472, 13696, 14354, 14360, 14624, 14720]
  | [0, 4, 2, 1, 5, 3] => [2588, 3008, 3100, 3520, 8346, 8474, 8616, 8624, 9242, 9632, 10266, 10656, 16470, 16662, 16740, 16752, 16918, 17248, 18454, 18784]
  | [0, 4, 2, 5, 1, 3] => [3228, 3356, 3528, 3536, 7196, 7616, 11292, 11712, 12442, 12570, 12712, 12720, 13338, 13728, 14362, 14752]
  | [1, 0, 2, 3, 4, 5] => [1, 2, 4, 8, 16]
  | [1, 0, 4, 3, 2, 5] => [142, 202, 204, 278, 338, 340, 1037, 1220, 1224, 1545, 1548, 1668, 1672, 2069, 2372, 2384, 2577, 2580, 2820, 2832, 4109, 4110, 4121, 4122, 4290, 4296, 4482, 4488, 5633, 5640, 7169, 7176, 8213, 8214, 8217, 8218, 8514, 8528, 8578, 8592, 10753, 10768, 11265, 11280]
  | [1, 0, 4, 3, 5, 2] => [8474, 8594, 8600, 10265, 10632, 10640, 11281, 11288, 11528, 11536, 16662, 16722, 16724, 18453, 18756, 18768, 18961, 18964, 19204, 19216, 24597, 24598, 24601, 24602, 24898, 24912, 24962, 24976, 27137, 27152, 27649, 27664]
  | [1, 4, 0, 3, 2, 5] => [174, 206, 234, 236, 310, 342, 370, 372, 1102, 1116, 1166, 1180, 1252, 1256, 1476, 1480, 2134, 2140, 2326, 2332, 2404, 2416, 2500, 2512, 4142, 4154, 4238, 4250, 4322, 4328, 4514, 4520, 8246, 8250, 8470, 8474, 8546, 8560, 8610, 8624]
  | [1, 4, 0, 3, 5, 2] => [2396, 2460, 2516, 2520, 8506, 8602, 8626, 8632, 10394, 10396, 10522, 10524, 10664, 10672, 10696, 10704, 16694, 16726, 16754, 16756, 18518, 18524, 18710, 18716, 18788, 18800, 18884, 18896, 24630, 24634, 24854, 24858, 24930, 24944, 24994, 25008]
  | [2, 0, 4, 3, 1, 5] => [1228, 1676, 2388, 2836, 4238, 4250, 4298, 4490, 5133, 5145, 5641, 7177, 8470, 8474, 8530, 8594, 10261, 10265, 10769, 11281]
  | [2, 0, 4, 3, 5, 1] => [10648, 11544, 18772, 19220, 24854, 24858, 24914, 24978, 26645, 26649, 27153, 27665]
  | [2, 4, 0, 3, 1, 5] => [1230, 1244, 1260, 1484, 2390, 2396, 2420, 2516, 4270, 4282, 4330, 4522, 8502, 8506, 8562, 8626]
  | [2, 4, 0, 3, 5, 1] => [10650, 10652, 10680, 10712, 18774, 18780, 18804, 18900, 24886, 24890, 24946, 25010]
  | [3, 0, 2, 1, 4, 5] => [71, 78, 86, 139, 142, 154, 275, 278, 282, 519, 525, 533, 1035, 1037, 1049, 2067, 2069, 2073]
  | [3, 0, 2, 1, 5, 4] => [87, 94, 155, 158, 334, 342, 398, 410, 535, 541, 1051, 1053, 2573, 2581, 3085, 3097, 8331, 8346, 8467, 8474, 9227, 9241, 10259, 10265, 16455, 16470, 16659, 16662, 16903, 16917, 18451, 18453]
  | [3, 0, 2, 5, 1, 4] => [1181, 1182, 1422, 1436, 2333, 2334, 2454, 2460, 3213, 3228, 3349, 3356, 4251, 4254, 4494, 4506, 5147, 5149, 7181, 7193, 8475, 8478, 8598, 8602, 10267, 10269, 11285, 11289, 12427, 12442, 12563, 12570, 13323, 13337, 14355, 14361]
  | [4, 0, 2, 1, 5, 3] => [350, 414, 2589, 3101, 8347, 8475, 9243, 10267, 16471, 16663, 16919, 18455]
  | [4, 0, 2, 5, 1, 3] => [1438, 2462, 3229, 3357, 4510, 7197, 8606, 11293, 12443, 12571, 13339, 14363]
  | _ => []

private def knownPermutations : List Permutation := [
  [0, 1, 2, 3, 5, 4],
  [0, 1, 4, 3, 2, 5],
  [0, 1, 4, 3, 5, 2],
  [0, 3, 2, 1, 4, 5],
  [0, 3, 2, 1, 5, 4],
  [0, 3, 2, 5, 1, 4],
  [0, 4, 2, 1, 5, 3],
  [0, 4, 2, 5, 1, 3],
  [1, 0, 2, 3, 4, 5],
  [1, 0, 4, 3, 2, 5],
  [1, 0, 4, 3, 5, 2],
  [1, 4, 0, 3, 2, 5],
  [1, 4, 0, 3, 5, 2],
  [2, 0, 4, 3, 1, 5],
  [2, 0, 4, 3, 5, 1],
  [2, 4, 0, 3, 1, 5],
  [2, 4, 0, 3, 5, 1],
  [3, 0, 2, 1, 4, 5],
  [3, 0, 2, 1, 5, 4],
  [3, 0, 2, 5, 1, 4],
  [4, 0, 2, 1, 5, 3],
  [4, 0, 2, 5, 1, 3]]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 20000000 in
private theorem block_checked (v : Permutation) (hv : v ∈ knownPermutations) (b : Fin 36) :
    (normalMasksOn v (flagsInBlock b)).all (checkedMasks v).contains = true := by
  simp only [knownPermutations, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals fin_cases b <;> decide +kernel

private theorem masks_contained (v : Permutation) (hv : v ∈ knownPermutations) :
    normalMasks v ⊆ checkedMasks v := by
  intro m hm
  obtain ⟨b, _, hm⟩ := List.mem_flatMap.mp hm
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (block_checked v hv b) m hm)

private theorem partition_mono (xs ys : List (List ℕ))
    (h : List.Forall₂ (· ⊆ ·) xs ys) (remaining : ℕ)
    (hp : partitions xs remaining = true) : partitions ys remaining = true := by
  induction h generalizing remaining with
  | nil => exact hp
  | @cons x y xs ys hmem hrel inductionHyp =>
    simp only [partitions, List.any_eq_true, Bool.and_eq_true_iff] at hp ⊢
    obtain ⟨m, hm, ha, hb⟩ := hp
    exact ⟨m, hmem hm, ha, inductionHyp _ hb⟩

private theorem map_subset {α β : Type*} (xs : List α) (f g : α → List β) :
    (∀ x ∈ xs, f x ⊆ g x) → List.Forall₂ (· ⊆ ·) (xs.map f) (xs.map g) := by
  induction xs with
  | nil => intro _; exact .nil
  | cons x xs ih =>
    intro h
    exact .cons (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private def cachedTransverse (factors : List Permutation) : Bool :=
  let ordered := factors.mergeSort fun u v => decide (length v ≤ length u)
  partitions (ordered.map checkedMasks) (2 ^ 15 - 1)

private theorem cached_correct (fs : List Permutation)
    (h : ∀ w ∈ fs, w ∈ knownPermutations) (ht : canBeTransverse fs = true) :
    cachedTransverse fs = true := by
  unfold canBeTransverse at ht
  unfold cachedTransverse
  exact partition_mono _ _ (map_subset _ _ _ (fun w hw =>
    masks_contained w (h w (List.mem_mergeSort.mp hw)))) _ ht

private def allSplittings : List (List Permutation) := [
  [[0, 3, 2, 1, 5, 4], [0, 3, 2, 1, 5, 4], [4, 0, 2, 5, 1, 3]],
  [[0, 3, 2, 1, 5, 4], [0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [4, 0, 2, 5, 1, 3]],
  [[0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [0, 3, 2, 1, 5, 4], [4, 0, 2, 5, 1, 3]],
  [[0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [4, 0, 2, 5, 1, 3]],
  [[0, 3, 2, 1, 5, 4], [0, 3, 2, 5, 1, 4], [4, 0, 2, 1, 5, 3]],
  [[0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [0, 3, 2, 5, 1, 4], [4, 0, 2, 1, 5, 3]],
  [[0, 3, 2, 1, 5, 4], [0, 4, 2, 1, 5, 3], [3, 0, 2, 5, 1, 4]],
  [[0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [0, 4, 2, 1, 5, 3], [3, 0, 2, 5, 1, 4]],
  [[0, 3, 2, 1, 5, 4], [0, 4, 2, 5, 1, 3], [3, 0, 2, 1, 5, 4]],
  [[0, 3, 2, 1, 5, 4], [0, 4, 2, 5, 1, 3], [3, 0, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4]],
  [[0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [0, 4, 2, 5, 1, 3], [3, 0, 2, 1, 5, 4]],
  [[0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [0, 4, 2, 5, 1, 3], [3, 0, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4]],
  [[0, 3, 2, 5, 1, 4], [0, 4, 2, 1, 5, 3], [3, 0, 2, 1, 5, 4]],
  [[0, 3, 2, 5, 1, 4], [0, 4, 2, 1, 5, 3], [3, 0, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4]],
  [[1, 0, 4, 3, 2, 5], [1, 0, 4, 3, 2, 5], [2, 4, 0, 3, 5, 1]],
  [[1, 0, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [2, 4, 0, 3, 5, 1]],
  [[1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [1, 0, 4, 3, 2, 5], [2, 4, 0, 3, 5, 1]],
  [[1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [2, 4, 0, 3, 5, 1]],
  [[1, 0, 4, 3, 2, 5], [1, 0, 4, 3, 5, 2], [2, 4, 0, 3, 1, 5]],
  [[1, 0, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 5, 2], [2, 4, 0, 3, 1, 5]],
  [[1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [1, 0, 4, 3, 5, 2], [2, 4, 0, 3, 1, 5]],
  [[1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 5, 2], [2, 4, 0, 3, 1, 5]],
  [[1, 0, 4, 3, 2, 5], [1, 4, 0, 3, 2, 5], [2, 0, 4, 3, 5, 1]],
  [[1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [1, 4, 0, 3, 2, 5], [2, 0, 4, 3, 5, 1]],
  [[1, 0, 4, 3, 2, 5], [1, 4, 0, 3, 5, 2], [2, 0, 4, 3, 1, 5]],
  [[1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [1, 4, 0, 3, 5, 2], [2, 0, 4, 3, 1, 5]],
  [[1, 0, 4, 3, 5, 2], [1, 4, 0, 3, 2, 5], [2, 0, 4, 3, 1, 5]],
  [[1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 5, 2], [1, 4, 0, 3, 2, 5], [2, 0, 4, 3, 1, 5]]]

private theorem every_split_listed : representatives.all (fun ws =>
    (splittings ws).all (allSplittings.contains ·)) = true := by cbv

set_option maxRecDepth 10000 in
private theorem support_bound : representatives.all (fun ws =>
    ws.all (fun w => decide ((supportIntervals w).length ≤ 2))) = true := by cbv

/-- A certificate lists a superset of the possible remainders at each step. -/
private def routeCheck : List (List ℕ) → List ℕ → List (List ℕ) → Prop
  | [], states, [] => 0 ∉ states
  | masks :: rest, states, next :: tail =>
      (∀ r ∈ states, masks.all (fun m => if m &&& r == m
        then next.contains (r ^^^ m) else true) = true) ∧
      routeCheck rest next tail
  | _, _, _ => False

private theorem exclude_from_states (choices : List (List ℕ)) (states : List ℕ)
    (cert : List (List ℕ)) (h : routeCheck choices states cert) :
    ∀ r ∈ states, partitions choices r = false := by
  induction choices generalizing states cert with
  | nil =>
    cases cert with
    | nil =>
      intro r hr
      simp only [partitions, beq_eq_false_iff_ne]
      exact fun he => h (he ▸ hr)
    | cons => exact False.elim h
  | cons masks rest ih =>
    cases cert with
    | nil => exact False.elim h
    | cons next tail =>
      intro r hr
      apply (Bool.not_eq_true _).mp
      intro ht
      simp only [partitions, List.any_eq_true, Bool.and_eq_true_iff] at ht
      obtain ⟨m, hm, hsub, htail⟩ := ht
      have hb := List.all_eq_true.mp (h.1 r hr) m hm
      rw [if_pos hsub] at hb
      have hmem := List.contains_iff_mem.mp hb
      exact Bool.noConfusion (htail.symm.trans (ih next tail h.2 _ hmem))

private theorem route_certificate (choices : List (List ℕ)) (r : ℕ)
    (cert : List (List ℕ)) (h : routeCheck choices [r] cert) : partitions choices r = false :=
  exclude_from_states choices _ cert h r (List.mem_singleton_self _)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_0 : cachedTransverse [[0, 3, 2, 1, 5, 4], [0, 3, 2, 1, 5, 4], [4, 0, 2, 5, 1, 3]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[0, 3, 2, 1, 5, 4], [0, 3, 2, 1, 5, 4], [4, 0, 2, 5, 1, 3]].mergeSort (fun a b => decide (length b ≤ length a))) = [[4, 0, 2, 5, 1, 3], [0, 3, 2, 1, 5, 4], [0, 3, 2, 1, 5, 4]] from by cbv]
  apply route_certificate _ _ [[18404, 19428, 20196, 20324, 21474, 24161, 25570, 28257, 29410, 29538, 30305, 31329], [676, 708, 1188, 1412, 1572, 1604, 1920, 2212, 2436, 2944, 3108, 3204, 3332, 3712, 3840, 4258, 4482, 7169, 8354, 8578, 11265, 12322, 12418, 12546, 13313, 14337, 16548, 16676, 16932, 16964, 17444, 17540, 18048, 18468, 18564, 19072, 19460, 19968, 20514, 20610, 24610, 24706, 28674], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_1 : cachedTransverse [[0, 3, 2, 1, 5, 4], [0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [4, 0, 2, 5, 1, 3]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[0, 3, 2, 1, 5, 4], [0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [4, 0, 2, 5, 1, 3]].mergeSort (fun a b => decide (length b ≤ length a))) = [[4, 0, 2, 5, 1, 3], [0, 3, 2, 1, 5, 4], [0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4]] from by cbv]
  apply route_certificate _ _ [[18404, 19428, 20196, 20324, 21474, 24161, 25570, 28257, 29410, 29538, 30305, 31329], [676, 708, 1188, 1412, 1572, 1604, 1920, 2212, 2436, 2944, 3108, 3204, 3332, 3712, 3840, 4258, 4482, 7169, 8354, 8578, 11265, 12322, 12418, 12546, 13313, 14337, 16548, 16676, 16932, 16964, 17444, 17540, 18048, 18468, 18564, 19072, 19460, 19968, 20514, 20610, 24610, 24706, 28674], [4, 512], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_2 : cachedTransverse [[0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [0, 3, 2, 1, 5, 4], [4, 0, 2, 5, 1, 3]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [0, 3, 2, 1, 5, 4], [4, 0, 2, 5, 1, 3]].mergeSort (fun a b => decide (length b ≤ length a))) = [[4, 0, 2, 5, 1, 3], [0, 3, 2, 1, 5, 4], [0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4]] from by cbv]
  apply route_certificate _ _ [[18404, 19428, 20196, 20324, 21474, 24161, 25570, 28257, 29410, 29538, 30305, 31329], [676, 708, 1188, 1412, 1572, 1604, 1920, 2212, 2436, 2944, 3108, 3204, 3332, 3712, 3840, 4258, 4482, 7169, 8354, 8578, 11265, 12322, 12418, 12546, 13313, 14337, 16548, 16676, 16932, 16964, 17444, 17540, 18048, 18468, 18564, 19072, 19460, 19968, 20514, 20610, 24610, 24706, 28674], [4, 512], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_3 : cachedTransverse [[0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [4, 0, 2, 5, 1, 3]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [4, 0, 2, 5, 1, 3]].mergeSort (fun a b => decide (length b ≤ length a))) = [[4, 0, 2, 5, 1, 3], [0, 3, 2, 1, 4, 5], [0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [0, 1, 2, 3, 5, 4]] from by cbv]
  apply route_certificate _ _ [[18404, 19428, 20196, 20324, 21474, 24161, 25570, 28257, 29410, 29538, 30305, 31329], [16996, 17060, 17092, 17188, 17220, 17572, 17700, 17796, 17956, 17988, 18304, 18596, 18724, 18820, 18980, 19012, 19328, 19492, 19588, 19716, 20096, 20224, 20642, 20770, 20866, 23553, 24738, 24866, 24962, 27649, 28706, 28802, 28930, 29697, 30721], [16388, 16896], [4, 512], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_4 : cachedTransverse [[0, 3, 2, 1, 5, 4], [0, 3, 2, 5, 1, 4], [4, 0, 2, 1, 5, 3]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[0, 3, 2, 1, 5, 4], [0, 3, 2, 5, 1, 4], [4, 0, 2, 1, 5, 3]].mergeSort (fun a b => decide (length b ≤ length a))) = [[4, 0, 2, 1, 5, 3], [0, 3, 2, 5, 1, 4], [0, 3, 2, 1, 5, 4]] from by cbv]
  apply route_certificate _ _ [[14312, 15848, 16104, 16296, 22500, 23524, 24292, 24420, 29666, 30178, 32353, 32417], [616, 840, 1128, 1224, 1576, 1672, 1856, 2152, 2376, 2600, 2632, 2824, 3392, 3648, 3840, 4200, 4264, 4648, 5160, 5192, 5640, 8296, 8488, 8744, 8776, 9792, 10280, 10312, 10760, 11328, 11776, 12576, 12832, 14368, 16482, 16706, 16932, 16964, 18945, 24610, 24642], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_5 : cachedTransverse [[0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [0, 3, 2, 5, 1, 4], [4, 0, 2, 1, 5, 3]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [0, 3, 2, 5, 1, 4], [4, 0, 2, 1, 5, 3]].mergeSort (fun a b => decide (length b ≤ length a))) = [[4, 0, 2, 1, 5, 3], [0, 3, 2, 5, 1, 4], [0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4]] from by cbv]
  apply route_certificate _ _ [[14312, 15848, 16104, 16296, 22500, 23524, 24292, 24420, 29666, 30178, 32353, 32417], [616, 840, 1128, 1224, 1576, 1672, 1856, 2152, 2376, 2600, 2632, 2824, 3392, 3648, 3840, 4200, 4264, 4648, 5160, 5192, 5640, 8296, 8488, 8744, 8776, 9792, 10280, 10312, 10760, 11328, 11776, 12576, 12832, 14368, 16482, 16706, 16932, 16964, 18945, 24610, 24642], [8, 1024, 4096], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_6 : cachedTransverse [[0, 3, 2, 1, 5, 4], [0, 4, 2, 1, 5, 3], [3, 0, 2, 5, 1, 4]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[0, 3, 2, 1, 5, 4], [0, 4, 2, 1, 5, 3], [3, 0, 2, 5, 1, 4]].mergeSort (fun a b => decide (length b ≤ length a))) = [[3, 0, 2, 5, 1, 4], [0, 4, 2, 1, 5, 3], [0, 3, 2, 1, 5, 4]] from by cbv]
  apply route_certificate _ _ [[18406, 18412, 19430, 19444, 20197, 20204, 20325, 20340, 21478, 21482, 22498, 22500, 24165, 24169, 24289, 24292, 25574, 25586, 27618, 27620, 28261, 28273, 28513, 28516, 29411, 29418, 29539, 29554, 30307, 30313, 30433, 30434, 31331, 31345, 31585, 31586], [646, 660, 1158, 1164, 1541, 1556, 1666, 1672, 2182, 2196, 2690, 2692, 2704, 3077, 3092, 3585, 3588, 3600, 4230, 4234, 4738, 5250, 5252, 5760, 8326, 8338, 8834, 8836, 9729, 9732, 10370, 10372, 10880, 11265, 11268, 11776, 12291, 12306, 12801, 12802, 14337, 14338, 16422, 16436, 16962, 16964, 24610, 24612], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_7 : cachedTransverse [[0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [0, 4, 2, 1, 5, 3], [3, 0, 2, 5, 1, 4]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [0, 4, 2, 1, 5, 3], [3, 0, 2, 5, 1, 4]].mergeSort (fun a b => decide (length b ≤ length a))) = [[3, 0, 2, 5, 1, 4], [0, 4, 2, 1, 5, 3], [0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4]] from by cbv]
  apply route_certificate _ _ [[18406, 18412, 19430, 19444, 20197, 20204, 20325, 20340, 21478, 21482, 22498, 22500, 24165, 24169, 24289, 24292, 25574, 25586, 27618, 27620, 28261, 28273, 28513, 28516, 29411, 29418, 29539, 29554, 30307, 30313, 30433, 30434, 31331, 31345, 31585, 31586], [646, 660, 1158, 1164, 1541, 1556, 1666, 1672, 2182, 2196, 2690, 2692, 2704, 3077, 3092, 3585, 3588, 3600, 4230, 4234, 4738, 5250, 5252, 5760, 8326, 8338, 8834, 8836, 9729, 9732, 10370, 10372, 10880, 11265, 11268, 11776, 12291, 12306, 12801, 12802, 14337, 14338, 16422, 16436, 16962, 16964, 24610, 24612], [128, 1024, 4096], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_8 : cachedTransverse [[0, 3, 2, 1, 5, 4], [0, 4, 2, 5, 1, 3], [3, 0, 2, 1, 5, 4]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[0, 3, 2, 1, 5, 4], [0, 4, 2, 5, 1, 3], [3, 0, 2, 1, 5, 4]].mergeSort (fun a b => decide (length b ≤ length a))) = [[0, 4, 2, 5, 1, 3], [3, 0, 2, 1, 5, 4], [0, 3, 2, 1, 5, 4]] from by cbv]
  apply route_certificate _ _ [[18015, 18405, 19039, 19429, 20047, 20055, 20197, 20325, 21055, 21475, 25151, 25571, 29231, 29239, 29411, 29539], [586, 588, 1098, 1112, 1545, 1560, 1602, 1604, 2122, 2136, 2569, 2584, 3138, 3144, 3152, 3585, 3592, 3600, 4138, 4152, 8234, 8248, 12322, 12328, 12336, 16458, 16466, 16962, 16964, 17474, 17480, 17921, 17928, 18498, 18504, 18945, 18952, 19520, 19968, 20514, 20520, 24610, 24616, 28704], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_9 : cachedTransverse [[0, 3, 2, 1, 5, 4], [0, 4, 2, 5, 1, 3], [3, 0, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[0, 3, 2, 1, 5, 4], [0, 4, 2, 5, 1, 3], [3, 0, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4]].mergeSort (fun a b => decide (length b ≤ length a))) = [[0, 4, 2, 5, 1, 3], [0, 3, 2, 1, 5, 4], [3, 0, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4]] from by cbv]
  apply route_certificate _ _ [[18015, 18405, 19039, 19429, 20047, 20055, 20197, 20325, 21055, 21475, 25151, 25571, 29231, 29239, 29411, 29539], [587, 589, 677, 709, 1099, 1113, 1189, 1413, 1561, 1573, 1603, 1605, 1921, 2123, 2137, 2213, 2437, 2585, 2945, 3109, 3139, 3145, 3153, 3205, 3333, 3593, 3601, 3713, 3841, 4139, 4153, 4259, 4483, 8235, 8249, 8355, 8579, 12323, 12329, 12337, 12419, 12547, 16459, 16467, 16549, 16677, 16933, 16963, 16965, 17445, 17475, 17481, 17541, 17929, 18049, 18469, 18499, 18505, 18565, 18953, 19073, 19461, 19521, 19969, 20515, 20521, 20611, 24611, 24617, 24707, 28675, 28705], [64, 512], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_10 : cachedTransverse [[0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [0, 4, 2, 5, 1, 3], [3, 0, 2, 1, 5, 4]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [0, 4, 2, 5, 1, 3], [3, 0, 2, 1, 5, 4]].mergeSort (fun a b => decide (length b ≤ length a))) = [[0, 4, 2, 5, 1, 3], [3, 0, 2, 1, 5, 4], [0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4]] from by cbv]
  apply route_certificate _ _ [[18015, 18405, 19039, 19429, 20047, 20055, 20197, 20325, 21055, 21475, 25151, 25571, 29231, 29239, 29411, 29539], [586, 588, 1098, 1112, 1545, 1560, 1602, 1604, 2122, 2136, 2569, 2584, 3138, 3144, 3152, 3585, 3592, 3600, 4138, 4152, 8234, 8248, 12322, 12328, 12336, 16458, 16466, 16962, 16964, 17474, 17480, 17921, 17928, 18498, 18504, 18945, 18952, 19520, 19968, 20514, 20520, 24610, 24616, 28704], [64, 512], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_11 : cachedTransverse [[0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [0, 4, 2, 5, 1, 3], [3, 0, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [0, 4, 2, 5, 1, 3], [3, 0, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4]].mergeSort (fun a b => decide (length b ≤ length a))) = [[0, 4, 2, 5, 1, 3], [3, 0, 2, 1, 4, 5], [0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [0, 1, 2, 3, 5, 4]] from by cbv]
  apply route_certificate _ _ [[18015, 18405, 19039, 19429, 20047, 20055, 20197, 20325, 21055, 21475, 25151, 25571, 29231, 29239, 29411, 29539], [16966, 16970, 16972, 16978, 16980, 17482, 17490, 17496, 17929, 17937, 17944, 17986, 17988, 18506, 18514, 18520, 18953, 18961, 18968, 19010, 19012, 19522, 19528, 19536, 19969, 19976, 19984, 20522, 20530, 20536, 24618, 24626, 24632, 28706, 28712, 28720], [16448, 16896], [64, 512], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_12 : cachedTransverse [[0, 3, 2, 5, 1, 4], [0, 4, 2, 1, 5, 3], [3, 0, 2, 1, 5, 4]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[0, 3, 2, 5, 1, 4], [0, 4, 2, 1, 5, 3], [3, 0, 2, 1, 5, 4]].mergeSort (fun a b => decide (length b ≤ length a))) = [[0, 3, 2, 5, 1, 4], [0, 4, 2, 1, 5, 3], [3, 0, 2, 1, 5, 4]] from by cbv]
  apply route_certificate _ _ [[18047, 18143, 18407, 18413, 19071, 19295, 19431, 19445, 20175, 20205, 20311, 20341, 21119, 21183, 21479, 21483, 22079, 22111, 22499, 22501, 24143, 24293, 25215, 25407, 25575, 25587, 27199, 27231, 27619, 27621, 28247, 28517, 29359, 29419, 29495, 29555, 30255, 30435, 31287, 31587], [617, 647, 661, 841, 1129, 1159, 1165, 1225, 1557, 1577, 1667, 1673, 1857, 2153, 2183, 2197, 2377, 2601, 2633, 2691, 2693, 2705, 2825, 3093, 3393, 3589, 3601, 3649, 3841, 4201, 4231, 4235, 4265, 4649, 4739, 5161, 5193, 5251, 5253, 5641, 5761, 8297, 8327, 8339, 8489, 8745, 8777, 8835, 8837, 9733, 9793, 10281, 10313, 10371, 10373, 10761, 10881, 11269, 11329, 11777, 12307, 12577, 12803, 12833, 14339, 14369, 16423, 16437, 16483, 16707, 16933, 16963, 16965, 24611, 24613, 24643], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_13 : cachedTransverse [[0, 3, 2, 5, 1, 4], [0, 4, 2, 1, 5, 3], [3, 0, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[0, 3, 2, 5, 1, 4], [0, 4, 2, 1, 5, 3], [3, 0, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4]].mergeSort (fun a b => decide (length b ≤ length a))) = [[0, 3, 2, 5, 1, 4], [0, 4, 2, 1, 5, 3], [3, 0, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4]] from by cbv]
  apply route_certificate _ _ [[18047, 18143, 18407, 18413, 19071, 19295, 19431, 19445, 20175, 20205, 20311, 20341, 21119, 21183, 21479, 21483, 22079, 22111, 22499, 22501, 24143, 24293, 25215, 25407, 25575, 25587, 27199, 27231, 27619, 27621, 28247, 28517, 29359, 29419, 29495, 29555, 30255, 30435, 31287, 31587], [617, 647, 661, 841, 1129, 1159, 1165, 1225, 1557, 1577, 1667, 1673, 1857, 2153, 2183, 2197, 2377, 2601, 2633, 2691, 2693, 2705, 2825, 3093, 3393, 3589, 3601, 3649, 3841, 4201, 4231, 4235, 4265, 4649, 4739, 5161, 5193, 5251, 5253, 5641, 5761, 8297, 8327, 8339, 8489, 8745, 8777, 8835, 8837, 9733, 9793, 10281, 10313, 10371, 10373, 10761, 10881, 11269, 11329, 11777, 12307, 12577, 12803, 12833, 14339, 14369, 16423, 16437, 16483, 16707, 16933, 16963, 16965, 24611, 24613, 24643], [128, 1024, 4096], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_14 : cachedTransverse [[1, 0, 4, 3, 2, 5], [1, 0, 4, 3, 2, 5], [2, 4, 0, 3, 5, 1]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[1, 0, 4, 3, 2, 5], [1, 0, 4, 3, 2, 5], [2, 4, 0, 3, 5, 1]].mergeSort (fun a b => decide (length b ≤ length a))) = [[2, 4, 0, 3, 5, 1], [1, 0, 4, 3, 2, 5], [1, 0, 4, 3, 2, 5]] from by cbv]
  apply route_certificate _ _ [[7757, 7821, 7877, 7881, 13867, 13963, 13987, 13993, 22055, 22087, 22115, 22117], [581, 588, 645, 652, 705, 708, 712, 2117, 2124, 2181, 2188, 2241, 2244, 2248, 3585, 3648, 3712, 6149, 6153, 6209, 6212, 6273, 6276, 6336, 6657, 6720, 6784, 8227, 8234, 8323, 8330, 8353, 8354, 8360, 12291, 12321, 12322, 12418, 12448, 16422, 16454, 16482, 16484], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_15 : cachedTransverse [[1, 0, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [2, 4, 0, 3, 5, 1]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[1, 0, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [2, 4, 0, 3, 5, 1]].mergeSort (fun a b => decide (length b ≤ length a))) = [[2, 4, 0, 3, 5, 1], [1, 0, 4, 3, 2, 5], [0, 1, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5]] from by cbv]
  apply route_certificate _ _ [[7757, 7821, 7877, 7881, 13867, 13963, 13987, 13993, 22055, 22087, 22115, 22117], [581, 588, 645, 652, 705, 708, 712, 2117, 2124, 2181, 2188, 2241, 2244, 2248, 3585, 3648, 3712, 6149, 6153, 6209, 6212, 6273, 6276, 6336, 6657, 6720, 6784, 8227, 8234, 8323, 8330, 8353, 8354, 8360, 12291, 12321, 12322, 12418, 12448, 16422, 16454, 16482, 16484], [512, 2048], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_16 : cachedTransverse [[1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [1, 0, 4, 3, 2, 5], [2, 4, 0, 3, 5, 1]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [1, 0, 4, 3, 2, 5], [2, 4, 0, 3, 5, 1]].mergeSort (fun a b => decide (length b ≤ length a))) = [[2, 4, 0, 3, 5, 1], [1, 0, 4, 3, 2, 5], [0, 1, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5]] from by cbv]
  apply route_certificate _ _ [[7757, 7821, 7877, 7881, 13867, 13963, 13987, 13993, 22055, 22087, 22115, 22117], [581, 588, 645, 652, 705, 708, 712, 2117, 2124, 2181, 2188, 2241, 2244, 2248, 3585, 3648, 3712, 6149, 6153, 6209, 6212, 6273, 6276, 6336, 6657, 6720, 6784, 8227, 8234, 8323, 8330, 8353, 8354, 8360, 12291, 12321, 12322, 12418, 12448, 16422, 16454, 16482, 16484], [512, 2048], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_17 : cachedTransverse [[1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [2, 4, 0, 3, 5, 1]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [2, 4, 0, 3, 5, 1]].mergeSort (fun a b => decide (length b ≤ length a))) = [[2, 4, 0, 3, 5, 1], [0, 1, 4, 3, 2, 5], [0, 1, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5], [1, 0, 2, 3, 4, 5]] from by cbv]
  apply route_certificate _ _ [[7757, 7821, 7877, 7881, 13867, 13963, 13987, 13993, 22055, 22087, 22115, 22117], [589, 653, 709, 713, 2125, 2189, 2245, 2249, 3589, 3593, 3649, 3713, 6157, 6213, 6217, 6277, 6337, 6661, 6665, 6721, 6785, 7681, 8235, 8331, 8355, 8361, 12299, 12323, 12329, 12419, 12449, 16423, 16455, 16483, 16485], [513, 2049], [512, 2048], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_18 : cachedTransverse [[1, 0, 4, 3, 2, 5], [1, 0, 4, 3, 5, 2], [2, 4, 0, 3, 1, 5]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[1, 0, 4, 3, 2, 5], [1, 0, 4, 3, 5, 2], [2, 4, 0, 3, 1, 5]].mergeSort (fun a b => decide (length b ≤ length a))) = [[2, 4, 0, 3, 1, 5], [1, 0, 4, 3, 5, 2], [1, 0, 4, 3, 2, 5]] from by cbv]
  apply route_certificate _ _ [[24141, 24205, 24261, 24265, 28245, 28437, 28485, 28497, 30251, 30347, 30371, 30377, 31283, 31507, 31523, 31537], [581, 596, 773, 788, 833, 836, 848, 1093, 1108, 1285, 1300, 1345, 1348, 1360, 3585, 3648, 3840, 4131, 4146, 4355, 4370, 4385, 4386, 4400, 9221, 9233, 9281, 9284, 9473, 9476, 9536, 9729, 9792, 9984, 12291, 12321, 12322, 12546, 12576, 16901, 16961, 16964, 17156, 17216], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_19 : cachedTransverse [[1, 0, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 5, 2], [2, 4, 0, 3, 1, 5]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[1, 0, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 5, 2], [2, 4, 0, 3, 1, 5]].mergeSort (fun a b => decide (length b ≤ length a))) = [[2, 4, 0, 3, 1, 5], [1, 0, 4, 3, 2, 5], [0, 1, 4, 3, 5, 2], [1, 0, 2, 3, 4, 5]] from by cbv]
  apply route_certificate _ _ [[24141, 24205, 24261, 24265, 28245, 28437, 28485, 28497, 30251, 30347, 30371, 30377, 31283, 31507, 31523, 31537], [16965, 16972, 16980, 17029, 17036, 17089, 17092, 17096, 17157, 17172, 17217, 17220, 17232, 17477, 17492, 17669, 17684, 17729, 17732, 17744, 18501, 18508, 18565, 18572, 18625, 18628, 18632, 19969, 20032, 20096, 20224, 20515, 20530, 20739, 20754, 20769, 20770, 20784, 22533, 22537, 22593, 22596, 22657, 22660, 22720, 23041, 23104, 23168, 24611, 24618, 24707, 24714, 24737, 24738, 24744, 25605, 25617, 25665, 25668, 25857, 25860, 25920, 26113, 26176, 26368, 28675, 28705, 28706, 28802, 28832, 28930, 28960], [512, 1024], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_20 : cachedTransverse [[1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [1, 0, 4, 3, 5, 2], [2, 4, 0, 3, 1, 5]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [1, 0, 4, 3, 5, 2], [2, 4, 0, 3, 1, 5]].mergeSort (fun a b => decide (length b ≤ length a))) = [[2, 4, 0, 3, 1, 5], [1, 0, 4, 3, 5, 2], [0, 1, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5]] from by cbv]
  apply route_certificate _ _ [[24141, 24205, 24261, 24265, 28245, 28437, 28485, 28497, 30251, 30347, 30371, 30377, 31283, 31507, 31523, 31537], [581, 596, 773, 788, 833, 836, 848, 1093, 1108, 1285, 1300, 1345, 1348, 1360, 3585, 3648, 3840, 4131, 4146, 4355, 4370, 4385, 4386, 4400, 9221, 9233, 9281, 9284, 9473, 9476, 9536, 9729, 9792, 9984, 12291, 12321, 12322, 12546, 12576, 16901, 16961, 16964, 17156, 17216], [512, 1024], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_21 : cachedTransverse [[1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 5, 2], [2, 4, 0, 3, 1, 5]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 5, 2], [2, 4, 0, 3, 1, 5]].mergeSort (fun a b => decide (length b ≤ length a))) = [[2, 4, 0, 3, 1, 5], [0, 1, 4, 3, 5, 2], [0, 1, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5], [1, 0, 2, 3, 4, 5]] from by cbv]
  apply route_certificate _ _ [[24141, 24205, 24261, 24265, 28245, 28437, 28485, 28497, 30251, 30347, 30371, 30377, 31283, 31507, 31523, 31537], [597, 789, 837, 849, 1109, 1301, 1349, 1361, 3589, 3601, 3649, 3841, 4147, 4371, 4387, 4401, 9237, 9285, 9297, 9477, 9537, 9733, 9745, 9793, 9985, 11777, 12307, 12323, 12337, 12547, 12577, 16917, 16965, 16977, 17157, 17217], [513, 1025], [512, 1024], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_22 : cachedTransverse [[1, 0, 4, 3, 2, 5], [1, 4, 0, 3, 2, 5], [2, 0, 4, 3, 5, 1]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[1, 0, 4, 3, 2, 5], [1, 4, 0, 3, 2, 5], [2, 0, 4, 3, 5, 1]].mergeSort (fun a b => decide (length b ≤ length a))) = [[2, 0, 4, 3, 5, 1], [1, 4, 0, 3, 2, 5], [1, 0, 4, 3, 2, 5]] from by cbv]
  apply route_certificate _ _ [[5102, 5614, 6118, 6122, 7789, 7853, 7909, 7913, 13547, 13995, 21223, 22119], [582, 588, 774, 780, 864, 960, 1094, 1100, 1286, 1292, 1376, 1472, 1602, 1604, 1608, 1794, 1796, 1800, 3585, 4134, 4138, 4358, 4362, 4448, 4512, 4642, 4866, 4868, 4896, 4928, 5378, 5380, 5408, 5440, 5888, 6657, 9219, 9225, 12291, 13313, 16901], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_23 : cachedTransverse [[1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [1, 4, 0, 3, 2, 5], [2, 0, 4, 3, 5, 1]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [1, 4, 0, 3, 2, 5], [2, 0, 4, 3, 5, 1]].mergeSort (fun a b => decide (length b ≤ length a))) = [[2, 0, 4, 3, 5, 1], [1, 4, 0, 3, 2, 5], [0, 1, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5]] from by cbv]
  apply route_certificate _ _ [[5102, 5614, 6118, 6122, 7789, 7853, 7909, 7913, 13547, 13995, 21223, 22119], [582, 588, 774, 780, 864, 960, 1094, 1100, 1286, 1292, 1376, 1472, 1602, 1604, 1608, 1794, 1796, 1800, 3585, 4134, 4138, 4358, 4362, 4448, 4512, 4642, 4866, 4868, 4896, 4928, 5378, 5380, 5408, 5440, 5888, 6657, 9219, 9225, 12291, 13313, 16901], [32, 64, 256], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_24 : cachedTransverse [[1, 0, 4, 3, 2, 5], [1, 4, 0, 3, 5, 2], [2, 0, 4, 3, 1, 5]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[1, 0, 4, 3, 2, 5], [1, 4, 0, 3, 5, 2], [2, 0, 4, 3, 1, 5]].mergeSort (fun a b => decide (length b ≤ length a))) = [[1, 4, 0, 3, 5, 2], [2, 0, 4, 3, 1, 5], [1, 0, 4, 3, 2, 5]] from by cbv]
  apply route_certificate _ _ [[7759, 7773, 7823, 7837, 7909, 7913, 8133, 8137, 13871, 13883, 13967, 13979, 14051, 14057, 14243, 14249, 16011, 16013, 16041, 16073, 22063, 22071, 22095, 22103, 22243, 22245, 22371, 22373, 24135, 24141, 24165, 24261, 30247, 30251, 30307, 30371], [582, 596, 646, 660, 736, 960, 2118, 2132, 2182, 2196, 2272, 2496, 2626, 2628, 2640, 2690, 2692, 2704, 3585, 6147, 6161, 8230, 8242, 8326, 8338, 8416, 8608, 8738, 8834, 8836, 8864, 8896, 9729, 10370, 10372, 10400, 10432, 10880, 12291, 14337, 16422, 16454, 16930, 16962, 16964, 18500, 19008, 24610], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_25 : cachedTransverse [[1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [1, 4, 0, 3, 5, 2], [2, 0, 4, 3, 1, 5]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [1, 4, 0, 3, 5, 2], [2, 0, 4, 3, 1, 5]].mergeSort (fun a b => decide (length b ≤ length a))) = [[1, 4, 0, 3, 5, 2], [2, 0, 4, 3, 1, 5], [0, 1, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5]] from by cbv]
  apply route_certificate _ _ [[7759, 7773, 7823, 7837, 7909, 7913, 8133, 8137, 13871, 13883, 13967, 13979, 14051, 14057, 14243, 14249, 16011, 16013, 16041, 16073, 22063, 22071, 22095, 22103, 22243, 22245, 22371, 22373, 24135, 24141, 24165, 24261, 30247, 30251, 30307, 30371], [582, 596, 646, 660, 736, 960, 2118, 2132, 2182, 2196, 2272, 2496, 2626, 2628, 2640, 2690, 2692, 2704, 3585, 6147, 6161, 8230, 8242, 8326, 8338, 8416, 8608, 8738, 8834, 8836, 8864, 8896, 9729, 10370, 10372, 10400, 10432, 10880, 12291, 14337, 16422, 16454, 16930, 16962, 16964, 18500, 19008, 24610], [32, 64, 128], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_26 : cachedTransverse [[1, 0, 4, 3, 5, 2], [1, 4, 0, 3, 2, 5], [2, 0, 4, 3, 1, 5]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[1, 0, 4, 3, 5, 2], [1, 4, 0, 3, 2, 5], [2, 0, 4, 3, 1, 5]].mergeSort (fun a b => decide (length b ≤ length a))) = [[1, 0, 4, 3, 5, 2], [1, 4, 0, 3, 2, 5], [2, 0, 4, 3, 1, 5]] from by cbv]
  apply route_certificate _ _ [[5103, 5118, 5615, 5630, 7791, 7805, 7855, 7869, 8165, 8166, 8169, 8170, 13551, 13563, 13803, 13806, 13999, 14011, 14314, 16043, 16045, 16105, 21231, 21239, 21479, 21486, 22127, 22135, 22502, 24167, 24173, 24293], [583, 589, 598, 604, 775, 781, 790, 796, 865, 868, 880, 961, 964, 976, 1095, 1101, 1110, 1116, 1287, 1293, 1302, 1308, 1377, 1380, 1392, 1473, 1476, 1488, 3617, 3649, 3650, 3652, 3656, 3713, 3841, 3842, 3844, 3848, 4135, 4139, 4150, 4154, 4359, 4363, 4374, 4378, 4449, 4450, 4464, 4513, 4514, 4528, 4746, 4748, 4776, 4808, 4867, 4869, 4882, 4884, 4897, 4912, 4929, 4944, 5193, 5196, 5257, 5258, 5260, 5288, 5313, 5320, 5379, 5381, 5394, 5396, 5409, 5424, 5441, 5456, 5665, 5666, 5704, 5761, 5762, 5768, 6689, 6690, 6913, 6914, 7681, 7936, 9223, 9229, 9235, 9241, 9283, 9286, 9289, 9292, 9313, 9409, 9475, 9478, 9481, 9484, 9568, 9664, 9761, 9794, 9800, 9857, 9986, 9992, 11777, 12295, 12299, 12307, 12323, 12326, 12330, 12385, 12449, 12547, 12550, 12554, 12640, 12704, 12833, 12834, 13058, 13315, 13317, 13329, 13345, 13377, 13569, 13570, 13572, 13600, 13632, 13825, 14080, 14849, 16903, 16909, 16917, 16965, 16966, 16972, 16993, 17089, 17157, 17158, 17164, 17248, 17344, 17985, 17988, 18180, 20995, 20997, 21025, 21026, 21057, 21250, 21252, 21280, 21312, 23041], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exclusion_27 : cachedTransverse [[1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 5, 2], [1, 4, 0, 3, 2, 5], [2, 0, 4, 3, 1, 5]] = false := by
  unfold cachedTransverse
  dsimp only
  rw [show ([[1, 0, 2, 3, 4, 5], [0, 1, 4, 3, 5, 2], [1, 4, 0, 3, 2, 5], [2, 0, 4, 3, 1, 5]].mergeSort (fun a b => decide (length b ≤ length a))) = [[1, 4, 0, 3, 2, 5], [2, 0, 4, 3, 1, 5], [0, 1, 4, 3, 5, 2], [1, 0, 2, 3, 4, 5]] from by cbv]
  apply route_certificate _ _ [[24143, 24157, 24207, 24221, 24293, 24297, 24517, 24521, 28247, 28253, 28439, 28445, 28517, 28529, 28613, 28625, 30255, 30267, 30351, 30363, 30435, 30441, 30627, 30633, 31287, 31291, 31511, 31515, 31587, 31601, 31651, 31665, 32395, 32397, 32425, 32457, 32531, 32533, 32561, 32593], [16966, 16972, 16980, 17030, 17044, 17120, 17158, 17164, 17248, 17344, 17478, 17484, 17670, 17676, 17760, 17856, 17986, 17988, 17992, 18178, 18180, 18184, 18502, 18516, 18566, 18580, 18656, 18880, 19010, 19012, 19024, 19074, 19076, 19088, 19969, 20518, 20522, 20742, 20746, 20832, 20896, 21026, 21250, 21252, 21280, 21312, 21762, 21764, 21792, 21824, 22272, 22531, 22545, 23041, 24614, 24626, 24710, 24722, 24800, 24992, 25122, 25218, 25220, 25248, 25280, 25603, 25609, 26113, 26754, 26756, 26784, 26816, 27264, 28675, 29697, 30721], [32, 64, 128], []]
  simp only [List.map_cons, List.map_nil, routeCheck, List.not_mem_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals decide +kernel



set_option maxRecDepth 10000 in
private theorem masks_excluded (fs : List Permutation) (hf : fs ∈ allSplittings) :
    fs.all (knownPermutations.contains ·) = true ∧ cachedTransverse fs = false := by
  simp only [allSplittings, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · decide
    · first
      | exact exclusion_0
      | exact exclusion_1
      | exact exclusion_2
      | exact exclusion_3
      | exact exclusion_4
      | exact exclusion_5
      | exact exclusion_6
      | exact exclusion_7
      | exact exclusion_8
      | exact exclusion_9
      | exact exclusion_10
      | exact exclusion_11
      | exact exclusion_12
      | exact exclusion_13
      | exact exclusion_14
      | exact exclusion_15
      | exact exclusion_16
      | exact exclusion_17
      | exact exclusion_18
      | exact exclusion_19
      | exact exclusion_20
      | exact exclusion_21
      | exact exclusion_22
      | exact exclusion_23
      | exact exclusion_24
      | exact exclusion_25
      | exact exclusion_26
      | exact exclusion_27

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem obstruction :
    length u + length u + length c = 15 ∧ topProduct u u c = 2 ∧
    ∀ ws : Triple, Relation.ReflTransGen (fun a b => b ∈ neighbors a) [u, u, c] ws →
      (∀ w ∈ ws, (supportIntervals w).length ≤ 2) ∧
      ∀ fs ∈ splittings ws, canBeTransverse fs = false := by
  refine ⟨by decide, by cbv, ?_⟩
  intro ws hws
  have listed := reachable_is_listed ws hws
  constructor
  · intro w hw
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp support_bound ws listed) w hw)
  · intro fs hfs
    have added := List.contains_iff_mem.mp
      (List.all_eq_true.mp (List.all_eq_true.mp every_split_listed ws listed) fs hfs)
    obtain ⟨hknown, hfalse⟩ := masks_excluded fs added
    apply (Bool.not_eq_true _).mp
    intro ht
    have hc := cached_correct fs
      (fun w hw => List.contains_iff_mem.mp (List.all_eq_true.mp hknown w hw)) ht
    exact Bool.noConfusion (hc.symm.trans hfalse)

end OMA.S_arxiv_2106_08716

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_08716.main :=
  OMA.S_arxiv_2106_08716.obstruction
