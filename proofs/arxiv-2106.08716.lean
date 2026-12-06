import OMAStatements.S_arxiv_2106_08716
open OMA.S_arxiv_2106_08716

namespace X

def integrateMonomial' (e : Exponents) : ℤ :=
  if e.insertionSort (· ≤ ·) == identity then (if (15 - length e) % 2 = 0 then 1 else -1) else 0

theorem integrateMonomial_eq : integrateMonomial = integrateMonomial' := by
  funext e
  unfold integrateMonomial integrateMonomial'
  rw [List.mergeSort_eq_insertionSort]

def topProduct' (u v w : Permutation) : ℤ :=
  (((schubert 15 u).flatMap fun (a, x) =>
    (schubert 15 v).flatMap fun (b, y) =>
      (schubert 15 w).map fun (c, z) =>
        x * y * z * integrateMonomial' ((a.zipWith (· + ·) b).zipWith (· + ·) c))).sum

theorem topProduct_eq : topProduct = topProduct' := by
  funext u v w
  unfold topProduct topProduct'
  rw [integrateMonomial_eq]

theorem t2 : topProduct u u c = 2 := by rw [topProduct_eq]; decide +kernel

def normalize' (xs : Triple) : Triple := xs.insertionSort (· ≤ ·)

theorem normalize_eq : OMA.S_arxiv_2106_08716.normalize = normalize' := by
  funext xs
  unfold OMA.S_arxiv_2106_08716.normalize normalize'
  rw [List.mergeSort_eq_insertionSort]

theorem t3 : normalize' [u,c,u] = [u,u,c] := by decide +kernel

theorem land_eq_left_iff (a b : ℕ) : a &&& b = a ↔ ∀ i, a.testBit i = true → b.testBit i = true := by
  constructor
  · intro h i hi
    have := congrArg (fun x => x.testBit i) h
    simp only [Nat.testBit_land, hi, Bool.true_and] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land]
    cases ha : a.testBit i
    · simp
    · simp [h i ha]

theorem cond_swap (m m' r : ℕ) :
    (m &&& r == m && m' &&& (r ^^^ m) == m') = (m' &&& r == m' && m &&& (r ^^^ m') == m) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, land_eq_left_iff, Nat.testBit_xor]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have a1 := h1 i; have a2 := h2 i
      revert a1 a2 hi
      cases m.testBit i <;> cases m'.testBit i <;> cases r.testBit i <;> simp
    · have a1 := h1 i; have a2 := h2 i
      revert a1 a2 hi
      cases m.testBit i <;> cases m'.testBit i <;> cases r.testBit i <;> simp
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have a1 := h1 i; have a2 := h2 i
      revert a1 a2 hi
      cases m.testBit i <;> cases m'.testBit i <;> cases r.testBit i <;> simp
    · have a1 := h1 i; have a2 := h2 i
      revert a1 a2 hi
      cases m.testBit i <;> cases m'.testBit i <;> cases r.testBit i <;> simp

theorem partitions_swap (A B : List ℕ) (t : List (List ℕ)) (r : ℕ) :
    partitions (A :: B :: t) r = partitions (B :: A :: t) r := by
  simp only [partitions]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨m, hm, h1, m', hm', h2, h3⟩
    have hc := cond_swap m m' r
    simp only [h1, h2, Bool.and_self] at hc
    rw [eq_comm, Bool.and_eq_true] at hc
    refine ⟨m', hm', hc.1, m, hm, hc.2, ?_⟩
    rwa [Nat.xor_assoc, Nat.xor_comm m' m, ← Nat.xor_assoc]
  · rintro ⟨m, hm, h1, m', hm', h2, h3⟩
    have hc := cond_swap m' m r
    simp only [h1, h2, Bool.and_self] at hc
    rw [Bool.and_eq_true] at hc
    refine ⟨m', hm', hc.1, m, hm, hc.2, ?_⟩
    rwa [Nat.xor_assoc, Nat.xor_comm m' m, ← Nat.xor_assoc]

theorem partitions_perm {l l' : List (List ℕ)} (h : l.Perm l') : ∀ r, partitions l r = partitions l' r := by
  induction h with
  | nil => intro r; rfl
  | cons x _ ih => intro r; simp only [partitions, ih]
  | swap x y t => intro r; exact partitions_swap y x t r
  | trans _ _ ih1 ih2 => intro r; rw [ih1, ih2]

theorem canBeTransverse_eq (factors : List Permutation) : canBeTransverse factors =
    partitions (factors.map normalMasks) (2 ^ 15 - 1) := by
  unfold canBeTransverse
  exact partitions_perm ((List.mergeSort_perm _ _).map _) _

def S : List Triple := [[[0, 3, 2, 1, 5, 4], [0, 3, 2, 1, 5, 4], [4, 0, 2, 5, 1, 3]],
  [[1, 0, 4, 3, 2, 5], [1, 0, 4, 3, 2, 5], [2, 4, 0, 3, 5, 1]],
  [[0, 3, 2, 1, 5, 4], [0, 4, 2, 5, 1, 3], [3, 0, 2, 1, 5, 4]],
  [[0, 3, 2, 1, 5, 4], [0, 3, 2, 5, 1, 4], [4, 0, 2, 1, 5, 3]],
  [[1, 0, 4, 3, 2, 5], [1, 4, 0, 3, 2, 5], [2, 0, 4, 3, 5, 1]],
  [[1, 0, 4, 3, 2, 5], [1, 0, 4, 3, 5, 2], [2, 4, 0, 3, 1, 5]],
  [[0, 3, 2, 5, 1, 4], [0, 4, 2, 1, 5, 3], [3, 0, 2, 1, 5, 4]],
  [[0, 3, 2, 1, 5, 4], [0, 4, 2, 1, 5, 3], [3, 0, 2, 5, 1, 4]],
  [[1, 0, 4, 3, 5, 2], [1, 4, 0, 3, 2, 5], [2, 0, 4, 3, 1, 5]],
  [[1, 0, 4, 3, 2, 5], [1, 4, 0, 3, 5, 2], [2, 0, 4, 3, 1, 5]]]

def P22 : List Permutation := [[0, 1, 2, 3, 5, 4], [0, 1, 4, 3, 2, 5], [0, 1, 4, 3, 5, 2], [0, 3, 2, 1, 4, 5], [0, 3, 2, 1, 5, 4], [0, 3, 2, 5, 1, 4], [0, 4, 2, 1, 5, 3], [0, 4, 2, 5, 1, 3], [1, 0, 2, 3, 4, 5], [1, 0, 4, 3, 2, 5], [1, 0, 4, 3, 5, 2], [1, 4, 0, 3, 2, 5], [1, 4, 0, 3, 5, 2], [2, 0, 4, 3, 1, 5], [2, 0, 4, 3, 5, 1], [2, 4, 0, 3, 1, 5], [2, 4, 0, 3, 5, 1], [3, 0, 2, 1, 4, 5], [3, 0, 2, 1, 5, 4], [3, 0, 2, 5, 1, 4], [4, 0, 2, 1, 5, 3], [4, 0, 2, 5, 1, 3]]

def table : List (Permutation × List ℕ) := [([0, 1, 2, 3, 5, 4], [16, 256, 2048, 8192, 16384]),
  ([0, 1, 4, 3, 2, 5], [140, 200, 276, 336, 1036, 1216, 1544, 1664, 2068, 2368, 2576, 2816, 4108, 4120, 4288, 4480, 5632, 7168, 8212, 8216, 8512, 8576, 10752, 11264]),
  ([0, 1, 4, 3, 5, 2], [8472, 8592, 10264, 10624, 11280, 11520, 16660, 16720, 18452, 18752, 18960, 19200, 24596, 24600, 24896, 24960, 27136, 27648]),
  ([0, 3, 2, 1, 4, 5], [70, 100, 138, 168, 274, 304, 518, 524, 532, 608, 704, 832, 1034, 1036, 1048, 1184, 1216, 1408, 2066, 2068, 2072, 2336, 2368, 2432]),
  ([0, 3, 2, 1, 5, 4], [86, 154, 356, 424, 534, 540, 864, 960, 1050, 1052, 1440, 1472, 2572, 2580, 2752, 2880, 3084, 3096, 3264, 3456, 8330, 8360, 8466, 8496, 9226, 9240, 9376, 9600, 10258, 10264, 10528, 10624, 16454, 16484, 16658, 16688, 16902, 16916, 16992, 17216, 18450, 18452, 18720, 18752]),
  ([0, 3, 2, 5, 1, 4], [1180, 1480, 2332, 2512, 3212, 3272, 3348, 3408, 4250, 4520, 5146, 5148, 5536, 5568, 7180, 7192, 7360, 7552, 8474, 8624, 10266, 10268, 10656, 10688, 11284, 11288, 11584, 11648, 12426, 12456, 12562, 12592, 13322, 13336, 13472, 13696, 14354, 14360, 14624, 14720]),
  ([0, 4, 2, 1, 5, 3], [2588, 3008, 3100, 3520, 8346, 8474, 8616, 8624, 9242, 9632, 10266, 10656, 16470, 16662, 16740, 16752, 16918, 17248, 18454, 18784]),
  ([0, 4, 2, 5, 1, 3], [3228, 3356, 3528, 3536, 7196, 7616, 11292, 11712, 12442, 12570, 12712, 12720, 13338, 13728, 14362, 14752]),
  ([1, 0, 2, 3, 4, 5], [1, 2, 4, 8, 16]),
  ([1, 0, 4, 3, 2, 5], [142, 202, 204, 278, 338, 340, 1037, 1220, 1224, 1545, 1548, 1668, 1672, 2069, 2372, 2384, 2577, 2580, 2820, 2832, 4109, 4110, 4121, 4122, 4290, 4296, 4482, 4488, 5633, 5640, 7169, 7176, 8213, 8214, 8217, 8218, 8514, 8528, 8578, 8592, 10753, 10768, 11265, 11280]),
  ([1, 0, 4, 3, 5, 2], [8474, 8594, 8600, 10265, 10632, 10640, 11281, 11288, 11528, 11536, 16662, 16722, 16724, 18453, 18756, 18768, 18961, 18964, 19204, 19216, 24597, 24598, 24601, 24602, 24898, 24912, 24962, 24976, 27137, 27152, 27649, 27664]),
  ([1, 4, 0, 3, 2, 5], [174, 206, 234, 236, 310, 342, 370, 372, 1102, 1116, 1166, 1180, 1252, 1256, 1476, 1480, 2134, 2140, 2326, 2332, 2404, 2416, 2500, 2512, 4142, 4154, 4238, 4250, 4322, 4328, 4514, 4520, 8246, 8250, 8470, 8474, 8546, 8560, 8610, 8624]),
  ([1, 4, 0, 3, 5, 2], [2396, 2460, 2516, 2520, 8506, 8602, 8626, 8632, 10394, 10396, 10522, 10524, 10664, 10672, 10696, 10704, 16694, 16726, 16754, 16756, 18518, 18524, 18710, 18716, 18788, 18800, 18884, 18896, 24630, 24634, 24854, 24858, 24930, 24944, 24994, 25008]),
  ([2, 0, 4, 3, 1, 5], [1228, 1676, 2388, 2836, 4238, 4250, 4298, 4490, 5133, 5145, 5641, 7177, 8470, 8474, 8530, 8594, 10261, 10265, 10769, 11281]),
  ([2, 0, 4, 3, 5, 1], [10648, 11544, 18772, 19220, 24854, 24858, 24914, 24978, 26645, 26649, 27153, 27665]),
  ([2, 4, 0, 3, 1, 5], [1230, 1244, 1260, 1484, 2390, 2396, 2420, 2516, 4270, 4282, 4330, 4522, 8502, 8506, 8562, 8626]),
  ([2, 4, 0, 3, 5, 1], [10650, 10652, 10680, 10712, 18774, 18780, 18804, 18900, 24886, 24890, 24946, 25010]),
  ([3, 0, 2, 1, 4, 5], [71, 78, 86, 139, 142, 154, 275, 278, 282, 519, 525, 533, 1035, 1037, 1049, 2067, 2069, 2073]),
  ([3, 0, 2, 1, 5, 4], [87, 94, 155, 158, 334, 342, 398, 410, 535, 541, 1051, 1053, 2573, 2581, 3085, 3097, 8331, 8346, 8467, 8474, 9227, 9241, 10259, 10265, 16455, 16470, 16659, 16662, 16903, 16917, 18451, 18453]),
  ([3, 0, 2, 5, 1, 4], [1181, 1182, 1422, 1436, 2333, 2334, 2454, 2460, 3213, 3228, 3349, 3356, 4251, 4254, 4494, 4506, 5147, 5149, 7181, 7193, 8475, 8478, 8598, 8602, 10267, 10269, 11285, 11289, 12427, 12442, 12563, 12570, 13323, 13337, 14355, 14361]),
  ([4, 0, 2, 1, 5, 3], [350, 414, 2589, 3101, 8347, 8475, 9243, 10267, 16471, 16663, 16919, 18455]),
  ([4, 0, 2, 5, 1, 3], [1438, 2462, 3229, 3357, 4510, 7197, 8606, 11293, 12443, 12571, 13339, 14363])]

def F : List (List Permutation) := [[[4, 0, 2, 5, 1, 3], [0, 3, 2, 1, 5, 4], [0, 3, 2, 1, 5, 4]],
  [[4, 0, 2, 5, 1, 3], [0, 3, 2, 1, 5, 4], [0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4]],
  [[4, 0, 2, 5, 1, 3], [0, 3, 2, 1, 4, 5], [0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [0, 1, 2, 3, 5, 4]],
  [[2, 4, 0, 3, 5, 1], [1, 0, 4, 3, 2, 5], [1, 0, 4, 3, 2, 5]],
  [[2, 4, 0, 3, 5, 1], [1, 0, 4, 3, 2, 5], [0, 1, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5]],
  [[2, 4, 0, 3, 5, 1], [0, 1, 4, 3, 2, 5], [0, 1, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5], [1, 0, 2, 3, 4, 5]],
  [[0, 4, 2, 5, 1, 3], [3, 0, 2, 1, 5, 4], [0, 3, 2, 1, 5, 4]],
  [[0, 4, 2, 5, 1, 3], [3, 0, 2, 1, 4, 5], [0, 3, 2, 1, 5, 4], [0, 1, 2, 3, 5, 4]],
  [[0, 4, 2, 5, 1, 3], [3, 0, 2, 1, 5, 4], [0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4]],
  [[0, 4, 2, 5, 1, 3], [3, 0, 2, 1, 4, 5], [0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4], [0, 1, 2, 3, 5, 4]],
  [[4, 0, 2, 1, 5, 3], [0, 3, 2, 5, 1, 4], [0, 3, 2, 1, 5, 4]],
  [[4, 0, 2, 1, 5, 3], [0, 3, 2, 5, 1, 4], [0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4]],
  [[2, 0, 4, 3, 5, 1], [1, 4, 0, 3, 2, 5], [1, 0, 4, 3, 2, 5]],
  [[2, 0, 4, 3, 5, 1], [1, 4, 0, 3, 2, 5], [0, 1, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5]],
  [[2, 4, 0, 3, 1, 5], [1, 0, 4, 3, 5, 2], [1, 0, 4, 3, 2, 5]],
  [[2, 4, 0, 3, 1, 5], [0, 1, 4, 3, 5, 2], [1, 0, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5]],
  [[2, 4, 0, 3, 1, 5], [1, 0, 4, 3, 5, 2], [0, 1, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5]],
  [[2, 4, 0, 3, 1, 5], [0, 1, 4, 3, 5, 2], [0, 1, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5], [1, 0, 2, 3, 4, 5]],
  [[0, 4, 2, 1, 5, 3], [0, 3, 2, 5, 1, 4], [3, 0, 2, 1, 5, 4]],
  [[0, 4, 2, 1, 5, 3], [0, 3, 2, 5, 1, 4], [3, 0, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4]],
  [[0, 4, 2, 1, 5, 3], [3, 0, 2, 5, 1, 4], [0, 3, 2, 1, 5, 4]],
  [[0, 4, 2, 1, 5, 3], [3, 0, 2, 5, 1, 4], [0, 3, 2, 1, 4, 5], [0, 1, 2, 3, 5, 4]],
  [[2, 0, 4, 3, 1, 5], [1, 4, 0, 3, 2, 5], [1, 0, 4, 3, 5, 2]],
  [[2, 0, 4, 3, 1, 5], [1, 4, 0, 3, 2, 5], [0, 1, 4, 3, 5, 2], [1, 0, 2, 3, 4, 5]],
  [[2, 0, 4, 3, 1, 5], [1, 4, 0, 3, 5, 2], [1, 0, 4, 3, 2, 5]],
  [[2, 0, 4, 3, 1, 5], [1, 4, 0, 3, 5, 2], [0, 1, 4, 3, 2, 5], [1, 0, 2, 3, 4, 5]]]

def nmTable (v : Permutation) : List ℕ := ((table.find? (fun p => p.1 == v)).map (·.2)).getD []

theorem table_ok : ∀ v ∈ P22, ∀ m ∈ normalMasks v, m ∈ nmTable v := by decide +kernel

theorem partitions_mono' (A B : Permutation → List ℕ) (fs : List Permutation)
    (hfs : ∀ f ∈ fs, ∀ m ∈ A f, m ∈ B f) :
    ∀ r, partitions (fs.map A) r = true → partitions (fs.map B) r = true := by
  induction fs with
  | nil => intro r h; exact h
  | cons f fs ih =>
    intro r h
    simp only [List.map_cons, partitions, List.any_eq_true, Bool.and_eq_true] at h ⊢
    obtain ⟨m, hm, h1, h2⟩ := h
    exact ⟨m, hfs f List.mem_cons_self m hm, h1,
      ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg)) _ h2⟩

theorem partitions_mono (fs : List Permutation) (hfs : ∀ f ∈ fs, ∀ m ∈ normalMasks f, m ∈ nmTable f) :
    ∀ r, partitions (fs.map normalMasks) r = true → partitions (fs.map nmTable) r = true :=
  partitions_mono' _ _ fs hfs

def neighbors' (ws : Triple) : List Triple :=
  normalize' (ws.map diagramAutomorphism) :: (List.range 5).flatMap fun i =>
    match ws.zipIdx.partition (fun (w, _) => hasDescent w i) with
    | ([(_, source)], ascents) => ascents.map fun (_, target) =>
        normalize' (ws.zipIdx.map fun (w, j) =>
          if j == source || j == target then swap w i (i+1) else w)
    | _ => []

theorem neighbors_eq : neighbors = neighbors' := by
  funext ws
  unfold neighbors neighbors'
  rw [normalize_eq]

theorem closure_ok : ∀ a ∈ S, ∀ b ∈ neighbors' a, b ∈ S := by decide +kernel

theorem props_ok : ∀ ws ∈ S, (∀ w ∈ ws, (supportIntervals w).length ≤ 2) ∧
    ∀ fs ∈ splittings ws, ∃ g ∈ F, fs.Perm g := by
  decide +kernel

theorem F_ok : ∀ g ∈ F, (∀ f ∈ g, f ∈ P22) ∧ partitions (g.map nmTable) (2 ^ 15 - 1) = false := by
  decide +kernel

theorem start_mem : [u, u, c] ∈ S := by decide +kernel

theorem len_ok : length u + length u + length c = 15 := by decide +kernel

end X

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_08716.main := by
  refine ⟨X.len_ok, X.t2, ?_⟩
  intro ws hws
  have hS : ws ∈ X.S := by
    induction hws with
    | refl => exact X.start_mem
    | tail _ hb ih => exact X.closure_ok _ ih _ (X.neighbors_eq ▸ hb)
  obtain ⟨h1, h2⟩ := X.props_ok ws hS
  refine ⟨h1, fun fs hfs => ?_⟩
  obtain ⟨g, hg, hperm⟩ := h2 fs hfs
  obtain ⟨hP, hF⟩ := X.F_ok g hg
  rw [X.canBeTransverse_eq, X.partitions_perm (hperm.map _)]
  cases h : partitions (g.map normalMasks) (2 ^ 15 - 1)
  · rfl
  · rw [X.partitions_mono g (fun f hf => X.table_ok f (hP f hf)) _ h] at hF
    exact absurd hF (by decide)
