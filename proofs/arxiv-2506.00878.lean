import OMAStatements.S_arxiv_2506_00878

open OMA.S_arxiv_2506_00878

/- The two copies of Figure 14(1) each omit the same inner corner.
The four exposed neighbors are matched in cyclic order, with a one-position
shift; four new uncrossed edges split the four seam faces. The second copy
has the reverse rotation and the opposite bipartition. -/
private def witness : Drawing where
  rotation := [
    [5, 7, 1, 41, 29, 27],
    [0, 8, 10, 2],
    [41, 1, 11, 13, 31],
    [16, 4, 14, 26],
    [55, 5, 27, 3],
    [55, 6, 0, 4],
    [17, 19, 7, 5],
    [6, 54, 8, 0],
    [7, 54, 9, 1],
    [8, 20, 22, 10],
    [1, 9, 57, 11],
    [2, 10, 57, 12],
    [25, 13, 11, 23],
    [56, 14, 2, 12],
    [3, 27, 31, 13, 56],
    [18, 16, 26, 24],
    [17, 55, 3, 15],
    [18, 6, 55, 16],
    [15, 21, 19, 17],
    [6, 18, 20, 54],
    [54, 19, 21, 9],
    [20, 18, 24, 22],
    [57, 9, 21, 23],
    [12, 57, 22, 24],
    [15, 25, 23, 21],
    [26, 56, 12, 24],
    [15, 3, 56, 25],
    [4, 0, 28, 34, 32, 14],
    [29, 37, 35, 27],
    [40, 38, 28, 0],
    [53, 41, 31, 43],
    [30, 2, 14, 32, 59],
    [31, 27, 33, 59],
    [32, 34, 46, 44],
    [27, 35, 58, 33],
    [28, 36, 58, 34],
    [37, 49, 47, 35],
    [38, 61, 36, 28],
    [39, 61, 37, 29],
    [50, 38, 40, 52],
    [39, 29, 41, 60],
    [60, 40, 0, 2, 30],
    [51, 53, 43, 45],
    [42, 30, 59, 44],
    [43, 59, 33, 45],
    [44, 46, 48, 42],
    [58, 47, 45, 33],
    [36, 48, 46, 58],
    [49, 51, 45, 47],
    [50, 48, 36, 61],
    [51, 49, 61, 39],
    [48, 50, 52, 42],
    [51, 39, 60, 53],
    [52, 60, 30, 42],
    [7, 19, 20, 8],
    [16, 17, 5, 4],
    [26, 14, 13, 25],
    [11, 10, 22, 23],
    [35, 47, 46, 34],
    [31, 32, 44, 43],
    [52, 40, 41, 53],
    [50, 49, 37, 38]
  ]
  faces := [
    [0, 1, 2, 41],
    [0, 5, 6, 7],
    [0, 7, 8, 1],
    [0, 27, 4, 5],
    [0, 29, 28, 27],
    [0, 41, 40, 29],
    [1, 8, 9, 10],
    [1, 10, 11, 2],
    [2, 11, 12, 13],
    [2, 13, 14, 31],
    [2, 31, 30, 41],
    [3, 4, 27, 14],
    [3, 14, 56, 26],
    [3, 16, 55, 4],
    [3, 26, 15, 16],
    [4, 55, 5],
    [5, 55, 17, 6],
    [6, 17, 18, 19],
    [6, 19, 54, 7],
    [7, 54, 8],
    [8, 54, 20, 9],
    [9, 20, 21, 22],
    [9, 22, 57, 10],
    [10, 57, 11],
    [11, 57, 23, 12],
    [12, 23, 24, 25],
    [12, 25, 56, 13],
    [13, 56, 14],
    [14, 27, 32, 31],
    [15, 18, 17, 16],
    [15, 24, 21, 18],
    [15, 26, 25, 24],
    [16, 17, 55],
    [18, 21, 20, 19],
    [19, 20, 54],
    [21, 24, 23, 22],
    [22, 23, 57],
    [25, 26, 56],
    [27, 28, 35, 34],
    [27, 34, 33, 32],
    [28, 29, 38, 37],
    [28, 37, 36, 35],
    [29, 40, 39, 38],
    [30, 31, 59, 43],
    [30, 43, 42, 53],
    [30, 53, 60, 41],
    [31, 32, 59],
    [32, 33, 44, 59],
    [33, 34, 58, 46],
    [33, 46, 45, 44],
    [34, 35, 58],
    [35, 36, 47, 58],
    [36, 37, 61, 49],
    [36, 49, 48, 47],
    [37, 38, 61],
    [38, 39, 50, 61],
    [39, 40, 60, 52],
    [39, 52, 51, 50],
    [40, 41, 60],
    [42, 43, 44, 45],
    [42, 45, 48, 51],
    [42, 51, 52, 53],
    [43, 59, 44],
    [45, 46, 47, 48],
    [46, 58, 47],
    [48, 49, 50, 51],
    [49, 61, 50],
    [52, 60, 53]
  ]
  colors := [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false]

private abbrev Vertex := Fin 54

/-- The connected dominating sets, in an order in which every vertex after
the first has a neighbor among the earlier vertices. -/
private def cores : Array (List Vertex) := #[
  [4, 17, 27, 6, 14, 28, 19, 25, 31, 37, 24, 30, 44, 36, 23, 53, 47, 10, 52],
  [0, 1, 5, 29, 8, 16, 38, 9, 15, 37, 22, 26, 50, 13, 51, 42, 43, 32, 33, 34],
  [2, 11, 31, 41, 22, 14, 44, 40, 21, 3, 33, 43, 29, 20, 16, 46, 38, 7, 49, 48],
  [4, 17, 27, 18, 28, 32, 15, 21, 29, 35, 20, 40, 36, 9, 39, 53, 10, 42, 11, 45, 12],
  [1, 8, 10, 19, 23, 6, 20, 12, 5, 13, 14, 26, 31, 44, 45, 46, 48, 35, 51, 52, 39, 38],
  [0, 7, 27, 41, 20, 14, 34, 30, 52, 21, 51, 18, 22, 48, 15, 23, 45, 49, 38],
  [1, 2, 8, 13, 41, 19, 12, 30, 40, 18, 43, 39, 17, 21, 44, 50, 4, 33, 37, 46, 47],
  [1, 2, 8, 11, 31, 41, 7, 14, 44, 40, 3, 39, 16, 50, 15, 49, 51, 24, 36, 35],
  [0, 7, 27, 41, 6, 28, 32, 2, 52, 37, 33, 13, 53, 50, 46, 26, 47, 15, 24, 23, 10],
  [0, 5, 29, 4, 6, 28, 40, 3, 19, 35, 53, 26, 20, 36, 46, 30, 25, 49, 43, 12, 50, 11],
  [6, 17, 18, 21, 22, 24, 9, 25, 8, 14, 27, 31, 28, 34, 30, 47, 53, 48, 52, 39],
  [2, 11, 13, 41, 22, 26, 52, 3, 25, 39, 16, 38, 17, 49, 6, 36, 7, 35, 34, 46, 33, 45, 42],
  [1, 2, 10, 31, 23, 30, 24, 21, 25, 20, 26, 3, 4, 5, 27, 34, 47, 48, 45, 49, 38, 39],
  [0, 5, 7, 27, 41, 16, 8, 32, 52, 15, 9, 31, 51, 18, 10, 48, 23, 47, 12, 36, 37],
  [0, 5, 29, 6, 16, 19, 20, 21, 24, 23, 12, 13, 2, 31, 32, 33, 43, 34, 42, 51, 50, 49],
  [2, 11, 13, 31, 26, 44, 3, 15, 33, 45, 4, 18, 24, 42, 48, 19, 53, 49, 8, 36, 38, 7, 37],
  [3, 14, 16, 25, 27, 12, 28, 32, 11, 29, 43, 22, 38, 40, 9, 49, 53, 8, 48, 19, 47],
  [0, 7, 41, 6, 30, 40, 17, 43, 39, 16, 42, 50, 3, 15, 45, 24, 46, 23, 35, 12, 22],
  [0, 1, 5, 7, 29, 2, 10, 4, 31, 23, 30, 44, 24, 45, 15, 46, 18, 47, 36, 49, 50, 51],
  [0, 1, 7, 27, 10, 20, 14, 28, 21, 25, 35, 18, 36, 15, 49, 48, 50, 45, 42, 44, 53],
  [0, 1, 27, 29, 8, 14, 34, 40, 9, 19, 25, 31, 47, 22, 6, 24, 30, 36, 15, 43, 42, 51],
  [2, 13, 31, 41, 12, 14, 26, 44, 40, 23, 15, 45, 18, 42, 46, 17, 19, 35, 6, 20, 36, 37],
  [3, 14, 16, 27, 17, 32, 34, 18, 43, 47, 19, 21, 30, 44, 8, 22, 53, 11, 52, 39, 38]
]

/-- Bit `i` in column `v` records membership of `v` in core `i`. -/
private def columns : Array ℕ := #[1991458, 1839314, 2415044, 4430468, 299593, 291346, 3297041, 960932, 5350610, 1123338, 799001, 4295308, 2318936, 2148690, 7931061, 4104618, 4417670, 6425673, 7119976, 7455313, 2642492, 4740204, 5442598, 2519345, 1496449, 1646081, 2136850, 5846313, 591625, 1393166, 5641825, 3470485, 4284682, 51526, 5266466, 2755224, 3975817, 2138435, 4298806, 4332760, 3343052, 2238948, 3852298, 5456454, 7110869, 3053624, 2493268, 5584193, 635956, 907940, 934850, 1335474, 4205873, 4818697]

private def column (v : ℕ) : ℕ := columns[v]?.getD 0

private def coreCount : ℕ := 23

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem columns_correct : ∀ (v : Vertex) (i : Fin coreCount),
    (column v).testBit i = (cores[i.val]?.getD []).contains v := by
  decide +kernel

private def avoided (a b c : ℕ) : Bool :=
  (column a ||| column b ||| column c) != 2 ^ coreCount - 1

private def coveredAt (a : ℕ) : Bool :=
  (List.range' (a + 1) (53 - a)).all fun b =>
    (List.range' (b + 1) (53 - b)).all fun c => avoided a b c

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coverage : ∀ a : Vertex, coveredAt a = true := by
  decide +kernel

private abbrev Adj (u v : Vertex) : Prop := v.val ∈ witness.neighbors u


private def grow (seen : List Vertex) : List Vertex → Bool
  | [] => true
  | v :: rest => seen.any (fun w => decide (Adj w v)) && grow (v :: seen) rest

private def isCore (xs : List Vertex) : Bool :=
  match xs with
  | [] => false
  | r :: rest => grow [r] rest && (List.finRange witness.order).all
      (fun v => xs.contains v || xs.any (fun w => decide (Adj w v)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cores_valid : ∀ i : Fin coreCount, isCore (cores[i.val]?.getD []) = true := by
  decide +kernel

private theorem grow_constant (side : Vertex → Bool) (R : List ℕ) (value : Bool)
    (edges : ∀ u v : Vertex, u.val ∉ R → v.val ∉ R → Adj u v → side u = side v)
    (seen rest : List Vertex) (hg : grow seen rest = true)
    (hs : ∀ u ∈ seen, u.val ∉ R ∧ side u = value)
    (hr : ∀ u ∈ rest, u.val ∉ R) : ∀ u ∈ rest, side u = value := by
  induction rest generalizing seen with
  | nil => simp
  | cons v rest ih =>
    simp only [grow, Bool.and_eq_true] at hg
    obtain ⟨w, hw, hwv⟩ := List.any_eq_true.mp hg.1
    have hv : side v = value :=
      (edges w v (hs w hw).1 (hr v (by simp)) (of_decide_eq_true hwv)).symm.trans (hs w hw).2
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hv
    · apply ih (v :: seen) hg.2 _ (fun t ht => hr t (List.mem_cons_of_mem _ ht)) u hu
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨hr t (by simp), hv⟩
      · exact hs t ht

private theorem core_connected (xs : List Vertex) (removed : List ℕ)
    (valid : isCore xs = true) (stays : ∀ v ∈ xs, (v : Vertex).val ∉ removed) :
    witness.connectedAfter removed := by
  cases xs with
  | nil => simp [isCore] at valid
  | cons root rest =>
    simp only [isCore, Bool.and_eq_true] at valid
    intro side edges u v hu hv
    have hcore (t : Vertex) (ht : t ∈ root :: rest) : side t = side root := by
      rcases List.mem_cons.mp ht with rfl | ht
      · rfl
      · exact grow_constant side removed (side root) edges [root] rest valid.1
          (by intro q hq; simp at hq; subst q; exact ⟨stays root (by simp), rfl⟩)
          (fun q hq => stays q (List.mem_cons_of_mem _ hq)) t ht
    have hall (t : Vertex) (ht : t.val ∉ removed) : side t = side root := by
      have ht' := List.all_eq_true.mp valid.2 t (List.mem_finRange t)
      rcases Bool.or_eq_true_iff.mp ht' with hmem | hadj
      · exact hcore t (List.contains_iff_mem.mp hmem)
      · obtain ⟨s, hs, hst⟩ := List.any_eq_true.mp hadj
        exact (edges s t (stays s hs) ht (of_decide_eq_true hst)).symm.trans (hcore s hs)
    exact (hall u hu).trans (hall v hv).symm

private theorem lowerConnectivity : ∀ a b c : Vertex, a < b → b < c →
    witness.connectedAfter [a, b, c] := by
  intro a b c hab hbc
  have ha : a.val < 54 := a.isLt
  have hb : b.val < 54 := b.isLt
  have hc : c.val < 54 := c.isLt
  have hab' : a.val < b.val := hab
  have hbc' : b.val < c.val := hbc
  have h1 := List.all_eq_true.mp (coverage a) b.val (by rw [List.mem_range'_1]; omega)
  have h2 := List.all_eq_true.mp h1 c.val (by rw [List.mem_range'_1]; omega)
  have unequal : (column a ||| column b ||| column c) ≠ 2 ^ coreCount - 1 := by
    simpa [avoided] using h2
  have small : ∀ i : Vertex, column i < 2 ^ coreCount := by decide +kernel
  have miss : ∃ i : Fin coreCount, (column a ||| column b ||| column c).testBit i = false := by
    by_contra h
    apply unequal
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_two_pow_sub_one]
    by_cases hj : j < coreCount
    · have hbit : (column a ||| column b ||| column c).testBit j = true := by
        cases hcase : (column a ||| column b ||| column c).testBit j
        · exact False.elim (h ⟨⟨j, hj⟩, hcase⟩)
        · rfl
      rw [decide_eq_true_eq.mpr hj]
      exact hbit
    · have hl : 2 ^ coreCount ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      simp [Nat.testBit_eq_false_of_lt ((small a).trans_le hl),
        Nat.testBit_eq_false_of_lt ((small b).trans_le hl),
        Nat.testBit_eq_false_of_lt ((small c).trans_le hl), hj]
  obtain ⟨i, hi⟩ := miss
  have outside : ∀ t ∈ [a, b, c], t ∉ cores[i.val]?.getD [] := by
    intro t ht hm
    simp only [Nat.testBit_or, Bool.or_eq_false_iff, columns_correct] at hi
    have ht' : t = a ∨ t = b ∨ t = c := by simpa using ht
    have hmem := List.contains_iff_mem.mpr hm
    rcases ht' with rfl | rfl | rfl <;> simp_all
  apply core_connected _ _ (cores_valid i)
  intro t ht hdel
  have ht' : t = a ∨ t = b ∨ t = c := by
    simpa [Fin.ext_iff] using hdel
  exact outside t (by simpa using ht') ht

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2506_00878.main) := by
  intro h
  have disconnected : ¬ witness.connectedAfter [0, 2, 8, 10] := by
    intro hconn
    let side : Vertex → Bool := fun v => v == 1
    have edges : ∀ u v : Vertex, u.val ∉ ([0, 2, 8, 10] : List ℕ) →
        v.val ∉ ([0, 2, 8, 10] : List ℕ) → Adj u v → side u = side v := by
      decide +kernel
    exact (by decide : side 1 ≠ side 3) (hconn side edges (1 : Vertex) (3 : Vertex) (by decide) (by decide))
  have hc : witness.connectivityFour := by
    exact ⟨by decide, lowerConnectivity, (0 : Vertex), (2 : Vertex), (8 : Vertex), (10 : Vertex), by decide, by decide, by decide, disconnected⟩
  have absurdBound := h witness (by decide +kernel) (by decide +kernel) hc
  exact (by decide : ¬ (13 * witness.order ≤ 6 * witness.size + 28)) absurdBound
