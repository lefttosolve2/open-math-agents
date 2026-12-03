import OMAStatements.S_mo_324546

-- Problem: Formula for number of edges in Hasse diagram of Young's lattice interval
-- Upstream: formal-conjectures statements/mo-324546.lean:0 (declaration OMA.S_mo_324546.main)
-- Proof outline: (1) interval membership is a cons-recursive validity predicate; the row
-- recurrence rowDP computes (number of shapes, total number of removable cells).
-- (2) Hasse edges in the (convex) interval are exactly the removals of one removable cell.
-- (3) Removing the column of height i+1 is a bijection from shapes with a removable cell in
-- row i onto the interval shiftBounds bs i. (4) Kreweras: the binomial matrix is lower
-- Hessenberg with unit superdiagonal; expanding along the last row gives an alternating sum
-- over prefixes, which matches a telescoping count of (weakly decreasing prefix, strictly
-- increasing tail) pairs, so its determinant counts the shapes of the interval.



namespace OMA.P_mo_324546

open OMA.S_mo_324546

/-- `x` is a weakly decreasing row list of the same length as `bs`, each row within its bounds. -/
def Valid : List (ℕ × ℕ) → List ℕ → Prop
  | [], [] => True
  | (lo, hi) :: bs, j :: xs => lo ≤ j ∧ j ≤ hi ∧ xs.headD 0 ≤ j ∧ Valid bs xs
  | _, _ => False

/-- The `i`-th row of `y` carries a removable cell lying strictly above the lower bound. -/
def Removable (bs : List (ℕ × ℕ)) (y : List ℕ) (i : ℕ) : Prop :=
  (bs.getD i (0, 0)).1 < y.getD i 0 ∧ y.getD (i + 1) 0 < y.getD i 0

instance (bs : List (ℕ × ℕ)) (y : List ℕ) (i : ℕ) : Decidable (Removable bs y i) := by
  unfold Removable; infer_instance

-- V: membership

theorem valid_nil_left (x : List ℕ) : Valid [] x ↔ x = [] := by
  cases x with
  | nil => simp [Valid]
  | cons a l => simp [Valid]

theorem valid_cons_left (lo hi : ℕ) (bs : List (ℕ × ℕ)) (x : List ℕ) :
    Valid ((lo, hi) :: bs) x ↔
      ∃ j xs, x = j :: xs ∧ lo ≤ j ∧ j ≤ hi ∧ xs.headD 0 ≤ j ∧ Valid bs xs := by
  cases x with
  | nil => simp [Valid]
  | cons a l => simp [Valid]

theorem valid_length : ∀ {bs : List (ℕ × ℕ)} {x : List ℕ}, Valid bs x → x.length = bs.length
  | [], x, h => by rw [(valid_nil_left x).1 h]; rfl
  | (lo, hi) :: bs, x, h => by
      obtain ⟨j, xs, rfl, -, -, -, h'⟩ := (valid_cons_left lo hi bs x).1 h
      simp [valid_length h']

theorem mem_rowShapes : ∀ (bs : List (ℕ × ℕ)) (j : ℕ) (x : List ℕ),
    x ∈ rowShapes bs j ↔ Valid bs x ∧ x.headD 0 = j
  | [], j, x => by
      rw [valid_nil_left]
      by_cases hj : j = 0
      · subst hj; simp [rowShapes]
        intro h; subst h; simp
      · simp [rowShapes, hj]
        intro h; subst h; simp; omega
  | (lo, hi) :: bs, j, x => by
      rw [valid_cons_left]
      simp only [rowShapes]
      split_ifs with hc
      · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨q, hq, s, hs, rfl⟩
          rw [mem_rowShapes] at hs
          refine ⟨⟨j, s, rfl, hc.1, hc.2, ?_, hs.1⟩, rfl⟩
          rw [hs.2]; omega
        · rintro ⟨⟨j', xs, rfl, h1, h2, h3, h4⟩, hh⟩
          simp at hh; subst hh
          exact ⟨xs.headD 0, by omega, xs, (mem_rowShapes bs _ xs).2 ⟨h4, rfl⟩, rfl⟩
      · simp only [Finset.notMem_empty, false_iff]
        rintro ⟨⟨j', xs, rfl, h1, h2, h3, h4⟩, hh⟩
        simp at hh; subst hh
        exact hc ⟨h1, h2⟩

theorem valid_headD_le (bs : List (ℕ × ℕ)) (x : List ℕ) (h : Valid bs x) :
    x.headD 0 ≤ (bs.headD (0, 0)).2 := by
  cases bs with
  | nil => rw [(valid_nil_left x).1 h]; simp
  | cons b bs =>
    obtain ⟨lo, hi⟩ := b
    obtain ⟨j, xs, rfl, -, h2, -, -⟩ := (valid_cons_left lo hi bs x).1 h
    simpa using h2

theorem mem_intervalRows (bs : List (ℕ × ℕ)) (x : List ℕ) :
    x ∈ intervalRows bs ↔ Valid bs x := by
  simp only [intervalRows, heights, Finset.mem_biUnion, Finset.mem_range, mem_rowShapes]
  constructor
  · rintro ⟨j, -, h, -⟩; exact h
  · intro h; exact ⟨x.headD 0, by have := valid_headD_le bs x h; omega, h, rfl⟩

-- D: row recurrence

theorem rowShapes_disjoint (bs : List (ℕ × ℕ)) :
    ∀ q ∈ (Set.univ : Set ℕ), ∀ q' ∈ (Set.univ : Set ℕ), q ≠ q' →
      Disjoint (rowShapes bs q) (rowShapes bs q') := by
  intro q _ q' _ hqq
  rw [Finset.disjoint_left]
  intro x h1 h2
  rw [mem_rowShapes] at h1 h2
  exact hqq (h1.2.symm.trans h2.2)

theorem rowDP_eq : ∀ (bs : List (ℕ × ℕ)) (j : ℕ),
    (rowDP bs j).1 = (rowShapes bs j).card ∧
      (rowDP bs j).2 = ∑ x ∈ rowShapes bs j, removableCount bs x
  | [], j => by
      by_cases hj : j = 0
      · subst hj; simp [rowDP, rowShapes, removableCount]
      · simp [rowDP, rowShapes, hj]
  | (lo, hi) :: bs, j => by
      simp only [rowDP, rowShapes]
      split_ifs with hc
      · have hdisj : (↑(Finset.range (j + 1)) : Set ℕ).PairwiseDisjoint
            (fun q => (rowShapes bs q).image (List.cons j)) := by
          intro q _ q' _ hqq
          simp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x h1 h2
          simp only [Finset.mem_image] at h1 h2
          obtain ⟨s, hs, rfl⟩ := h1
          obtain ⟨s', hs', hss⟩ := h2
          simp only [List.cons.injEq, true_and] at hss
          subst hss
          rw [mem_rowShapes] at hs hs'
          exact hqq (hs.2.symm.trans hs'.2)
        constructor
        · simp only
          rw [Finset.card_biUnion hdisj]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.card_image_of_injective _ (List.cons_injective)]
          exact (rowDP_eq bs q).1
        · simp only
          rw [Finset.sum_biUnion hdisj]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_image (fun a _ b _ h => List.cons_injective h)]
          have hfun : ∀ s ∈ rowShapes bs q, removableCount ((lo, hi) :: bs) (j :: s) =
              (if lo < j ∧ q < j then 1 else 0) + removableCount bs s := by
            intro s hs
            rw [mem_rowShapes] at hs
            simp only [removableCount, hs.2]
          rw [Finset.sum_congr rfl hfun, Finset.sum_add_distrib, (rowDP_eq bs q).1,
            (rowDP_eq bs q).2]
          split_ifs <;> simp [add_comm]
      · simp

theorem sum_rowDP (bs : List (ℕ × ℕ)) :
    ∑ j ∈ heights bs, (rowDP bs j).2 = ∑ y ∈ intervalRows bs, removableCount bs y := by
  have hdisj : (↑(heights bs) : Set ℕ).PairwiseDisjoint (rowShapes bs) := by
    intro q _ q' _ hqq
    exact rowShapes_disjoint bs q (Set.mem_univ _) q' (Set.mem_univ _) hqq
  rw [intervalRows, Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl fun j _ => (rowDP_eq bs j).2

-- E: Hasse edges

theorem E_valid_iff : ∀ (bs : List (ℕ × ℕ)) (x : List ℕ), Valid bs x ↔
    (x.length = bs.length ∧
    (∀ t < bs.length, (bs.getD t (0, 0)).1 ≤ x.getD t 0 ∧ x.getD t 0 ≤ (bs.getD t (0, 0)).2) ∧
    (∀ t, x.getD (t + 1) 0 ≤ x.getD t 0))
  | [], [] => by simp [Valid]
  | [], _ :: _ => by simp [Valid]
  | (lo, hi) :: bs, [] => by simp [Valid]
  | (lo, hi) :: bs, j :: xs => by
    rw [Valid, E_valid_iff bs xs]
    constructor
    · rintro ⟨h1, h2, h3, hl, hb, hd⟩
      refine ⟨by simp [hl], ?_, ?_⟩
      · intro t ht
        cases t with
        | zero => simpa using ⟨h1, h2⟩
        | succ t => simpa using hb t (by simp at ht; omega)
      · intro t
        cases t with
        | zero =>
          cases xs with
          | nil => simp
          | cons a as => simpa using h3
        | succ t => simpa using hd t
    · rintro ⟨hl, hb, hd⟩
      refine ⟨by simpa using (hb 0 (by simp)).1, by simpa using (hb 0 (by simp)).2, ?_,
        by simpa using hl, ?_, ?_⟩
      · have := hd 0
        cases xs with
        | nil => simp
        | cons a as => simpa using this
      · intro t ht
        simpa using hb (t + 1) (by simp; omega)
      · intro t
        simpa using hd (t + 1)

theorem E_getD_set (y : List ℕ) (i a t : ℕ) (hi : i < y.length) :
    (y.set i a).getD t 0 = if t = i then a else y.getD t 0 := by
  by_cases h : t = i
  · subst h
    rw [if_pos rfl, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_set_self]
  · rw [if_neg h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_set_ne (Ne.symm h)]

theorem E_ext (x y : List ℕ) (hl : x.length = y.length) (h : ∀ t, x.getD t 0 = y.getD t 0) :
    x = y := by
  apply List.ext_getElem hl
  intro n h1 h2
  have := h n
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem removableCount_eq_card (bs : List (ℕ × ℕ)) (y : List ℕ) (hy : Valid bs y) :
    removableCount bs y = ((Finset.range bs.length).filter (fun i => Removable bs y i)).card := by
  induction bs generalizing y with
  | nil => simp [removableCount]
  | cons b bs ih =>
    obtain ⟨lo, hi⟩ := b
    cases y with
    | nil => simp [Valid] at hy
    | cons j xs =>
      have hxs : Valid bs xs := hy.2.2.2
      rw [removableCount, ih xs hxs, Finset.card_filter, Finset.card_filter, List.length_cons,
        Finset.sum_range_succ']
      have h0 : (if lo < j ∧ xs.headD 0 < j then 1 else 0) =
          (if Removable ((lo, hi) :: bs) (j :: xs) 0 then 1 else 0) := by
        cases xs <;> simp [Removable]
      have hs : ∀ i, (if Removable ((lo, hi) :: bs) (j :: xs) (i + 1) then 1 else 0) =
          (if Removable bs xs i then 1 else 0) := by
        intro i
        simp [Removable]
      simp only [hs, h0]
      omega

theorem E_edge_of_removable (bs : List (ℕ × ℕ)) (y : List ℕ) (hy : Valid bs y) (i : ℕ)
    (hi : i < bs.length) (hr : Removable bs y i) :
    Valid bs (y.set i (y.getD i 0 - 1)) ∧ IsHasseEdge bs (y.set i (y.getD i 0 - 1)) y := by
  obtain ⟨hyl, hyb, hyd⟩ := (E_valid_iff bs y).1 hy
  have hiy : i < y.length := by omega
  have hs := fun t => E_getD_set y i (y.getD i 0 - 1) t hiy
  obtain ⟨hr1, hr2⟩ := hr
  have hxv : Valid bs (y.set i (y.getD i 0 - 1)) := by
    rw [E_valid_iff]
    refine ⟨by simp [hyl], ?_, ?_⟩
    · intro t ht
      rw [hs t]
      have := hyb t ht
      split_ifs with h
      · subst h; omega
      · exact this
    · intro t
      rw [hs t, hs (t + 1)]
      have := hyd t
      split_ifs with h1 h2 h2 <;> subst_vars <;> omega
  refine ⟨hxv, ?_⟩
  unfold IsHasseEdge
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h' : (y.set i (y.getD i 0 - 1)).getD i 0 = y.getD i 0 := by rw [h]
    rw [hs i, if_pos rfl] at h'
    omega
  · intro t
    rw [hs t]
    split_ifs with h
    · subst h; omega
    · exact le_rfl
  · intro z hz hxz hzy
    rw [mem_intervalRows] at hz
    have hzl := valid_length hz
    by_cases hzi : z.getD i 0 = y.getD i 0
    · right
      apply E_ext _ _ (by omega)
      intro t
      by_cases ht : t = i
      · subst ht; exact hzi
      · have h1 := hxz t
        have h2 := hzy t
        rw [hs t, if_neg ht] at h1
        omega
    · left
      apply E_ext _ _ (by simp; omega)
      intro t
      have h1 := hxz t
      have h2 := hzy t
      rw [hs t] at h1 ⊢
      split_ifs at h1 ⊢ with ht
      · subst ht; omega
      · omega

theorem E_removable_of_edge (bs : List (ℕ × ℕ)) (y : List ℕ) (hy : Valid bs y) (x : List ℕ)
    (hx : Valid bs x) (he : IsHasseEdge bs x y) :
    ∃ i < bs.length, Removable bs y i ∧ y.set i (y.getD i 0 - 1) = x := by
  obtain ⟨hne, hle, hmin⟩ := he
  obtain ⟨hyl, hyb, hyd⟩ := (E_valid_iff bs y).1 hy
  obtain ⟨hxl, hxb, hxd⟩ := (E_valid_iff bs x).1 hx
  have hSne : ((Finset.range bs.length).filter (fun t => x.getD t 0 < y.getD t 0)).Nonempty := by
    by_contra hemp
    apply hne
    apply E_ext _ _ (by omega)
    intro t
    by_cases ht : t < bs.length
    · have := hle t
      by_contra hne'
      apply hemp
      exact ⟨t, by simp only [Finset.mem_filter, Finset.mem_range]; omega⟩
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  obtain ⟨i, hiS, hmax⟩ : ∃ i ∈ (Finset.range bs.length).filter (fun t => x.getD t 0 < y.getD t 0),
      ∀ t ∈ (Finset.range bs.length).filter (fun t => x.getD t 0 < y.getD t 0), t ≤ i :=
    ⟨_, Finset.max'_mem _ hSne, fun t ht => Finset.le_max' _ t ht⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hiS hmax
  have hnext : x.getD (i + 1) 0 = y.getD (i + 1) 0 := by
    have := hle (i + 1)
    by_contra hne'
    by_cases h : i + 1 < bs.length
    · have := hmax (i + 1) ⟨h, by omega⟩
      omega
    · rw [List.getD_eq_default _ _ (by omega : y.length ≤ i + 1)] at hne' this
      omega
  have hiy : i < y.length := by omega
  have hs := fun t => E_getD_set y i (y.getD i 0 - 1) t hiy
  have hxi := hxb i hiS.1
  have hxd' := hxd i
  have hr : Removable bs y i := ⟨by omega, by omega⟩
  refine ⟨i, hiS.1, hr, ?_⟩
  obtain ⟨hzv, hze⟩ := E_edge_of_removable bs y hy i hiS.1 hr
  have hxz : rowLE x (y.set i (y.getD i 0 - 1)) := by
    intro t
    rw [hs t]
    split_ifs with h
    · subst h; omega
    · exact hle t
  rcases hmin _ ((mem_intervalRows _ _).2 hzv) hxz hze.2.1 with h | h
  · exact h
  · exact absurd h hze.1

theorem E_card_edges (bs : List (ℕ × ℕ)) (y : List ℕ) (hy : Valid bs y)
    [DecidablePred (fun x => IsHasseEdge bs x y)] :
    ((intervalRows bs).filter (fun x => IsHasseEdge bs x y)).card =
      ((Finset.range bs.length).filter (fun i => Removable bs y i)).card := by
  symm
  have hyl := valid_length hy
  apply Finset.card_bij (fun i _ => y.set i (y.getD i 0 - 1))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨h1, h2⟩ := E_edge_of_removable bs y hy i hi.1 hi.2
    simp only [Finset.mem_filter, mem_intervalRows]
    exact ⟨h1, h2⟩
  · intro i hi j hj hij
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    by_contra hne
    have hiy : i < y.length := by omega
    have hjy : j < y.length := by omega
    have h' : (y.set i (y.getD i 0 - 1)).getD i 0 = (y.set j (y.getD j 0 - 1)).getD i 0 :=
      congrArg (fun l : List ℕ => l.getD i 0) hij
    rw [E_getD_set y i _ i hiy, E_getD_set y j _ i hjy, if_pos rfl, if_neg hne] at h'
    obtain ⟨hr1, hr2⟩ := hi.2
    omega
  · intro x hx
    simp only [Finset.mem_filter, mem_intervalRows] at hx
    obtain ⟨i, hi, hr, he⟩ := E_removable_of_edge bs y hy x hx.1 hx.2
    exact ⟨i, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hi, hr⟩, he⟩

theorem edgeCount_eq (bs : List (ℕ × ℕ)) :
    edgeCount bs = ∑ y ∈ intervalRows bs, removableCount bs y := by
  classical
  unfold edgeCount
  rw [Finset.card_filter, Finset.sum_product_right]
  apply Finset.sum_congr rfl
  intro y hy
  rw [mem_intervalRows] at hy
  rw [removableCount_eq_card bs y hy, ← E_card_edges bs y hy, Finset.card_filter]

-- B: column removal

theorem cr_headD_eq_getD (xs : List ℕ) : xs.headD 0 = xs.getD 0 0 := by
  cases xs <;> rfl

theorem cr_valid_iff_getD : ∀ (bs : List (ℕ × ℕ)) (x : List ℕ),
    Valid bs x ↔ x.length = bs.length ∧
      (∀ t < bs.length, (bs.getD t (0, 0)).1 ≤ x.getD t 0 ∧ x.getD t 0 ≤ (bs.getD t (0, 0)).2) ∧
      (∀ t, x.getD (t + 1) 0 ≤ x.getD t 0)
  | [], [] => by simp [Valid]
  | [], _ :: _ => ⟨fun h => h.elim, fun h => by simp at h⟩
  | (lo, hi) :: bs, [] => ⟨fun h => h.elim, fun h => by simp at h⟩
  | (lo, hi) :: bs, j :: xs => by
    change (lo ≤ j ∧ j ≤ hi ∧ xs.headD 0 ≤ j ∧ Valid bs xs) ↔ _
    rw [cr_valid_iff_getD bs xs, cr_headD_eq_getD]
    constructor
    · rintro ⟨h1, h2, h3, hl, hb, hd⟩
      refine ⟨by simp [hl], fun t ht => ?_, fun t => ?_⟩
      · cases t with
        | zero => simp [h1, h2]
        | succ t => simpa using hb t (by simpa using ht)
      · cases t with
        | zero => simpa using h3
        | succ t => simpa using hd t
    · rintro ⟨hl, hb, hd⟩
      have h0 := hb 0 (by simp)
      simp only [List.getD_cons_zero] at h0
      exact ⟨h0.1, h0.2, by simpa using hd 0, by simpa using hl,
        fun t ht => by simpa using hb (t + 1) (by simpa using ht),
        fun t => by simpa using hd (t + 1)⟩

theorem cr_young_getD {bs : List (ℕ × ℕ)} (hb : IsYoungInterval bs) :
    (∀ s t, s ≤ t → t < bs.length →
      (bs.getD t (0, 0)).1 ≤ (bs.getD s (0, 0)).1 ∧ (bs.getD t (0, 0)).2 ≤ (bs.getD s (0, 0)).2) ∧
    (∀ t < bs.length, (bs.getD t (0, 0)).1 ≤ (bs.getD t (0, 0)).2) := by
  obtain ⟨h1, h2, h3⟩ := hb
  rw [List.pairwise_iff_getElem] at h1 h2
  refine ⟨fun s t hst ht => ?_, fun t ht => ?_⟩
  · rw [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ (by omega)]
    rcases hst.lt_or_eq with h | h
    · have a := h1 s t (by simp; omega) (by simpa using ht) h
      have b := h2 s t (by simp; omega) (by simpa using ht) h
      simp only [List.getElem_map] at a b
      exact ⟨a, b⟩
    · subst h; exact ⟨le_rfl, le_rfl⟩
  · rw [List.getD_eq_getElem _ _ ht]
    exact h3 _ (List.getElem_mem ht)

theorem cr_young_of_getD {bs : List (ℕ × ℕ)}
    (h1 : ∀ s t, s < t → t < bs.length →
      (bs.getD t (0, 0)).1 ≤ (bs.getD s (0, 0)).1 ∧ (bs.getD t (0, 0)).2 ≤ (bs.getD s (0, 0)).2)
    (h2 : ∀ t < bs.length, (bs.getD t (0, 0)).1 ≤ (bs.getD t (0, 0)).2) :
    IsYoungInterval bs := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro s t hs ht hst
    simp only [List.length_map] at hs ht
    have := (h1 s t hst ht).1
    rw [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ hs] at this
    simpa using this
  · rw [List.pairwise_iff_getElem]
    intro s t hs ht hst
    simp only [List.length_map] at hs ht
    have := (h1 s t hst ht).2
    rw [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ hs] at this
    simpa using this
  · intro b hb
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hb
    have := h2 t ht
    rwa [List.getD_eq_getElem _ _ ht] at this

theorem cr_shiftBounds_length (bs : List (ℕ × ℕ)) (i : ℕ) :
    (shiftBounds bs i).length = bs.length := by
  simp [shiftBounds]

theorem cr_shiftBounds_getD (bs : List (ℕ × ℕ)) (i t : ℕ) (ht : t < bs.length) :
    (shiftBounds bs i).getD t (0, 0) = shiftBound (bs.getD i (0, 0)) i t (bs.getD t (0, 0)) := by
  rw [List.getD_eq_getElem _ _ (by rwa [cr_shiftBounds_length])]
  simp only [shiftBounds, List.getElem_ofFn]

theorem shiftBounds_young (bs : List (ℕ × ℕ)) (hb : IsYoungInterval bs) (i : ℕ)
    (hi : i < bs.length) (hlt : (bs.getD i (0, 0)).1 < (bs.getD i (0, 0)).2) :
    IsYoungInterval (shiftBounds bs i) := by
  obtain ⟨hm, hlh⟩ := cr_young_getD hb
  apply cr_young_of_getD
  · intro s t hst ht
    rw [cr_shiftBounds_length] at ht
    rw [cr_shiftBounds_getD _ _ _ ht, cr_shiftBounds_getD _ _ _ (by omega)]
    have a1 := hm s t hst.le ht
    have a2 := hlh t ht
    have a3 := hlh s (by omega)
    unfold shiftBound
    rcases le_or_gt t i with hti | hti
    · have : s ≤ i := by omega
      simp only [if_pos hti, if_pos this]
      omega
    · rcases le_or_gt s i with hsi | hsi
      · have a4 := hm s i hsi hi
        have a5 := hm i t hti.le ht
        simp only [if_neg (not_le.2 hti), if_pos hsi]
        omega
      · have a5 := hm i t hti.le ht
        simp only [if_neg (not_le.2 hti), if_neg (not_le.2 hsi)]
        omega
  · intro t ht
    rw [cr_shiftBounds_length] at ht
    rw [cr_shiftBounds_getD _ _ _ ht]
    unfold shiftBound
    have a2 := hlh t ht
    rcases le_or_gt t i with hti | hti
    · have a4 := hm t i hti hi
      simp only [if_pos hti]
      omega
    · have a5 := hm i t hti.le ht
      simp only [if_neg (not_le.2 hti)]
      omega

def cr_down (i : ℕ) (y : List ℕ) : List ℕ := y.mapIdx (fun t v => if t ≤ i then v - 1 else v)

def cr_up (i : ℕ) (y : List ℕ) : List ℕ := y.mapIdx (fun t v => if t ≤ i then v + 1 else v)

theorem cr_down_length (i : ℕ) (y : List ℕ) : (cr_down i y).length = y.length := by
  simp [cr_down]

theorem cr_up_length (i : ℕ) (y : List ℕ) : (cr_up i y).length = y.length := by
  simp [cr_up]

theorem cr_down_getD (i : ℕ) (y : List ℕ) (t : ℕ) :
    (cr_down i y).getD t 0 = if t ≤ i then y.getD t 0 - 1 else y.getD t 0 := by
  by_cases ht : t < y.length
  · rw [List.getD_eq_getElem _ _ (by rwa [cr_down_length]), List.getD_eq_getElem _ _ ht]
    simp only [cr_down, List.getElem_mapIdx]
  · rw [List.getD_eq_default _ _ (by rw [cr_down_length]; omega),
      List.getD_eq_default _ _ (by omega)]
    split_ifs <;> rfl

theorem cr_up_getD (i : ℕ) (y : List ℕ) (t : ℕ) (ht : t < y.length) :
    (cr_up i y).getD t 0 = if t ≤ i then y.getD t 0 + 1 else y.getD t 0 := by
  rw [List.getD_eq_getElem _ _ (by rwa [cr_up_length]), List.getD_eq_getElem _ _ ht]
  simp only [cr_up, List.getElem_mapIdx]

theorem cr_up_getD_ge (i : ℕ) (y : List ℕ) (t : ℕ) (ht : y.length ≤ t) :
    (cr_up i y).getD t 0 = 0 :=
  List.getD_eq_default _ _ (by rw [cr_up_length]; exact ht)

theorem cr_ext {x y : List ℕ} (hl : x.length = y.length)
    (h : ∀ t < x.length, x.getD t 0 = y.getD t 0) : x = y := by
  apply List.ext_getElem hl
  intro n h1 h2
  have := h n h1
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem cr_anti {x : List ℕ} (h : ∀ t, x.getD (t + 1) 0 ≤ x.getD t 0) {s t : ℕ} (hst : s ≤ t) :
    x.getD t 0 ≤ x.getD s 0 :=
  antitone_nat_of_succ_le (f := fun t => x.getD t 0) h hst

theorem card_removable_eq (bs : List (ℕ × ℕ)) (hb : IsYoungInterval bs) (i : ℕ)
    (hi : i < bs.length) (hlt : (bs.getD i (0, 0)).1 < (bs.getD i (0, 0)).2) :
    ((intervalRows bs).filter (fun y => Removable bs y i)).card =
      (intervalRows (shiftBounds bs i)).card := by
  obtain ⟨hm, hlh⟩ := cr_young_getD hb
  have hSl := cr_shiftBounds_length bs i
  apply Finset.card_nbij' (cr_down i) (cr_up i)
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, mem_intervalRows] at hy ⊢
    simp only [Removable] at hy
    obtain ⟨hv, hr1, hr2⟩ := hy
    rw [cr_valid_iff_getD] at hv ⊢
    obtain ⟨hl, hbd, hd⟩ := hv
    refine ⟨by rw [cr_down_length, hSl, hl], fun t ht => ?_, fun t => ?_⟩
    · rw [hSl] at ht
      rw [cr_shiftBounds_getD _ _ _ ht, cr_down_getD]
      unfold shiftBound
      have b1 := hbd t ht
      rcases le_or_gt t i with hti | hti
      · have := cr_anti hd hti
        simp only [if_pos hti]
        omega
      · have := cr_anti hd (show i + 1 ≤ t by omega)
        have := hbd i hi
        simp only [if_neg (not_le.2 hti)]
        omega
    · rw [cr_down_getD, cr_down_getD]
      have := hd t
      rcases lt_trichotomy t i with h | h | h
      · simp only [if_pos h.le, if_pos (show t + 1 ≤ i by omega)]
        omega
      · subst h
        simp only [if_pos le_rfl, if_neg (show ¬ t + 1 ≤ t by omega)]
        omega
      · simp only [if_neg (show ¬ t ≤ i by omega), if_neg (show ¬ t + 1 ≤ i by omega)]
        omega
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, mem_intervalRows] at hy ⊢
    simp only [Removable]
    rw [cr_valid_iff_getD] at hy ⊢
    obtain ⟨hl, hbd, hd⟩ := hy
    rw [hSl] at hl hbd
    have key : ∀ t < bs.length,
        (shiftBound (bs.getD i (0, 0)) i t (bs.getD t (0, 0))).1 ≤ y.getD t 0 ∧
          y.getD t 0 ≤ (shiftBound (bs.getD i (0, 0)) i t (bs.getD t (0, 0))).2 := by
      intro t ht
      rw [← cr_shiftBounds_getD _ _ _ ht]
      exact hbd t ht
    refine ⟨⟨by rw [cr_up_length, hl], fun t ht => ?_, fun t => ?_⟩, ?_, ?_⟩
    · rw [cr_up_getD _ _ _ (by omega)]
      have k := key t ht
      unfold shiftBound at k
      have a2 := hlh t ht
      rcases le_or_gt t i with hti | hti
      · have a4 := hm t i hti hi
        simp only [if_pos hti] at k ⊢
        omega
      · simp only [if_neg (not_le.2 hti)] at k ⊢
        omega
    · by_cases h : t + 1 < y.length
      · rw [cr_up_getD _ _ _ h, cr_up_getD _ _ _ (by omega)]
        have := hd t
        rcases lt_trichotomy t i with h | h | h
        · simp only [if_pos h.le, if_pos (show t + 1 ≤ i by omega)]
          omega
        · subst h
          simp only [if_pos le_rfl, if_neg (show ¬ t + 1 ≤ t by omega)]
          omega
        · simp only [if_neg (show ¬ t ≤ i by omega), if_neg (show ¬ t + 1 ≤ i by omega)]
          omega
      · rw [cr_up_getD_ge _ _ _ (by omega)]
        exact Nat.zero_le _
    · rw [cr_up_getD _ _ _ (by omega)]
      have k := key i hi
      unfold shiftBound at k
      simp only [if_pos le_rfl] at k ⊢
      omega
    · rw [cr_up_getD i y i (by omega)]
      simp only [if_pos le_rfl]
      by_cases h : i + 1 < y.length
      · rw [cr_up_getD _ _ _ h]
        simp only [if_neg (show ¬ i + 1 ≤ i by omega)]
        have := hd i
        omega
      · rw [cr_up_getD_ge _ _ _ (by omega)]
        omega
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, mem_intervalRows] at hy
    simp only [Removable] at hy
    obtain ⟨hv, hr1, hr2⟩ := hy
    rw [cr_valid_iff_getD] at hv
    obtain ⟨hl, hbd, hd⟩ := hv
    apply cr_ext (by rw [cr_up_length, cr_down_length])
    intro t ht
    rw [cr_up_length, cr_down_length] at ht
    rw [cr_up_getD _ _ _ (by rwa [cr_down_length]), cr_down_getD]
    split_ifs with h
    · have := cr_anti hd h
      omega
    · rfl
  · intro y _
    apply cr_ext (by rw [cr_down_length, cr_up_length])
    intro t ht
    rw [cr_down_length, cr_up_length] at ht
    rw [cr_down_getD, cr_up_getD _ _ _ ht]
    split_ifs <;> omega

-- K: Kreweras determinant

/-- Laplace expansion for a lower Hessenberg matrix with unit superdiagonal. -/
theorem det_hessenberg (n : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (h0 : ∀ i j : Fin (n + 1), i.val + 1 < j.val → M i j = 0)
    (h1 : ∀ i j : Fin (n + 1), j.val = i.val + 1 → M i j = 1) :
    M.det = ∑ j : Fin (n + 1), (-1 : ℤ) ^ (n - j.val) * M (Fin.last n) j *
      (M.submatrix (Fin.castLE (by omega : j.val ≤ n + 1))
        (Fin.castLE (by omega : j.val ≤ n + 1))).det := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    set N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
      M.submatrix (Fin.last n).castSucc.succAbove Fin.castSucc with hN
    have hsa : ∀ i : Fin (n + 1), ((Fin.last n).castSucc.succAbove i).val =
        if i.val < n then i.val else n + 1 := by
      intro i
      split_ifs with h
      · rw [Fin.succAbove_of_castSucc_lt]
        · simp
        · simp [Fin.lt_def]; omega
      · rw [Fin.succAbove_of_le_castSucc]
        · simp; omega
        · simp [Fin.le_def]; omega
    have hN0 : ∀ i j : Fin (n + 1), i.val + 1 < j.val → N i j = 0 := by
      intro i j hij
      simp only [hN, Matrix.submatrix_apply]
      apply h0
      rw [hsa]; split_ifs <;> simp <;> omega
    have hN1 : ∀ i j : Fin (n + 1), j.val = i.val + 1 → N i j = 1 := by
      intro i j hij
      simp only [hN, Matrix.submatrix_apply]
      apply h1
      rw [hsa]; split_ifs <;> simp <;> omega
    have hL : M.det = -N.det + M (Fin.last (n + 1)) (Fin.last (n + 1)) *
        (M.submatrix Fin.castSucc Fin.castSucc).det := by
      rw [Matrix.det_succ_column M (Fin.last (n + 1)), Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc]
      have hz : ∀ i : Fin n, M i.castSucc.castSucc (Fin.last (n + 1)) = 0 := by
        intro i; apply h0; simp only [Fin.val_castSucc, Fin.val_last]; omega
      simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
      rw [h1 _ _ (by simp), Fin.succAbove_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [show (-1 : ℤ) ^ (n + (n + 1)) = -1 by
        rw [show n + (n + 1) = 2 * n + 1 by ring, pow_succ, pow_mul]; simp]
      rw [show (-1 : ℤ) ^ (n + 1 + (n + 1)) = 1 by
        rw [show n + 1 + (n + 1) = 2 * (n + 1) by ring, pow_mul]; simp]
      ring
    have hlast : ∀ j : Fin (n + 1), N (Fin.last n) j = M (Fin.last (n + 1)) j.castSucc := by
      intro j
      simp only [hN, Matrix.submatrix_apply]
      congr 1
      ext; rw [hsa]; simp
    have hsub : ∀ j : Fin (n + 1),
        (N.submatrix (Fin.castLE (by omega : j.val ≤ n + 1))
          (Fin.castLE (by omega : j.val ≤ n + 1))).det =
        (M.submatrix (Fin.castLE (by simp only [Fin.val_castSucc]; omega :
            j.castSucc.val ≤ n + 1 + 1))
          (Fin.castLE (by simp only [Fin.val_castSucc]; omega :
            j.castSucc.val ≤ n + 1 + 1))).det := by
      intro j
      congr 1
      ext a b
      simp only [hN, Matrix.submatrix_apply]
      congr 1
      ext; rw [hsa]; simp; omega
    rw [hL, ih N hN0 hN1, Fin.sum_univ_castSucc (n := n + 1)]
    congr 1
    · rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hlast, hsub]
      have hp : (-1 : ℤ) ^ (n + 1 - j.castSucc.val) = -(-1) ^ (n - j.val) := by
        simp only [Fin.val_castSucc]
        rw [show n + 1 - j.val = n - j.val + 1 by omega, pow_succ]; ring
      rw [hp]; ring
    · simp only [Fin.val_last, Nat.sub_self, pow_zero, one_mul]
      rfl

theorem kreweras_submatrix_det (bs : List (ℕ × ℕ)) (j : ℕ) (hj : j ≤ bs.length) :
    ((krewerasMatrix bs).submatrix (Fin.castLE hj) (Fin.castLE hj)).det =
      (krewerasMatrix (bs.take j)).det := by
  have hlen : (bs.take j).length = j := by simp only [List.length_take]; omega
  rw [← Matrix.det_submatrix_equiv_self (finCongr hlen).symm (krewerasMatrix (bs.take j))]
  congr 1
  ext a b
  simp [krewerasMatrix, List.getElem_take]

theorem kreweras_expand (bs : List (ℕ × ℕ)) (n : ℕ) (hn : bs.length = n + 1) :
    (krewerasMatrix bs).det = ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - j) *
      (((bs.getD n (0, 0)).2 + 1 - (bs.getD j (0, 0)).1).choose (n + 1 - j) : ℤ) *
      (krewerasMatrix (bs.take j)).det := by
  set e : Fin (n + 1) ≃ Fin bs.length := (finCongr hn).symm with he
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := (krewerasMatrix bs).submatrix e e with hM
  have hM0 : ∀ i j : Fin (n + 1), i.val + 1 < j.val → M i j = 0 := by
    intro i j hij
    simp only [hM, Matrix.submatrix_apply, krewerasMatrix]
    rw [if_neg (by simp only [he, finCongr_symm_apply, Fin.val_cast]; omega)]
  have hM1 : ∀ i j : Fin (n + 1), j.val = i.val + 1 → M i j = 1 := by
    intro i j hij
    simp only [hM, Matrix.submatrix_apply, krewerasMatrix]
    rw [if_pos (by simp only [he, finCongr_symm_apply, Fin.val_cast]; omega)]
    simp only [he, finCongr_symm_apply, Fin.val_cast]
    rw [show i.val + 1 - j.val = 0 by omega]
    simp
  rw [← Matrix.det_submatrix_equiv_self e (krewerasMatrix bs), ← hM, det_hessenberg n M hM0 hM1,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.val ≤ bs.length := by omega
  rw [← kreweras_submatrix_det bs j.val hj]
  congr 1
  · congr 1
    simp only [hM, Matrix.submatrix_apply, krewerasMatrix]
    rw [if_pos (by simp only [he, finCongr_symm_apply, Fin.val_cast, Fin.val_last]; omega)]
    simp only [he, finCongr_symm_apply, Fin.val_cast, Fin.val_last, List.get_eq_getElem]
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]

theorem young_take (bs : List (ℕ × ℕ)) (hb : IsYoungInterval bs) (j : ℕ) :
    IsYoungInterval (bs.take j) := by
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨?_, ?_, fun b hb' => h3 b (List.mem_of_mem_take hb')⟩
  · rw [List.map_take]; exact h1.sublist (List.take_sublist _ _)
  · rw [List.map_take]; exact h2.sublist (List.take_sublist _ _)

theorem k2_valid_append (cs : List (ℕ × ℕ)) (lo hi : ℕ) (w : List ℕ) (m : ℕ) :
    Valid (cs ++ [(lo, hi)]) (w ++ [m]) ↔
      Valid cs w ∧ lo ≤ m ∧ m ≤ hi ∧ m ≤ w.getLastD m := by
  induction cs generalizing w with
  | nil =>
    cases w with
    | nil => simp [Valid]
    | cons a w => simp [Valid]
  | cons c cs ih =>
    obtain ⟨clo, chi⟩ := c
    cases w with
    | nil =>
      rcases cs with _ | ⟨d, cs⟩
      · simp [Valid]
      · simp [Valid]
    | cons a w =>
      simp only [List.cons_append, Valid, ih]
      cases w with
      | nil => simp; tauto
      | cons b w => simp; tauto

theorem k2_take_succ (bs : List (ℕ × ℕ)) (j : ℕ) (hj : j < bs.length) :
    bs.take (j + 1) = bs.take j ++ [bs.getD j (0, 0)] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.getD_eq_getElem _ _ hj]
  rfl

theorem k2_valid_take_succ (bs : List (ℕ × ℕ)) (j : ℕ) (hj : j < bs.length) (w : List ℕ)
    (m : ℕ) :
    Valid (bs.take (j + 1)) (w ++ [m]) ↔
      Valid (bs.take j) w ∧ (bs.getD j (0, 0)).1 ≤ m ∧ m ≤ (bs.getD j (0, 0)).2 ∧
        m ≤ w.getLastD m := by
  rw [k2_take_succ bs j hj]
  exact k2_valid_append _ _ _ _ _

theorem k2_lo_succ_le (bs : List (ℕ × ℕ)) (hb : IsYoungInterval bs) (j : ℕ) :
    (bs.getD (j + 1) (0, 0)).1 ≤ (bs.getD j (0, 0)).1 := by
  by_cases h : j + 1 < bs.length
  · have h1 := List.pairwise_iff_getElem.mp hb.1 j (j + 1) (by simp; omega) (by simpa using h)
      (by omega)
    rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ (by omega)]
    simpa using h1
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

theorem k2_hi_le (bs : List (ℕ × ℕ)) (hb : IsYoungInterval bs) (i j : ℕ) (hij : i ≤ j)
    (hj : j < bs.length) :
    (bs.getD j (0, 0)).2 ≤ (bs.getD i (0, 0)).2 := by
  rcases Nat.eq_or_lt_of_le hij with h | h
  · subst h; exact le_refl _
  · have h1 := List.pairwise_iff_getElem.mp hb.2.1 i j (by simp; omega) (by simpa using hj) h
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)]
    simpa using h1

theorem k2_valid_nil (w : List ℕ) : Valid [] w ↔ w = [] := by
  cases w <;> simp [Valid]

theorem k2_concat (w : List ℕ) (h : w ≠ []) : ∃ u a, w = u ++ [a] := by
  rcases List.eq_nil_or_concat w with h' | ⟨u, a, h'⟩
  · exact absurd h' h
  · exact ⟨u, a, by simpa using h'⟩

/-- Pairs (weakly decreasing prefix of length `j`, set of tail values). -/
def k2X (bs : List (ℕ × ℕ)) (H n j : ℕ) : Finset (List ℕ × Finset ℕ) :=
  (intervalRows (bs.take j)) ×ˢ ((Finset.Icc (bs.getD j (0, 0)).1 H).powersetCard (n + 1 - j))

theorem k2_card_X (bs : List (ℕ × ℕ)) (H n j : ℕ) :
    (k2X bs H n j).card =
      (intervalRows (bs.take j)).card * (H + 1 - (bs.getD j (0, 0)).1).choose (n + 1 - j) := by
  rw [k2X, Finset.card_product, Finset.card_powersetCard, Nat.card_Icc]

theorem k2_bij (bs : List (ℕ × ℕ)) (hb : IsYoungInterval bs) (n : ℕ) (hn : bs.length = n + 1)
    (j : ℕ) (hj : j ≤ n) :
    ((k2X bs (bs.getD n (0, 0)).2 n (j + 1)).filter
        (fun p => p.1 ≠ [] ∧ ∀ x ∈ p.2, p.1.getLastD 0 < x)).card =
      ((k2X bs (bs.getD n (0, 0)).2 n j).filter
        (fun p => ¬ (p.1 ≠ [] ∧ ∀ x ∈ p.2, p.1.getLastD 0 < x))).card := by
  have hjl : j < bs.length := by omega
  have hHj : (bs.getD n (0, 0)).2 ≤ (bs.getD j (0, 0)).2 := k2_hi_le bs hb j n hj (by omega)
  have hlo := k2_lo_succ_le bs hb j
  apply Finset.card_bij (fun p _ => (p.1.dropLast, insert (p.1.getLastD 0) p.2))
  · rintro ⟨w', t'⟩ hp
    simp only [k2X, Finset.mem_filter, Finset.mem_product, mem_intervalRows,
      Finset.mem_powersetCard] at hp ⊢
    obtain ⟨⟨hw', ht'sub, ht'card⟩, hne, hlt⟩ := hp
    obtain ⟨w, m, rfl⟩ := k2_concat w' hne
    rw [k2_valid_take_succ bs j hjl] at hw'
    obtain ⟨hw, hm1, hm2, hm3⟩ := hw'
    simp only [List.dropLast_concat, List.getLastD_concat] at hlt ⊢
    have hmt : m ∉ t' := fun h => lt_irrefl _ (hlt m h)
    refine ⟨⟨hw, ?_, ?_⟩, ?_⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rw [Finset.mem_Icc]
      rcases hx with rfl | hx
      · refine ⟨hm1, ?_⟩
        by_cases ht : t' = ∅
        · subst ht
          simp only [Finset.card_empty] at ht'card
          have : j = n := by omega
          subst this
          exact hm2
        · obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr ht
          have h1 := hlt y hy
          have h2 := (Finset.mem_Icc.mp (ht'sub hy)).2
          omega
      · have h1 := hlt x hx
        have h2 := Finset.mem_Icc.mp (ht'sub hx)
        omega
    · rw [Finset.card_insert_of_notMem hmt, ht'card]
      omega
    · rintro ⟨hwne, hall⟩
      have h1 := hall m (Finset.mem_insert_self _ _)
      obtain ⟨u, a, rfl⟩ := k2_concat w hwne
      simp only [List.getLastD_concat] at hm3 h1
      omega
  · rintro ⟨w1, t1⟩ hp1 ⟨w2, t2⟩ hp2 heq
    simp only [k2X, Finset.mem_filter, Finset.mem_product, mem_intervalRows,
      Finset.mem_powersetCard] at hp1 hp2
    obtain ⟨_, hne1, hlt1⟩ := hp1
    obtain ⟨_, hne2, hlt2⟩ := hp2
    obtain ⟨u1, a1, rfl⟩ := k2_concat w1 hne1
    obtain ⟨u2, a2, rfl⟩ := k2_concat w2 hne2
    simp only [List.dropLast_concat, List.getLastD_concat, Prod.mk.injEq] at heq hlt1 hlt2 ⊢
    obtain ⟨hd, hi⟩ := heq
    have hm : a1 = a2 := by
      have h1 : a1 ∈ insert a2 t2 := hi ▸ Finset.mem_insert_self _ _
      have h2 : a2 ∈ insert a1 t1 := hi ▸ Finset.mem_insert_self _ _
      rw [Finset.mem_insert] at h1 h2
      rcases h1 with h1 | h1
      · exact h1
      rcases h2 with h2 | h2
      · exact h2.symm
      have := hlt2 _ h1
      have := hlt1 _ h2
      omega
    subst hd hm
    refine ⟨rfl, ?_⟩
    have h1t : a1 ∉ t1 := fun h => lt_irrefl _ (hlt1 a1 h)
    have h2t : a1 ∉ t2 := fun h => lt_irrefl _ (hlt2 a1 h)
    rw [← Finset.erase_insert h1t, ← Finset.erase_insert h2t, hi]
  · rintro ⟨w, t⟩ hp
    simp only [k2X, Finset.mem_filter, Finset.mem_product, mem_intervalRows,
      Finset.mem_powersetCard] at hp
    obtain ⟨⟨hw, htsub, htcard⟩, hnot⟩ := hp
    have htne : t.Nonempty := by
      rw [← Finset.card_pos, htcard]
      omega
    have hmt : t.min' htne ∈ t := Finset.min'_mem t htne
    have hmle : ∀ x ∈ t, t.min' htne ≤ x := fun x hx => Finset.min'_le t x hx
    have hmI := Finset.mem_Icc.mp (htsub hmt)
    refine ⟨(w ++ [t.min' htne], t.erase (t.min' htne)), ?_, ?_⟩
    · simp only [k2X, Finset.mem_filter, Finset.mem_product, mem_intervalRows,
        Finset.mem_powersetCard]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [k2_valid_take_succ bs j hjl]
        refine ⟨hw, hmI.1, le_trans hmI.2 hHj, ?_⟩
        by_cases hw0 : w = []
        · subst hw0
          simp
        · obtain ⟨x, hx, hxle⟩ : ∃ x ∈ t, x ≤ w.getLastD 0 := by
            by_contra hcon
            exact hnot ⟨hw0, fun x hx => lt_of_not_ge (fun hle => hcon ⟨x, hx, hle⟩)⟩
          obtain ⟨u, a, rfl⟩ := k2_concat w hw0
          simp only [List.getLastD_concat] at hxle ⊢
          exact le_trans (hmle x hx) hxle
      · intro x hx
        have hx' := Finset.mem_erase.mp hx
        have h1 := hmle x hx'.2
        have h2 := Finset.mem_Icc.mp (htsub hx'.2)
        rw [Finset.mem_Icc]
        omega
      · rw [Finset.card_erase_of_mem hmt, htcard]
        omega
      · simp
      · intro x hx
        simp only [List.getLastD_concat]
        have hx' := Finset.mem_erase.mp hx
        exact lt_of_le_of_ne (hmle x hx'.2) (Ne.symm hx'.1)
    · simp only [List.dropLast_concat, List.getLastD_concat, Finset.insert_erase hmt]

theorem k2_telescope (r : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - j) * (r j + r (j + 1)) =
      r (n + 1) + (-1) ^ n * r 0 := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + 1 - j) * (r j + r (j + 1)) =
        - ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - j) * (r j + r (j + 1)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]
      ring
    rw [h, ih]
    simp
    ring

theorem k2_r0 (bs : List (ℕ × ℕ)) (H n : ℕ) :
    ((k2X bs H n 0).filter (fun p => p.1 ≠ [] ∧ ∀ x ∈ p.2, p.1.getLastD 0 < x)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨w, t⟩ hp
  simp only [k2X, Finset.mem_product, mem_intervalRows, List.take_zero, k2_valid_nil] at hp
  simp [hp.1]

theorem k2_rlast (bs : List (ℕ × ℕ)) (H n : ℕ) (hn : bs.length = n + 1) :
    ((k2X bs H n (n + 1)).filter (fun p => p.1 ≠ [] ∧ ∀ x ∈ p.2, p.1.getLastD 0 < x)).card =
      (intervalRows bs).card := by
  have h : (k2X bs H n (n + 1)).filter (fun p => p.1 ≠ [] ∧ ∀ x ∈ p.2, p.1.getLastD 0 < x) =
      (intervalRows bs) ×ˢ {∅} := by
    ext ⟨w, t⟩
    simp only [k2X, Finset.mem_filter, Finset.mem_product, Nat.sub_self,
      Finset.powersetCard_zero, Finset.mem_singleton, List.take_of_length_le (le_of_eq hn)]
    constructor
    · rintro ⟨h1, _⟩
      exact h1
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, h2⟩, ?_, ?_⟩
      · intro h3
        have := valid_length ((mem_intervalRows _ _).mp h1)
        rw [h3] at this
        simp at this
        omega
      · subst h2
        simp
  rw [h, Finset.card_product, Finset.card_singleton, mul_one]

/-- Combinatorial recursion for the number of partitions in an interval (last row). -/
theorem card_recursion (bs : List (ℕ × ℕ)) (hb : IsYoungInterval bs) (n : ℕ)
    (hn : bs.length = n + 1) :
    ((intervalRows bs).card : ℤ) =
      ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - j) *
        (((bs.getD n (0, 0)).2 + 1 - (bs.getD j (0, 0)).1).choose (n + 1 - j) : ℤ) *
        ((intervalRows (bs.take j)).card : ℤ) := by
  have key : ∀ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - j) *
        (((bs.getD n (0, 0)).2 + 1 - (bs.getD j (0, 0)).1).choose (n + 1 - j) : ℤ) *
        ((intervalRows (bs.take j)).card : ℤ) =
      (-1 : ℤ) ^ (n - j) *
        ((((k2X bs (bs.getD n (0, 0)).2 n j).filter
          (fun p => p.1 ≠ [] ∧ ∀ x ∈ p.2, p.1.getLastD 0 < x)).card : ℤ) +
         (((k2X bs (bs.getD n (0, 0)).2 n (j + 1)).filter
          (fun p => p.1 ≠ [] ∧ ∀ x ∈ p.2, p.1.getLastD 0 < x)).card : ℤ)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [mul_assoc]
    congr 1
    rw [k2_bij bs hb n hn j (by omega), ← Nat.cast_mul, mul_comm, ← k2_card_X, ← Nat.cast_add,
      Finset.card_filter_add_card_filter_not]
  rw [Finset.sum_congr rfl key,
    k2_telescope (fun j => ((((k2X bs (bs.getD n (0, 0)).2 n j).filter
      (fun p => p.1 ≠ [] ∧ ∀ x ∈ p.2, p.1.getLastD 0 < x)).card : ℤ))) n]
  simp only [k2_r0, k2_rlast bs _ n hn]
  simp

theorem kreweras_aux (L : ℕ) : ∀ (bs : List (ℕ × ℕ)), IsYoungInterval bs → bs.length = L →
    (krewerasMatrix bs).det = ((intervalRows bs).card : ℤ) := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro bs hb h
    rcases L with _ | n
    · have h0 : bs = [] := List.eq_nil_of_length_eq_zero h
      subst h0
      have hI : intervalRows [] = {[]} := by
        ext x; rw [mem_intervalRows, valid_nil_left]; simp
      have : IsEmpty (Fin ([] : List (ℕ × ℕ)).length) := by
        rw [List.length_nil]; infer_instance
      rw [hI, Matrix.det_isEmpty]
      simp
    · rw [kreweras_expand bs n h, card_recursion bs hb n h]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < n + 1 := Finset.mem_range.1 hj
      rw [ih j hj' (bs.take j) (young_take bs hb j) (by simp [h]; omega)]

theorem kreweras (bs : List (ℕ × ℕ)) (hb : IsYoungInterval bs) :
    (krewerasMatrix bs).det = ((intervalRows bs).card : ℤ) :=
  kreweras_aux bs.length bs hb rfl

-- Assembly

theorem valid_getD_le : ∀ (bs : List (ℕ × ℕ)) (x : List ℕ), Valid bs x →
    ∀ i, x.getD i 0 ≤ (bs.getD i (0, 0)).2
  | [], x, h, i => by rw [(valid_nil_left x).1 h]; simp
  | (lo, hi) :: bs, x, h, i => by
      obtain ⟨j, xs, rfl, -, h2, -, h4⟩ := (valid_cons_left lo hi bs x).1 h
      cases i with
      | zero => simpa using h2
      | succ i => simpa using valid_getD_le bs xs h4 i

theorem final : ∀ bs : List (ℕ × ℕ), IsYoungInterval bs →
    (edgeCount bs = ∑ j ∈ heights bs, (rowDP bs j).2) ∧
    (edgeCount bs : ℤ) =
      ∑ i ∈ (Finset.range bs.length).filter
        (fun i => (bs.getD i (0, 0)).1 < (bs.getD i (0, 0)).2),
        (krewerasMatrix (shiftBounds bs i)).det := by
  intro bs hb
  refine ⟨by rw [edgeCount_eq, sum_rowDP], ?_⟩
  rw [edgeCount_eq]
  have h1 : ∑ y ∈ intervalRows bs, removableCount bs y =
      ∑ y ∈ intervalRows bs, ((Finset.range bs.length).filter (fun i => Removable bs y i)).card :=
    Finset.sum_congr rfl fun y hy => removableCount_eq_card bs y ((mem_intervalRows bs y).1 hy)
  have h2 : ∑ y ∈ intervalRows bs, ((Finset.range bs.length).filter (fun i => Removable bs y i)).card =
      ∑ i ∈ Finset.range bs.length, ((intervalRows bs).filter (fun y => Removable bs y i)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [h1, h2, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < bs.length := Finset.mem_range.1 hi
  split_ifs with hlt
  · rw [card_removable_eq bs hb i hi' hlt, kreweras _ (shiftBounds_young bs hb i hi' hlt)]
  · have : (intervalRows bs).filter (fun y => Removable bs y i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro y hy hr
      have := valid_getD_le bs y ((mem_intervalRows bs y).1 hy) i
      exact hlt (lt_of_lt_of_le hr.1 this)
    simp [this]

end OMA.P_mo_324546

theorem OMA.solution : type_of% @OMA.S_mo_324546.main := by
  intro bs hb
  exact OMA.P_mo_324546.final bs hb
