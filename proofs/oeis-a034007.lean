import OMAStatements.S_oeis_a034007

namespace OMA.P_oeis_a034007

open OMA.S_oeis_a034007

/-- Indicator for whether `l` has `k` consecutive entries equal to `m` starting at `i`. -/
def isBlock (m k : ℕ) (l : List ℕ) (i : ℕ) : Bool :=
  (List.range k).all fun t => decide (i + t < l.length ∧ l.getD (i + t) 0 = m)

/-- Number of contiguous `k`-blocks of `m`'s in `l`. -/
def blockCount (m k : ℕ) (l : List ℕ) : ℕ :=
  (List.range l.length).countP (isBlock m k l)

/-- Total number of contiguous `r`-blocks of `m`'s across all compositions of `n`. -/
def totalBlocks (n m r : ℕ) : ℕ :=
  ∑ c : Composition n, blockCount m r c.blocks

/-- Total number of `1`'s across all compositions of `n`. -/
def compCount1 (n : ℕ) : ℕ :=
  ∑ c : Composition n, c.blocks.count 1

lemma isBlock_iff {m k : ℕ} {l : List ℕ} {i : ℕ} :
    isBlock m k l i = true ↔ ∀ t < k, i + t < l.length ∧ l.getD (i + t) 0 = m := by
  simp [isBlock, List.all_eq_true]

lemma isBlock_succ_right {m k : ℕ} {l : List ℕ} {i : ℕ} :
    isBlock m (k + 1) l i =
      (isBlock m k l i && decide (i + k < l.length ∧ l.getD (i + k) 0 = m)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, isBlock_iff, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun t ht => h t (Nat.lt_succ_of_lt ht), h k (Nat.lt_succ_self k)⟩
  · rintro ⟨h1, h2⟩ t ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · exact h1 t ht
    · exact h2

lemma isBlock_succ_left {m k : ℕ} {l : List ℕ} {j : ℕ} (hj : j + 1 < l.length) :
    isBlock m (k + 1) l j =
      (decide (l.getD j 0 = m) && isBlock m k l (j + 1)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, isBlock_iff, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨(h 0 (Nat.zero_lt_succ k)).2, fun t ht => ?_⟩
    have h' := h (t + 1) (Nat.succ_lt_succ ht)
    rwa [Nat.add_assoc, Nat.add_comm 1 t]
  · rintro ⟨h0, h1⟩ t ht
    cases t with
    | zero => exact ⟨Nat.lt_trans (Nat.lt_succ_self j) hj, h0⟩
    | succ s =>
      have h' := h1 s (Nat.lt_of_succ_lt_succ ht)
      rwa [Nat.add_assoc, Nat.add_comm 1 s] at h'

lemma isBlock_ge_two_last {m r : ℕ} (hr : 1 ≤ r) {l : List ℕ} (hl : 0 < l.length) :
    isBlock m (r + 1) l (l.length - 1) = false := by
  by_contra h
  have hb : isBlock m (r + 1) l (l.length - 1) = true := by
    cases h' : isBlock m (r + 1) l (l.length - 1) <;> simp_all
  have h1 := (isBlock_iff.mp hb) 1 (Nat.succ_lt_succ hr)
  omega

lemma countP_range_eq_sum (n : ℕ) (p : ℕ → Bool) :
    (List.range n).countP p = ∑ i ∈ Finset.range n, if p i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, Finset.sum_range_succ]
    simp [List.countP_singleton]

lemma blockCount_succ_left {m r : ℕ} (hr : 1 ≤ r) (l : List ℕ) :
    blockCount m (r + 1) l =
      ∑ i ∈ Finset.range l.length,
        if decide (1 ≤ i ∧ l.getD (i - 1) 0 = m) && isBlock m r l i then 1 else 0 := by
  unfold blockCount
  rw [countP_range_eq_sum]
  cases hn : l.length with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hlast : isBlock m (r + 1) l n = false := by
      simpa [hn] using isBlock_ge_two_last (m := m) hr (by omega : 0 < l.length)
    simp only [hlast, Bool.false_eq_true, ↓reduceIte, add_zero]
    simp only [show ¬ (1 ≤ 0) by omega, false_and, decide_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j + 1 < l.length := by
      rw [Finset.mem_range] at hj
      omega
    rw [isBlock_succ_left hj']
    simp

lemma runCount_eq_sum {m k : ℕ} (hk : 1 ≤ k) (l : List ℕ) :
    runCount m k l =
      ∑ i ∈ Finset.range l.length,
        if isBlock m k l i &&
            !decide (1 ≤ i ∧ l.getD (i - 1) 0 = m) &&
            !decide (i + k < l.length ∧ l.getD (i + k) 0 = m)
        then 1 else 0 := by
  unfold runCount
  rw [countP_range_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hA : isBlock m k l i = true
  · have hbound : i + k ≤ l.length := by
      have h' := (isBlock_iff.mp hA) (k - 1) (by omega)
      omega
    have hL : (i == 0 || l.getD (i - 1) 0 != m) = !decide (1 ≤ i ∧ l.getD (i - 1) 0 = m) := by
      apply Bool.eq_iff_iff.mpr
      cases i <;> simp [bne]
    have hR :
        (i + k == l.length || l.getD (i + k) 0 != m) =
          !decide (i + k < l.length ∧ l.getD (i + k) 0 = m) := by
      apply Bool.eq_iff_iff.mpr
      by_cases heq : i + k = l.length
      · simp [heq]
      · have hlt : i + k < l.length := lt_of_le_of_ne hbound heq
        simp [heq, hlt, bne]
    change (if isBlock m k l i && (i == 0 || l.getD (i - 1) 0 != m) &&
        (i + k == l.length || l.getD (i + k) 0 != m) then 1 else 0) = _
    rw [hA, hL, hR]
  · have hAf : isBlock m k l i = false := by
      cases h' : isBlock m k l i <;> simp_all
    change (if isBlock m k l i && (i == 0 || l.getD (i - 1) 0 != m) &&
        (i + k == l.length || l.getD (i + k) 0 != m) then 1 else 0) = _
    simp [hAf]

lemma runCount_add_two_mul_blockCount {m k : ℕ} (hk : 1 ≤ k) (l : List ℕ) :
    runCount m k l + 2 * blockCount m (k + 1) l =
      blockCount m k l + blockCount m (k + 2) l := by
  rw [runCount_eq_sum hk]
  have h1 :
      blockCount m (k + 1) l =
        ∑ i ∈ Finset.range l.length,
          if isBlock m k l i && decide (i + k < l.length ∧ l.getD (i + k) 0 = m)
          then 1 else 0 := by
    unfold blockCount
    rw [countP_range_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [isBlock_succ_right]
  have h2 := blockCount_succ_left (m := m) hk l
  have h3 :
      blockCount m (k + 2) l =
        ∑ i ∈ Finset.range l.length,
          if isBlock m k l i &&
              decide (1 ≤ i ∧ l.getD (i - 1) 0 = m) &&
              decide (i + k < l.length ∧ l.getD (i + k) 0 = m)
          then 1 else 0 := by
    rw [blockCount_succ_left (m := m) (by omega : 1 ≤ k + 1) l]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [isBlock_succ_right]
    simp [Bool.and_comm, Bool.and_left_comm, Bool.and_assoc]
  have h0 :
      blockCount m k l =
        ∑ i ∈ Finset.range l.length, if isBlock m k l i then 1 else 0 := by
    unfold blockCount
    rw [countP_range_eq_sum]
  rw [two_mul]
  conv_lhs =>
    arg 2
    arg 1
    rw [h1]
  conv_lhs =>
    arg 2
    arg 2
    rw [h2]
  rw [h0, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases isBlock m k l i <;>
    cases decide (1 ≤ i ∧ l.getD (i - 1) 0 = m) <;>
    cases decide (i + k < l.length ∧ l.getD (i + k) 0 = m) <;>
    simp

lemma R_add_two_mul_totalBlocks (n m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    R n m k + 2 * totalBlocks n m (k + 1) =
      totalBlocks n m k + totalBlocks n m (k + 2) := by
  unfold R totalBlocks
  have h2 :
      2 * ∑ c : Composition n, blockCount m (k + 1) c.blocks =
        ∑ c : Composition n, 2 * blockCount m (k + 1) c.blocks := by
    rw [Finset.mul_sum]
  calc
    ∑ c : Composition n, runCount m k c.blocks +
        2 * ∑ c : Composition n, blockCount m (k + 1) c.blocks
      = ∑ c : Composition n, (runCount m k c.blocks + 2 * blockCount m (k + 1) c.blocks) := by
        rw [h2, ← Finset.sum_add_distrib]
    _ = ∑ c : Composition n, (blockCount m k c.blocks + blockCount m (k + 2) c.blocks) := by
        refine Finset.sum_congr rfl fun c _ => runCount_add_two_mul_blockCount hk c.blocks
    _ = ∑ c : Composition n, blockCount m k c.blocks +
        ∑ c : Composition n, blockCount m (k + 2) c.blocks := by
        rw [Finset.sum_add_distrib]

lemma drop_take_eq_replicate {m r : ℕ} {l : List ℕ} {i : ℕ} (hi : isBlock m r l i = true) :
    (l.drop i).take r = List.replicate r m := by
  have hb := isBlock_iff.mp hi
  have hlen : ((l.drop i).take r).length = r := by
    cases r with
    | zero => simp
    | succ s =>
      have hlt := (hb s (Nat.lt_succ_self s)).1
      simp only [List.length_take, List.length_drop]
      omega
  refine List.eq_replicate_iff.mpr ⟨hlen, fun a ha => ?_⟩
  rcases List.mem_iff_getElem.mp ha with ⟨t, ht, rfl⟩
  have htr : t < r := hlen ▸ ht
  have hget := hb t htr
  simp only [List.getElem_take, List.getElem_drop]
  have hgetD : l.getD (i + t) 0 = l[i + t]'(hget.1) := by
    simp [List.getD_eq_getElem?_getD, hget.1]
  rw [← hgetD, hget.2]

lemma list_split_of_isBlock {m r : ℕ} {l : List ℕ} {i : ℕ} (hi : isBlock m r l i = true) :
    l = l.take i ++ List.replicate r m ++ l.drop (i + r) := by
  conv_lhs =>
    rw [← List.take_append_drop i l, ← List.take_append_drop r (l.drop i), List.drop_drop]
  rw [drop_take_eq_replicate hi, List.append_assoc]

lemma list_split_of_getD {x : ℕ} {l : List ℕ} {p : ℕ} (hp_lt : p < l.length)
    (hp : l.getD p 0 = x) :
    l = l.take p ++ [x] ++ l.drop (p + 1) := by
  have hx : l[p]'hp_lt = x := by
    simpa [List.getD_eq_getElem?_getD, hp_lt] using hp
  have h1 : (l.drop p).take 1 = [x] := by
    rw [← List.getElem_cons_drop hp_lt, List.take_succ_cons, List.take_zero, hx]
  conv_lhs =>
    rw [← List.take_append_drop p l, ← List.take_append_drop 1 (l.drop p), List.drop_drop]
  rw [h1, List.append_assoc]

lemma blockCount_eq_zero_of_lt {n m r : ℕ} (hlt : n < m * r)
    (c : Composition n) : blockCount m r c.blocks = 0 := by
  unfold blockCount
  rw [List.countP_eq_zero]
  intro i _ hbi
  have hsplit := list_split_of_isBlock hbi
  have hsum := c.blocks_sum
  rw [hsplit] at hsum
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul] at hsum
  have hmul : r * m = m * r := Nat.mul_comm r m
  omega

lemma countP_range_eq_card_fin (n : ℕ) (p : ℕ → Bool) :
    (List.range n).countP p = Fintype.card { i : Fin n // p i = true } := by
  rw [countP_range_eq_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun i => if p i then 1 else 0)]
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]

lemma count_eq_countP_range (x : ℕ) (l : List ℕ) :
    l.count x = (List.range l.length).countP (fun p => decide (l.getD p 0 = x)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.count_cons, List.length_cons, List.range_succ_eq_map, List.countP_cons,
      List.countP_map]
    have hsub :
        (List.range t.length).countP
            ((fun p => decide ((a :: t).getD p 0 = x)) ∘ Nat.succ) =
          (List.range t.length).countP (fun p => decide (t.getD p 0 = x)) := by
      refine List.countP_congr fun p _ => ?_
      simp [Function.comp]
    rw [hsub, ← ih]
    by_cases h : a = x
    · simp [h]
    · simp [h]

lemma sigma_fin_ext {α : Type*} {len : α → ℕ} {P : α → ℕ → Prop}
    {a₁ a₂ : α} (ha : a₁ = a₂) {i₁ : Fin (len a₁)} {i₂ : Fin (len a₂)}
    (hi : (i₁ : ℕ) = (i₂ : ℕ)) {h₁ : P a₁ i₁} {h₂ : P a₂ i₂} :
    (⟨a₁, ⟨i₁, h₁⟩⟩ : Σ a, { i : Fin (len a) // P a i }) = ⟨a₂, ⟨i₂, h₂⟩⟩ := by
  subst ha
  congr 1
  ext
  exact hi

lemma totalBlocks_eq_a045623 {n m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hle : m * r ≤ n) :
    totalBlocks n m r = a045623 (n - m * r) := by
  unfold totalBlocks a045623
  have h1 :
      ∑ c : Composition n, blockCount m r c.blocks =
        Fintype.card
          (Σ c : Composition n, { i : Fin c.blocks.length // isBlock m r c.blocks i = true }) := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun c _ => countP_range_eq_card_fin _ _
  have h2 :
      ∑ c : Composition (n - m * r + 1), c.blocks.count 1 =
        Fintype.card
          (Σ c : Composition (n - m * r + 1),
            { p : Fin c.blocks.length // c.blocks.getD p 0 = 1 }) := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [count_eq_countP_range, countP_range_eq_card_fin]
    simp
  rw [h1, h2]
  let fwd :
      (Σ c : Composition n, { i : Fin c.blocks.length // isBlock m r c.blocks i = true }) →
      (Σ c : Composition (n - m * r + 1), { p : Fin c.blocks.length // c.blocks.getD p 0 = 1 }) :=
    fun ⟨c, ⟨i, hi⟩⟩ =>
      let pre := c.blocks.take i
      let suf := c.blocks.drop (i + r)
      let blocks' : List ℕ := pre ++ [1] ++ suf
      have hlen_pre : pre.length = i := by simp [pre, Nat.le_of_lt i.isLt]
      have hpos' : ∀ {x}, x ∈ blocks' → 0 < x := by
        intro x hx
        simp only [blocks', List.mem_append, List.mem_singleton] at hx
        rcases hx with (hx | rfl) | hx
        · exact c.blocks_pos (List.mem_of_mem_take hx)
        · exact Nat.one_pos
        · exact c.blocks_pos (List.mem_of_mem_drop hx)
      have hsum' : blocks'.sum = n - m * r + 1 := by
        have hs := c.blocks_sum
        conv_lhs at hs => rw [list_split_of_isBlock hi]
        simp only [List.sum_append, List.sum_replicate, smul_eq_mul] at hs
        dsimp only [blocks', pre, suf]
        simp only [List.sum_append, List.sum_singleton]
        have hmul : r * m = m * r := Nat.mul_comm r m
        omega
      let c' : Composition (n - m * r + 1) := ⟨blocks', hpos', hsum'⟩
      have hp_lt : (i : ℕ) < c'.blocks.length := by simp [c', blocks', hlen_pre]
      have hp_eq : c'.blocks.getD i 0 = 1 := by
        have hget : c'.blocks[i]'hp_lt = 1 := by
          simp [c', blocks', List.append_assoc, hlen_pre]
        simpa [List.getD_eq_getElem?_getD, hp_lt] using hget
      ⟨c', ⟨⟨i, hp_lt⟩, hp_eq⟩⟩
  let bwd :
      (Σ c : Composition (n - m * r + 1), { p : Fin c.blocks.length // c.blocks.getD p 0 = 1 }) →
      (Σ c : Composition n, { i : Fin c.blocks.length // isBlock m r c.blocks i = true }) :=
    fun ⟨c', ⟨p, hp⟩⟩ =>
      let pre := c'.blocks.take p
      let suf := c'.blocks.drop (p + 1)
      let blocks : List ℕ := pre ++ List.replicate r m ++ suf
      have hlen_pre : pre.length = p := by simp [pre, Nat.le_of_lt p.isLt]
      have hpos : ∀ {x}, x ∈ blocks → 0 < x := by
        intro x hx
        simp only [blocks, List.mem_append, List.mem_replicate] at hx
        rcases hx with (hx | ⟨_, rfl⟩) | hx
        · exact c'.blocks_pos (List.mem_of_mem_take hx)
        · exact hm
        · exact c'.blocks_pos (List.mem_of_mem_drop hx)
      have hsum : blocks.sum = n := by
        have hs := c'.blocks_sum
        conv_lhs at hs => rw [list_split_of_getD p.isLt hp]
        simp only [List.sum_append, List.sum_singleton] at hs
        dsimp only [blocks, pre, suf]
        simp only [List.sum_append, List.sum_replicate, smul_eq_mul]
        have hmul : r * m = m * r := Nat.mul_comm r m
        omega
      let c : Composition n := ⟨blocks, hpos, hsum⟩
      have hi_lt : (p : ℕ) < c.blocks.length := by
        simp only [c, blocks, List.length_append, List.length_replicate, hlen_pre]
        omega
      have hi_blk : isBlock m r c.blocks p = true := by
        rw [isBlock_iff]
        intro t ht
        have hlt' : (p : ℕ) + t < c.blocks.length := by
          simp only [c, blocks, List.length_append, List.length_replicate, hlen_pre]
          omega
        refine ⟨hlt', ?_⟩
        have hgetD : c.blocks.getD (p + t) 0 = c.blocks[p + t]'hlt' := by
          simp [List.getD_eq_getElem?_getD, hlt']
        rw [hgetD]
        simp [c, blocks, List.append_assoc, List.getElem_append_right, hlen_pre,
          List.getElem_append_left, ht]
      ⟨c, ⟨⟨p, hi_lt⟩, hi_blk⟩⟩
  refine Fintype.card_congr ⟨fwd, bwd, ?_, ?_⟩
  · rintro ⟨c, ⟨i, hi⟩⟩
    dsimp only [bwd, fwd]
    apply sigma_fin_ext (len := fun x : Composition n => x.blocks.length)
      (P := fun (x : Composition n) j => isBlock m r x.blocks j = true)
    · ext1
      dsimp only
      have hlen_pre : (c.blocks.take i).length = i := by simp [Nat.le_of_lt i.isLt]
      have htake :
          (c.blocks.take i ++ [1] ++ c.blocks.drop (i + r)).take i = c.blocks.take i := by
        rw [List.append_assoc]
        exact List.take_left' hlen_pre
      have hdrop :
          (c.blocks.take i ++ [1] ++ c.blocks.drop (i + r)).drop (i + 1) =
            c.blocks.drop (i + r) :=
        List.drop_left' (by simp [hlen_pre])
      rw [htake, hdrop]
      exact (list_split_of_isBlock hi).symm
    · rfl
  · rintro ⟨c', ⟨p, hp⟩⟩
    dsimp only [fwd, bwd]
    apply sigma_fin_ext (len := fun x : Composition (n - m * r + 1) => x.blocks.length)
      (P := fun (x : Composition (n - m * r + 1)) j => x.blocks.getD j 0 = 1)
    · ext1
      dsimp only
      have hlen_pre : (c'.blocks.take p).length = p := by simp [Nat.le_of_lt p.isLt]
      have htake :
          (c'.blocks.take p ++ List.replicate r m ++ c'.blocks.drop (p + 1)).take p =
            c'.blocks.take p := by
        rw [List.append_assoc]
        exact List.take_left' hlen_pre
      have hdrop :
          (c'.blocks.take p ++ List.replicate r m ++ c'.blocks.drop (p + 1)).drop (p + r) =
            c'.blocks.drop (p + 1) :=
        List.drop_left' (by simp [hlen_pre])
      rw [htake, hdrop]
      exact (list_split_of_getD p.isLt hp).symm
    · rfl

lemma totalBlocks_eq_a045623Z {n m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (totalBlocks n m r : ℤ) = a045623Z ((n : ℤ) - m * r) := by
  unfold a045623Z
  by_cases hlt : n < m * r
  · have hneg : (n : ℤ) - (m : ℤ) * (r : ℤ) < 0 := by
      have : (n : ℤ) < ((m * r : ℕ) : ℤ) := Int.ofNat_lt.mpr hlt
      push_cast at this
      omega
    rw [if_pos hneg]
    have hzero : totalBlocks n m r = 0 := by
      unfold totalBlocks
      refine Finset.sum_eq_zero fun c _ => blockCount_eq_zero_of_lt hlt c
    simp [hzero]
  · have hle : m * r ≤ n := Nat.le_of_not_lt hlt
    have hnonneg : ¬ ((n : ℤ) - (m : ℤ) * (r : ℤ) < 0) := by
      have : ((m * r : ℕ) : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hle
      push_cast at this
      omega
    rw [if_neg hnonneg, totalBlocks_eq_a045623 hm hr hle]
    have htoNat : ((n : ℤ) - (m : ℤ) * (r : ℤ)).toNat = n - m * r := by
      have : ((n - m * r : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) * (r : ℤ) := by
        rw [Int.ofNat_sub hle]
        push_cast
        ring
      rw [← this, Int.toNat_natCast]
    rw [htoNat]

lemma part2 :
    ∀ n m k : ℕ, 1 ≤ m → 1 ≤ k →
      (R n m k : ℤ) = a045623Z ((n : ℤ) - m * k) - 2 * a045623Z ((n : ℤ) - m * (k + 1)) +
        a045623Z ((n : ℤ) - m * (k + 2)) := by
  intro n m k hm hk
  have hnat := R_add_two_mul_totalBlocks n m hk
  have hz :
      (R n m k : ℤ) + 2 * (totalBlocks n m (k + 1) : ℤ) =
        (totalBlocks n m k : ℤ) + (totalBlocks n m (k + 2) : ℤ) := by
    exact_mod_cast hnat
  have hb0 := totalBlocks_eq_a045623Z (n := n) hm hk
  have hb1 := totalBlocks_eq_a045623Z (n := n) hm (by omega : 1 ≤ k + 1)
  have hb2 := totalBlocks_eq_a045623Z (n := n) hm (by omega : 1 ≤ k + 2)
  push_cast at hb0 hb1 hb2
  omega

def splitHead (n : ℕ) : Composition (n + 1) ≃ Σ h : Fin (n + 1), Composition (n - h.1) where
  toFun c :=
    match hb : c.blocks with
    | [] => absurd (by simpa [hb] using c.blocks_sum) (Nat.succ_ne_zero n).symm
    | a :: t =>
      have ha_pos : 0 < a := c.blocks_pos (by simp [hb])
      have ha_le : a ≤ n + 1 := by
        have hs := c.blocks_sum
        rw [hb, List.sum_cons] at hs
        omega
      have ht_pos : ∀ {x}, x ∈ t → 0 < x := fun hx => c.blocks_pos (by simp [hb, hx])
      have ht_sum : t.sum = n - (a - 1) := by
        have hs := c.blocks_sum
        rw [hb, List.sum_cons] at hs
        omega
      ⟨⟨a - 1, by omega⟩, ⟨t, ht_pos, ht_sum⟩⟩
  invFun := fun ⟨h, c'⟩ =>
    ⟨(h.1 + 1) :: c'.blocks,
      fun {x} hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact Nat.succ_pos h.1
        · exact c'.blocks_pos hx,
      by
        rw [List.sum_cons, c'.blocks_sum]
        have := h.isLt
        omega⟩
  left_inv c := by
    ext1
    cases hb : c.blocks with
    | nil =>
      have := c.blocks_sum
      rw [hb, List.sum_nil] at this
      omega
    | cons a t =>
      have ha_pos : 0 < a := c.blocks_pos (by simp [hb])
      dsimp
      split <;> rename_i heq
      · simp [hb] at heq
      · simp only [hb, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        simp only [List.cons.injEq, and_true]
        omega
  right_inv := fun ⟨⟨h, hlt⟩, c'⟩ => by
    refine Sigma.ext ?_ ?_
    · simp
    · simp

lemma compCount1_zero : compCount1 0 = 0 := by
  unfold compCount1
  refine Finset.sum_eq_zero fun c _ => ?_
  have hb : c.blocks = [] := by
    cases h : c.blocks with
    | nil => rfl
    | cons a t =>
      have ha : 0 < a := c.blocks_pos (by simp [h])
      have hs := c.blocks_sum
      rw [h, List.sum_cons] at hs
      omega
  simp [hb]

lemma compCount1_succ (n : ℕ) :
    compCount1 (n + 1) = 2 ^ (n - 1) + ∑ k ∈ Finset.range (n + 1), compCount1 k := by
  conv_lhs => unfold compCount1
  rw [← Equiv.sum_comp (splitHead n).symm (fun c => c.blocks.count 1)]
  rw [Fintype.sum_sigma]
  have hterm :
      ∀ h : Fin (n + 1),
        ∑ c' : Composition (n - h.1), ((splitHead n).symm ⟨h, c'⟩).blocks.count 1 =
          (if h.1 = 0 then Fintype.card (Composition n) else 0) +
            ∑ c' : Composition (n - h.1), c'.blocks.count 1 := by
    intro h
    have hblk :
        ∀ c' : Composition (n - h.1),
          ((splitHead n).symm ⟨h, c'⟩).blocks.count 1 =
            (if h.1 = 0 then 1 else 0) + c'.blocks.count 1 := by
      intro c'
      change ((h.1 + 1) :: c'.blocks).count 1 = _
      rw [List.count_cons]
      by_cases hz : h.1 = 0
      · simp [hz, add_comm]
      · have hne : h.1 + 1 ≠ 1 := by omega
        simp [hz, beq_iff_eq]
    simp_rw [hblk, Finset.sum_add_distrib]
    by_cases hz : h.1 = 0
    · simp [hz]
    · simp [hz]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hleft :
      ∑ h : Fin (n + 1), (if h.1 = 0 then Fintype.card (Composition n) else 0) =
        2 ^ (n - 1) := by
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp [composition_card]
    · intro h _ hne
      have hne' : h.1 ≠ 0 := fun h0 => hne (Fin.ext h0)
      simp [hne']
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hright :
      ∑ h : Fin (n + 1), ∑ c' : Composition (n - h.1), c'.blocks.count 1 =
        ∑ k ∈ Finset.range (n + 1), compCount1 k := by
    change ∑ h : Fin (n + 1), compCount1 (n - h.1) = _
    rw [Fin.sum_univ_eq_sum_range (fun k => compCount1 (n - k))]
    rw [← Finset.sum_range_reflect compCount1 (n + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp
  rw [hleft, hright]

lemma compCount1_one : compCount1 1 = 1 := by
  rw [compCount1_succ 0]
  simp [compCount1_zero]

lemma compCount1_two : compCount1 2 = 2 := by
  rw [compCount1_succ 1, Finset.sum_range_succ, Finset.sum_range_one]
  simp [compCount1_zero, compCount1_one]

lemma compCount1_recurrence {n : ℕ} (hn : 1 ≤ n) :
    compCount1 (n + 2) = 2 * compCount1 (n + 1) + 2 ^ (n - 1) := by
  have h1 := compCount1_succ n
  have h2 := compCount1_succ (n + 1)
  rw [show n + 1 + 1 = n + 2 by omega, show n + 1 - 1 = n by omega] at h2
  rw [Finset.sum_range_succ] at h2
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  rw [h2, hpow]
  omega

lemma compCount1_closed (k : ℕ) :
    compCount1 (k + 3) = (k + 5) * 2 ^ k := by
  induction k with
  | zero =>
    rw [compCount1_recurrence (by omega : 1 ≤ 1), compCount1_two]
    norm_num
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 2) + 2 by omega]
    rw [compCount1_recurrence (by omega : 1 ≤ k + 2)]
    rw [show k + 2 + 1 = k + 3 by omega, ih]
    rw [show k + 2 - 1 = k + 1 by omega, pow_succ]
    ring

lemma a045623_eq (j : ℕ) :
    a045623 j =
      if j = 0 then 1 else if j = 1 then 2 else (j + 3) * 2 ^ (j - 2) := by
  change compCount1 (j + 1) = _
  rcases j with _ | _ | k
  · simp [compCount1_one]
  · simp [compCount1_two]
  · have hk := compCount1_closed k
    simpa [show k + 1 + 1 + 1 = k + 3 by omega] using hk

lemma sum_mul_choose (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), k * Nat.choose m k =
      if m = 0 then 0 else m * 2 ^ (m - 1) := by
  cases m with
  | zero => simp
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ']
    simp only [zero_mul, add_zero]
    have hterm :
        ∀ k ∈ Finset.range (r + 1),
          (k + 1) * Nat.choose (r + 1) (k + 1) = (r + 1) * Nat.choose r k := by
      intro k _
      rw [Nat.mul_comm (k + 1), ← Nat.add_one_mul_choose_eq r k]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Nat.sum_range_choose]

lemma a034007_closed {m : ℕ} (hm : 3 ≤ m) :
    a034007 m =
      if m = 3 then 4 else (m + 5) * 2 ^ (m - 4) := by
  unfold a034007
  have h0 : m ≠ 0 := by omega
  have h1 : m ≠ 1 := by omega
  have h2 : m ≠ 2 := by omega
  rw [if_neg h0, if_neg h1, if_neg h2]
  have hrange : m - 2 = (m - 3) + 1 := by omega
  rw [hrange]
  have hsplit :
      ∑ k ∈ Finset.range ((m - 3) + 1), (k + 4) * Nat.choose (m - 3) k =
        (∑ k ∈ Finset.range ((m - 3) + 1), k * Nat.choose (m - 3) k) +
          4 * (∑ k ∈ Finset.range ((m - 3) + 1), Nat.choose (m - 3) k) := by
    have hadd :
        ∀ k ∈ Finset.range ((m - 3) + 1),
          (k + 4) * Nat.choose (m - 3) k =
            k * Nat.choose (m - 3) k + 4 * Nat.choose (m - 3) k := by
      intro k _
      ring
    rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit, sum_mul_choose, Nat.sum_range_choose]
  by_cases h3 : m = 3
  · subst h3
    simp
  · have hm4 : 4 ≤ m := by omega
    have hm3 : m - 3 ≠ 0 := by omega
    rw [if_neg h3, if_neg hm3]
    have hpow : 2 ^ (m - 3) = 2 * 2 ^ (m - 4) := by
      have : m - 3 = (m - 4) + 1 := by omega
      rw [this, pow_succ, mul_comm]
    rw [show m - 3 - 1 = m - 4 by omega, hpow]
    zify [hm, hm4]
    ring

lemma part1 :
    ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → R (n + k - 1) 1 k = a034007 (n - 1) := by
  intro n k hn hk
  have hp2 := part2 (n + k - 1) 1 k (by omega) hk
  have hsub0 : ((n + k - 1 : ℕ) : ℤ) - (1 : ℕ) * k = (n : ℤ) - 1 := by
    have : 1 ≤ n + k := by omega
    omega
  have hsub1 : ((n + k - 1 : ℕ) : ℤ) - (1 : ℕ) * (k + 1) = (n : ℤ) - 2 := by
    have : 1 ≤ n + k := by omega
    omega
  have hsub2 : ((n + k - 1 : ℕ) : ℤ) - (1 : ℕ) * (k + 2) = (n : ℤ) - 3 := by
    have : 1 ≤ n + k := by omega
    omega
  rw [hsub0, hsub1, hsub2] at hp2
  rcases n with _ | _ | _ | _ | r
  · omega
  · -- n = 1
    simp [a045623Z, a045623_eq, a034007] at hp2 ⊢
    omega
  · -- n = 2
    simp [a045623Z, a045623_eq, a034007] at hp2 ⊢
    omega
  · -- n = 3
    simp [a045623Z, a045623_eq, a034007] at hp2 ⊢
    omega
  · -- n = r + 4
    unfold a045623Z at hp2
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hp2
    have hn1 : ((r + 1 + 1 + 1 + 1 : ℕ) : ℤ) - 1 = (r : ℤ) + 3 := by push_cast; ring
    have hn2 : ((r + 1 + 1 + 1 + 1 : ℕ) : ℤ) - 2 = (r : ℤ) + 2 := by push_cast; ring
    have hn3 : ((r + 1 + 1 + 1 + 1 : ℕ) : ℤ) - 3 = (r : ℤ) + 1 := by push_cast; ring
    rw [hn1, hn2, hn3] at hp2
    rw [show ((r : ℤ) + 3).toNat = r + 3 by omega,
      show ((r : ℤ) + 2).toNat = r + 2 by omega,
      show ((r : ℤ) + 1).toNat = r + 1 by omega] at hp2
    rw [a045623_eq (r + 3), a045623_eq (r + 2), a045623_eq (r + 1)] at hp2
    rw [show r + 1 + 1 + 1 + 1 - 1 = r + 3 by omega]
    rw [a034007_closed (by omega : 3 ≤ r + 3)]
    cases r with
    | zero =>
      simp at hp2 ⊢
      omega
    | succ s =>
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hp2
      rw [if_neg (by omega)]
      have hgoal :
          (R (s + 1 + 1 + 1 + 1 + 1 + k - 1) 1 k : ℤ) =
            (((s + 1 + 3 + 5) * 2 ^ (s + 1 + 3 - 4) : ℕ) : ℤ) := by
        rw [hp2]
        rw [show s + 1 + 3 - 2 = s + 2 by omega,
          show s + 1 + 2 - 2 = s + 1 by omega,
          show s + 1 + 1 - 2 = s by omega,
          show s + 1 + 3 - 4 = s by omega]
        push_cast
        simp only [pow_succ]
        ring
      exact_mod_cast hgoal

end OMA.P_oeis_a034007

theorem OMA.solution : type_of% @OMA.S_oeis_a034007.main := by
  exact ⟨OMA.P_oeis_a034007.part1, OMA.P_oeis_a034007.part2⟩
