import OMAStatements.S_oeis_a276788

-- Problem: oeis-a276788 (statement written in this run, statements/oeis-a276788.lean)
-- Credit: @julianibarz

open OMA.S_oeis_a276788

namespace OMA.A276788

private def expand (w : List (Fin 3)) : List (Fin 3) := w.flatMap tribStep

private theorem expand_length (w : List (Fin 3)) : w.length ≤ (expand w).length := by
  induction w with
  | nil => simp [expand]
  | cons c w ih =>
    have hc : 0 < (tribStep c).length := by fin_cases c <;> decide
    simp only [expand, List.length_cons, List.flatMap_cons, List.length_append] at *
    omega

private theorem word_extend (k : ℕ) :
    ∃ w, 0 < w.length ∧ tribWord (k + 1) = tribWord k ++ w := by
  induction k with
  | zero => exact ⟨[1], by decide, rfl⟩
  | succ k ih =>
    obtain ⟨w, hw, he⟩ := ih
    refine ⟨expand w, lt_of_lt_of_le hw (expand_length w), ?_⟩
    change expand (tribWord (k + 1)) = tribWord (k + 1) ++ expand w
    conv_lhs => rw [he]
    simp only [expand, List.flatMap_append]
    rfl

private theorem word_length (k : ℕ) : k < (tribWord k).length := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨w, hw, he⟩ := word_extend k
    rw [he, List.length_append]
    omega

private theorem word_prefix {i k : ℕ} (h : i ≤ k) : tribWord i <+: tribWord k := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ k _ ih =>
    obtain ⟨w, _, he⟩ := word_extend k
    exact ih.trans ⟨w, he.symm⟩

private theorem prefix_get {α : Type} {l r : List α} (h : l <+: r) {i : ℕ}
    (hi : i < l.length) : r[i]? = l[i]? := by
  obtain ⟨w, rfl⟩ := h
  exact List.getElem?_append_left hi

private theorem word_letter (k i : ℕ) (hi : i < (tribWord k).length) :
    (tribWord k)[i]? = some (trib i) := by
  have hj := word_length i
  have he : (tribWord k)[i]? = (tribWord i)[i]? := by
    rcases le_total i k with h | h
    · exact prefix_get (word_prefix h) hj
    · exact (prefix_get (word_prefix h) hi).symm
  rw [he, List.getElem?_eq_getElem hj]
  congr 1
  simp [trib, List.getD, List.getElem?_eq_getElem hj]

-- Each block begins with its marker and fills the rest of the gap with the opposite bit.
private def block (b : Bool) (g : Fin 3 → ℕ) (c : Fin 3) : List Bool :=
  b :: List.replicate (g c) (!b)

private def marks (b : Bool) (g : Fin 3 → ℕ) (w : List (Fin 3)) : List Bool :=
  w.flatMap (block b g)

private def pos (g : Fin 3 → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pos g n + (g (trib n) + 1)

private theorem pos_step (g : Fin 3 → ℕ) (n : ℕ) :
    pos g (n+1) = pos g n + (g (trib n) + 1) := rfl

private theorem pos_strict (g : Fin 3 → ℕ) : StrictMono (pos g) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [pos_step]
  omega

private theorem index_le_pos (g : Fin 3 → ℕ) (i : ℕ) : i ≤ pos g i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pos_step]; omega

private theorem marks_length (b : Bool) (g : Fin 3 → ℕ) (w : List (Fin 3)) :
    w.length ≤ (marks b g w).length := by
  induction w with
  | nil => simp [marks]
  | cons c w ih =>
    simp only [marks, List.flatMap_cons, List.length_append, block, List.length_cons,
      List.length_replicate] at *
    omega

private theorem take_length (b : Bool) (g : Fin 3 → ℕ) (k i : ℕ)
    (hi : i ≤ (tribWord k).length) :
    (marks b g ((tribWord k).take i)).length = pos g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : i < (tribWord k).length := by omega
    have hw := word_letter k i h
    rw [List.getElem?_eq_getElem h, Option.some.injEq] at hw
    rw [List.take_succ_eq_append_getElem h, pos_step, ← ih (by omega), hw]
    simp [marks, block]

private theorem block_mark (b : Bool) (g : Fin 3 → ℕ) (c : Fin 3) (m : ℕ) :
    (block b g c)[m]? = some b ↔ m = 0 := by
  cases m with
  | zero => simp [block]
  | succ m =>
    cases b <;> simp [block, List.getElem?_replicate]

private theorem finite_marks (b : Bool) (g : Fin 3 → ℕ) (w : List (Fin 3)) (m : ℕ) :
    (marks b g w)[m]? = some b ↔
      ∃ i < w.length, m = (marks b g (w.take i)).length := by
  induction w generalizing m with
  | nil => simp [marks]
  | cons c w ih =>
    change (block b g c ++ marks b g w)[m]? = some b ↔ _
    by_cases h : m < (block b g c).length
    · rw [List.getElem?_append_left h, block_mark]
      constructor
      · rintro rfl
        exact ⟨0, by simp, rfl⟩
      · rintro ⟨i, _, hi⟩
        cases i with
        | zero => exact hi
        | succ i =>
          have he : (marks b g ((c :: w).take (i+1))).length =
              (block b g c).length + (marks b g (w.take i)).length := by
            simp [marks]
          omega
    · rw [List.getElem?_append_right (by omega), ih]
      constructor
      · rintro ⟨i, hi, he⟩
        refine ⟨i+1, by simpa using hi, ?_⟩
        have hlen : (marks b g ((c :: w).take (i+1))).length =
            (block b g c).length + (marks b g (w.take i)).length := by
          simp [marks]
        omega
      · rintro ⟨i, hi, he⟩
        cases i with
        | zero =>
          have hp : 0 < (block b g c).length := by simp [block]
          change m = 0 at he
          omega
        | succ i =>
          refine ⟨i, by simpa using hi, ?_⟩
          have hlen : (marks b g ((c :: w).take (i+1))).length =
              (block b g c).length + (marks b g (w.take i)).length := by
            simp [marks]
          omega

private theorem word_marks (b : Bool) (g : Fin 3 → ℕ) (k m : ℕ)
    (hm : m < (tribWord k).length) :
    (marks b g (tribWord k))[m]? = some b ↔ m ∈ Set.range (pos g) := by
  rw [finite_marks]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, (h.trans (take_length b g k i hi.le)).symm⟩
  · rintro ⟨i, rfl⟩
    have hi := lt_of_le_of_lt (index_le_pos g i) hm
    exact ⟨i, hi, (take_length b g k i hi.le).symm⟩

private theorem marks_append (b : Bool) (g : Fin 3 → ℕ) (v w : List (Fin 3)) :
    marks b g (v ++ w) = marks b g v ++ marks b g w := List.flatMap_append

-- Moving the initial marker prefix across each letter image switches the coding.
private theorem conjugate (F : Fin 3 → List (Fin 3)) (g h : Fin 3 → ℕ) (p : ℕ)
    (hc : ∀ c, marks true g (F c) ++ List.replicate p true =
      List.replicate p true ++ block false h c) (w : List (Fin 3)) :
    marks true g (w.flatMap F) ++ List.replicate p true =
      List.replicate p true ++ marks false h w := by
  induction w with
  | nil => simp [marks]
  | cons c w ih =>
    simp only [List.flatMap_cons, marks_append]
    change (marks true g (F c) ++ marks true g (w.flatMap F)) ++ _ =
      _ ++ (block false h c ++ marks false h w)
    rw [List.append_assoc, ih, ← List.append_assoc, hc, List.append_assoc]

private theorem partition (g h : Fin 3 → ℕ) (p : ℕ) (j : ℕ)
    (he : ∀ k, marks true g (tribWord (k+j)) ++ List.replicate p true =
      List.replicate p true ++ marks false h (tribWord k)) (m : ℕ) :
    (∃ i, m = pos g i) ↔ ¬ (∃ i, m = p + pos h i) := by
  have hm := word_length m
  have hm' : m < (tribWord (m+j)).length := lt_of_le_of_lt (by omega) (word_length (m+j))
  have hm'' := lt_of_lt_of_le hm' (marks_length true g (tribWord (m+j)))
  have hl := word_marks true g (m+j) m hm'
  have hr : (marks true g (tribWord (m+j)))[m]? = some false ↔
      ∃ i, m = p + pos h i := by
    rw [← List.getElem?_append_left (l₂ := List.replicate p true) hm'', he m]
    by_cases hmp : m < p
    · have hh : m < (List.replicate p true).length := by simpa
      rw [List.getElem?_append_left hh, List.getElem?_replicate, if_pos hmp]
      simp only [Option.some.injEq, Bool.true_eq_false, false_iff]
      rintro ⟨i, hi⟩
      omega
    · have hh : (List.replicate p true).length ≤ m := by simpa using (le_of_not_gt hmp)
      rw [List.getElem?_append_right hh, List.length_replicate]
      rw [word_marks false h m (m-p) (by omega)]
      change (∃ i, pos h i = m - p) ↔ _
      constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by omega⟩
  have hleft : (marks true g (tribWord (m+j)))[m]? = some true ↔ ∃ i, m = pos g i :=
    hl.trans ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
  rw [← hleft, ← hr, List.getElem?_eq_getElem hm'']
  cases (marks true g (tribWord (m+j)))[m] <;> decide

private def gx (c : Fin 3) : ℕ := if c = 0 then 1 else 0
private def gy (c : Fin 3) : ℕ := if c = 2 then 1 else 2
private def gm (c : Fin 3) : ℕ := if c = 1 then 1 else 0
private def gp (c : Fin 3) : ℕ := if c = 0 then 4 else if c = 1 then 3 else 2
private def ga (c : Fin 3) : ℕ := if c = 2 then 0 else 1

-- The coordinate partition uses one substitution and the diagonal partition uses two.
private theorem partitionXY (m : ℕ) :
    (∃ i, m = pos gx i) ↔ ¬ (∃ i, m = 1 + pos gy i) := by
  apply partition gx gy 1 1 _ m
  intro k
  change marks true gx ((tribWord k).flatMap tribStep) ++ _ = _
  apply conjugate
  intro c
  fin_cases c <;> decide

private theorem partitionMP (m : ℕ) :
    (∃ i, m = pos gm i) ↔ ¬ (∃ i, m = 2 + pos gp i) := by
  apply partition gm gp 2 2 _ m
  intro k
  change marks true gm (((tribWord k).flatMap tribStep).flatMap tribStep) ++ _ = _
  rw [List.flatMap_assoc]
  apply conjugate
  intro c
  fin_cases c <;> decide

private theorem zero_iff (m : ℕ) : trib m = 0 ↔ m ∈ Set.range (pos ga) := by
  have hm : m < (tribWord (m+1)).length := lt_trans (Nat.lt_succ_self m) (word_length (m+1))
  have he : (tribWord (m+1)).map (fun c => c == 0) = marks true ga (tribWord m) := by
    change ((tribWord m).flatMap tribStep).map (fun c => c == 0) = _
    rw [List.map_flatMap]
    congr 1
    funext c
    fin_cases c <;> decide
  have hl := word_marks true ga m m (word_length m)
  rw [← hl, ← he, List.getElem?_map, word_letter (m+1) m hm]
  simp

private theorem zero_nth (n : ℕ) : Nat.nth (fun i => trib i = 0) n = pos ga n := by
  have hp : Set.ofPred (fun i => trib i = 0) = Set.range (pos ga) := Set.ext zero_iff
  have hinf : (Set.ofPred (fun i => trib i = 0)).Infinite := by
    rw [hp]
    exact Set.infinite_range_of_injective (pos_strict ga).injective
  symm
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (pos ga)
  · intro y hy
    obtain ⟨i, hi⟩ := (zero_iff y).mp hy
    exact ⟨i, fun hf => (hinf hf).elim, hi⟩
  · intro i _
    exact (zero_iff _).mpr ⟨i, rfl⟩
  · exact (pos_strict ga).strictMonoOn _
  · exact fun hf => (hinf hf).elim

private def seq (start : ℕ) (g : Fin 3 → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => start + pos g i

private def xSeq := seq 1 gx
private def ySeq := seq 2 gy
private def mSeq := seq 1 gm
private def pSeq := seq 3 gp

private theorem seq_strict {start : ℕ} (hs : 0 < start) (g : Fin 3 → ℕ) :
    StrictMono (seq start g) := by
  apply strictMono_nat_of_lt_succ
  intro i
  cases i with
  | zero => simpa [seq, pos] using hs
  | succ i =>
    change start + pos g i < start + pos g (i+1)
    exact Nat.add_lt_add_left (pos_strict g (Nat.lt_succ_self i)) _

private theorem xs : StrictMono xSeq := seq_strict (by decide) gx
private theorem ys : StrictMono ySeq := seq_strict (by decide) gy
private theorem ms : StrictMono mSeq := seq_strict (by decide) gm

private theorem seq_rel (n : ℕ) :
    xSeq n + mSeq n = ySeq n ∧ xSeq n + ySeq n = pSeq n := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      simp only [xSeq, ySeq, mSeq, pSeq, seq, pos_step] at *
      generalize trib n = c at *
      fin_cases c <;> simp [gx, gy, gm, gp] at * <;> omega

private theorem seq_partition (g h : Fin 3 → ℕ) (p : ℕ)
    (hc : ∀ m, (∃ i, m = pos g i) ↔ ¬ (∃ i, m = p + pos h i))
    (m : ℕ) (hm : 0 < m) :
    (∃ i, 1 ≤ i ∧ m = seq 1 g i) ↔ ¬ (∃ i, 1 ≤ i ∧ m = seq (p+1) h i) := by
  have hshift (j : ℕ) (f : Fin 3 → ℕ) :
      (∃ i, 1 ≤ i ∧ m = seq (j+1) f i) ↔ ∃ i, m-1 = j + pos f i := by
    constructor
    · rintro ⟨i, hi, he⟩
      cases i with
      | zero => omega
      | succ i =>
        change m = j+1 + pos f i at he
        exact ⟨i, by omega⟩
    · rintro ⟨i, hi⟩
      refine ⟨i+1, by omega, ?_⟩
      change m = j+1 + pos f i
      omega
  simpa only [hshift, Nat.zero_add] using hc (m-1)

private theorem xy_part (m : ℕ) (hm : 0 < m) :
    (∃ i, 1 ≤ i ∧ m = xSeq i) ↔ ¬ (∃ i, 1 ≤ i ∧ m = ySeq i) :=
  seq_partition gx gy 1 partitionXY m hm

private theorem mp_part (m : ℕ) (hm : 0 < m) :
    (∃ i, 1 ≤ i ∧ m = mSeq i) ↔ ¬ (∃ i, 1 ≤ i ∧ m = pSeq i) :=
  seq_partition gm gp 2 partitionMP m hm

-- An entry below the current lower sequence value must have occurred at an earlier index.
private theorem smaller_seen {a b : ℕ → ℕ} (ha : StrictMono a)
    (hab : ∀ i, a i ≤ b i) (n m : ℕ) (hm : m < a n)
    (hpart : (∃ i, 1 ≤ i ∧ m = a i) ↔ ¬ (∃ i, 1 ≤ i ∧ m = b i)) :
    ∃ i, 1 ≤ i ∧ i < n ∧ (m = a i ∨ m = b i) := by
  by_cases h : ∃ i, 1 ≤ i ∧ m = a i
  · obtain ⟨i, hi, he⟩ := h
    exact ⟨i, hi, ha.lt_iff_lt.mp (he ▸ hm), Or.inl he⟩
  · obtain ⟨i, hi, he⟩ := not_not.mp (mt hpart.mpr h)
    have hlt : a i < a n := lt_of_le_of_lt (he.symm ▸ hab i) hm
    exact ⟨i, hi, ha.lt_iff_lt.mp hlt, Or.inr he⟩

private theorem positive_x (n : ℕ) (hn : 0 < n) : 0 < xSeq n := xs hn
private theorem positive_y (n : ℕ) (hn : 0 < n) : 0 < ySeq n := ys hn
private theorem positive_m (n : ℕ) (hn : 0 < n) : 0 < mSeq n := ms hn

private theorem y_sub_x (n : ℕ) : ySeq n - xSeq n = mSeq n := by
  have h := (seq_rel n).1
  omega

private theorem x_add_y (n : ℕ) : ySeq n + xSeq n = pSeq n := by
  rw [Nat.add_comm, (seq_rel n).2]

private theorem x_le_y (n : ℕ) : xSeq n ≤ ySeq n := by
  have h := (seq_rel n).1
  omega

private theorem m_le_p (n : ℕ) : mSeq n ≤ pSeq n := by
  have h := (seq_rel n).1
  have h' := (seq_rel n).2
  omega

private theorem candidate_greedy : IsGreedyPair xSeq ySeq := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro n hn
  have hn' : 1 ≤ n := by omega
  have hxn := positive_x n (by omega)
  have hyn := positive_y n (by omega)
  have hmn := positive_m n (by omega)
  have hxpart := xy_part (xSeq n) hxn
  have hypart := xy_part (ySeq n) hyn
  have hmpart := mp_part (mSeq n) hmn
  have hxy : xSeq n < ySeq n := by
    have h := (seq_rel n).1
    omega
  constructor
  · constructor
    · refine ⟨hxn, ?_⟩
      rintro (hzero | ⟨i, hi, hin, he | he⟩)
      · exact (Nat.ne_of_gt hxn) hzero
      · exact (ne_of_gt (xs hin)) he
      · exact hxpart.mp ⟨n, hn', rfl⟩ ⟨i, hi, he⟩
    · intro x hx
      by_contra! hlt
      exact hx.2 (Or.inr (smaller_seen xs x_le_y n x hlt (xy_part x hx.1)))
  · constructor
    · refine ⟨hxy, ?_, ?_⟩
      · rintro (hzero | ⟨i, hi, hin, he | he⟩)
        · exact (Nat.ne_of_gt hyn) hzero
        · exact hypart.mp ⟨i, hi, he⟩ ⟨n, hn', rfl⟩
        · exact (ne_of_gt (ys hin)) he
      · rw [y_sub_x]
        rintro ⟨i, hi, hin, he | he⟩
        · rw [y_sub_x] at he
          exact (ne_of_gt (ms hin)) he
        · rw [x_add_y] at he
          exact hmpart.mp ⟨n, hn', rfl⟩ ⟨i, hi, he⟩
    · intro y hy
      by_contra! hlt
      have hpos : 0 < y - xSeq n := by
        have h := hy.1
        omega
      have hsmall : y - xSeq n < mSeq n := by
        have h := y_sub_x n
        omega
      obtain ⟨i, hi, hin, he | he⟩ :=
        smaller_seen ms m_le_p n (y - xSeq n) hsmall (mp_part _ hpos)
      · exact hy.2.2 ⟨i, hi, hin, Or.inl (by simpa only [y_sub_x] using he)⟩
      · exact hy.2.2 ⟨i, hi, hin, Or.inr (by simpa only [x_add_y] using he)⟩

private theorem agree {X Y : ℕ → ℕ} (hg : IsGreedyPair X Y) (n : ℕ) (hn : 1 ≤ n) :
    X n = xSeq n ∧ Y n = ySeq n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · subst n
      exact ⟨hg.2.1, hg.2.2.1⟩
    have hn' : 2 ≤ n := by omega
    have hu : Used X Y n = Used xSeq ySeq n := by
      funext m
      apply propext
      unfold Used
      rw [hg.1, candidate_greedy.1]
      apply or_congr Iff.rfl
      apply exists_congr
      intro i
      constructor <;> rintro ⟨hi, hin, he⟩ <;> refine ⟨hi, hin, ?_⟩
      · rwa [(ih i hin hi).1, (ih i hin hi).2] at he
      · rwa [(ih i hin hi).1, (ih i hin hi).2]
    have hf : Forbidden X Y n = Forbidden xSeq ySeq n := by
      funext m
      apply propext
      unfold Forbidden
      apply exists_congr
      intro i
      constructor <;> rintro ⟨hi, hin, he⟩ <;> refine ⟨hi, hin, ?_⟩
      · rwa [(ih i hin hi).1, (ih i hin hi).2] at he
      · rwa [(ih i hin hi).1, (ih i hin hi).2]
    obtain ⟨hx, hy⟩ := hg.2.2.2 n hn'
    obtain ⟨hcX, hcY⟩ := candidate_greedy.2.2.2 n hn'
    rw [hu] at hx
    have hxx : X n = xSeq n := hx.unique hcX
    rw [hu, hf, hxx] at hy
    exact ⟨hxx, hy.unique hcY⟩

private theorem final_difference {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) (n : ℕ)
    (hn : 1 ≤ n) : A003144 (n + 1) - A003144 n = Y (n + 1) - Y n - 1 := by
  rw [(agree h (n+1) (by omega)).2, (agree h n hn).2]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [A003144, Nat.add_sub_cancel, zero_nth, ySeq, seq, pos_step]
  generalize trib i = c
  fin_cases c <;> simp [ga, gy] <;> omega

end OMA.A276788

theorem OMA.solution : type_of% @OMA.S_oeis_a276788.main := by
  intro X Y h n hn
  exact OMA.A276788.final_difference h n hn
