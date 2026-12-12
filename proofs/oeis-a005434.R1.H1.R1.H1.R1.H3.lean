import OMAReductions.R_oeis_a005434_R1_H1_R1_H1_R1

/-! This group is checked by forcing equality classes and validating the binary witnesses. -/
open Finset

private def encode : (p : ℕ) → (Fin p → Bool) → ℕ
  | 0, _ => 0
  | p+1, w => Nat.bit (w 0) (encode p (fun i => w i.succ))

private theorem encode_lt (p : ℕ) (w : Fin p → Bool) : encode p w < 2 ^ p := by
  induction p with
  | zero => simp [encode]
  | succ p ih =>
    have hb := ih (fun i => w i.succ)
    rw [encode, pow_succ]
    cases w 0 <;> simp [Nat.bit] <;> omega

private theorem encode_bit (p : ℕ) (w : Fin p → Bool) (i : Fin p) :
    (encode p w).testBit i = w i := by
  induction p with
  | zero => exact Fin.elim0 i
  | succ p ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [encode]
    · simpa [encode, Fin.val_succ, Nat.testBit_bit_succ] using ih (fun i => w i.succ) j

private theorem equal_prefix {a b l : ℕ} : a % 2 ^ l = b % 2 ^ l ↔
    ∀ j < l, a.testBit j = b.testBit j := by
  constructor
  · intro h j hj
    simpa [Nat.testBit_mod_two_pow, hj] using congrArg (fun x : ℕ => x.testBit j) h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < l
    · simp [Nat.testBit_mod_two_pow, hj, h j hj]
    · simp [Nat.testBit_mod_two_pow, hj]

private def repeated (p m : ℕ) : ℕ := m ||| (m <<< p)

private theorem repeated_bit {p m : ℕ} (hp : 0 < p) (hm : m < 2^p) {j : ℕ}
    (hj : j < p) (n : ℕ) :
    ((repeated p m) >>> (n % p)).testBit j = m.testBit ((j+n)%p) := by
  rw [Nat.testBit_shiftRight, repeated, Nat.testBit_or, Nat.testBit_shiftLeft,
    ← Nat.add_mod_mod]
  let k := j + n % p
  rw [Nat.add_comm (n%p) j]
  change (m.testBit k || decide (k ≥ p) && m.testBit (k-p)) = m.testBit (k%p)
  have hk : k < 2*p := by dsimp [k]; have := Nat.mod_lt n hp; omega
  by_cases h : k < p
  · simp [Nat.mod_eq_of_lt h, show ¬ p ≤ k by omega]
  · have he : k % p = k - p := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have hz : m.testBit k = false :=
      Nat.testBit_eq_false_of_lt (hm.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    have hkp : p ≤ k := by omega
    simp [he, hkp, hz]

private def cyclic (p : ℕ) (b : Fin p → Bool) (j : ℕ) : Bool :=
  if hp : 0 < p then b ⟨j%p, Nat.mod_lt j hp⟩ else false

private def isPrimitive (p m : ℕ) : Bool :=
  let b := repeated p m
  let mask := 2 ^ p
  (List.range (p-1)).all fun s => (b >>> (s+1)) % mask != m

private theorem primitive_code {p m : ℕ} (hp : 0 < p) (hm : m < 2^p) :
    isPrimitive p m = true ↔
      ∀ t : Fin p, 0 < t.val → ∃ i : Fin p,
        cyclic p (fun j : Fin p => m.testBit j.val) i ≠ cyclic p (fun j : Fin p => m.testBit j.val) (i.val+t.val) := by
  have same (s : ℕ) :
      (repeated p m >>> s) % 2^p = m ↔
        ∀ j < p, (repeated p m >>> s).testBit j = m.testBit j := by
    simpa only [Nat.mod_eq_of_lt hm] using (equal_prefix (a := repeated p m >>> s) (b := m) (l := p))
  simp only [isPrimitive, List.all_eq_true, List.mem_range, bne_iff_ne]
  constructor
  · intro h t ht
    have hbad := h (t.val-1) (by have := t.isLt; omega)
    rw [show t.val-1+1 = t.val by omega] at hbad
    change ¬ (repeated p m >>> t.val) % 2^p = m at hbad
    rw [same] at hbad
    push Not at hbad
    obtain ⟨j, hlt, hne⟩ := hbad
    have eq := repeated_bit hp hm hlt t.val
    rw [Nat.mod_eq_of_lt t.isLt] at eq
    rw [eq] at hne
    exact ⟨⟨j,hlt⟩, by simpa [cyclic,hp,Nat.mod_eq_of_lt hlt,ne_comm] using hne⟩
  · intro h s hs hsAll
    let t : Fin p := ⟨s+1,by omega⟩
    obtain ⟨i, hi⟩ := h t (by simp [t])
    have he := (same (s+1)).mp hsAll i.val i.isLt
    have eq := repeated_bit hp hm i.isLt (s+1)
    rw [Nat.mod_eq_of_lt (by omega : s+1 < p)] at eq
    rw [eq] at he
    have hm' : i.val % p = i.val := Nat.mod_eq_of_lt i.isLt
    exact hi (by simpa [cyclic,hp,hm',t] using he.symm)

private def overlapCode (p r m : ℕ) :=
  encode (p-1) fun i =>
    let l := i.val+1
    let modulus := 2 ^ l
    decide ((repeated p m >>> ((r+p-l)%p)) % modulus = m % modulus)

private def decode (p d : ℕ) : Finset ℕ :=
  (Ioo 0 p).filter fun l => d.testBit (l-1)

private theorem overlap_code {p r m : ℕ} (hp : 0 < p) (hm : m < 2^p) :
    decode p (overlapCode p r m) = (Ioo 0 p).filter fun l =>
      ∀ i : Fin p, i.val < l → cyclic p (fun j : Fin p => m.testBit j.val) i =
        cyclic p (fun j : Fin p => m.testBit j.val) (i.val + (r + p - l)) := by
  ext l
  by_cases hl : 0 < l ∧ l < p
  · let i : Fin (p-1) := ⟨l-1,by omega⟩
    have ei : i.val+1=l := by dsimp [i]; omega
    have e : (overlapCode p r m).testBit (l-1) =
        decide ((repeated p m >>> ((r+p-l)%p)) % 2^l = m % 2^l) := by
      unfold overlapCode
      rw [show l-1 = i.val from rfl, encode_bit, ei]
    simp only [decode, mem_filter, mem_Ioo, hl, true_and, e, decide_eq_true_eq, equal_prefix]
    constructor
    · intro h j hj
      have hw := h j.val hj
      rw [repeated_bit hp hm j.isLt] at hw
      simpa [cyclic, hp, Nat.mod_eq_of_lt j.isLt] using hw.symm
    · intro h j hj
      have hjp : j < p := by omega
      have hw := h ⟨j,hjp⟩ hj
      rw [repeated_bit hp hm hjp]
      simpa [cyclic, hp, Nat.mod_eq_of_lt hjp] using hw.symm
  · simp [decode, mem_filter, mem_Ioo, hl]

private abbrev primitive {p : ℕ} (w : Fin p → Bool) :=
  ∀ t : Fin p, 0 < t.val → ∃ i : Fin p,
    cyclic p w i ≠ cyclic p w (i.val+t.val)

private def borders {p : ℕ} (r : ℕ) (w : Fin p → Bool) :=
  (Ioo 0 p).filter fun l => ∀ i : Fin p, i.val < l →
    cyclic p w i = cyclic p w (i.val+(r+p-l))

private def blockCount (p r : ℕ) : ℕ :=
  (((univ : Finset (Fin p → Bool)).filter primitive).image (borders r)).card


-- Each equality component contains positions that a realizing block must
-- label identically. Reject a branch when it forces a forbidden comparison.
private abbrev Comparisons (p : ℕ) := List (Fin p × Fin p)
private abbrev Classes (p : ℕ) := Vector (Fin p) p

private abbrev ifEqual {p : ℕ} (w : Fin p → Bool) (edges : Comparisons p) : Prop :=
  ∀ e ∈ edges, w e.1 = w e.2

private def respects {p : ℕ} (w : Fin p → Bool) (c : Classes p) : Prop :=
  ∀ i j : Fin p, c.get i = c.get j → w i = w j

private def forced {p : ℕ} (c : Classes p) (edges : Comparisons p) : Bool :=
  edges.all fun e => c.get e.1 == c.get e.2

private theorem forced_sound {p : ℕ} {w : Fin p → Bool} {c : Classes p}
    (h : respects w c) {edges : Comparisons p} (hf : forced c edges = true) : ifEqual w edges := by
  intro e he
  exact h e.1 e.2 (beq_iff_eq.mp (List.all_eq_true.mp hf e he))

private def joinClasses {p : ℕ} (c : Classes p) (e : Fin p × Fin p) : Classes p :=
  c.map fun i => if i = c.get e.1 then c.get e.2 else i

private theorem join_sound {p : ℕ} {w : Fin p → Bool} {c : Classes p}
    (h : respects w c) {e : Fin p × Fin p} (he : w e.1 = w e.2) :
    respects w (joinClasses c e) := by
  have lift (j : Fin p) : ∃ i : Fin p, c.get i = (joinClasses c e).get j ∧ w i = w j := by
    by_cases hj : c.get j = c.get e.1
    · refine ⟨e.2, ?_, he.symm.trans (h j e.1 hj).symm⟩
      simp [joinClasses, hj]
    · exact ⟨j, by simp [joinClasses, hj], rfl⟩
  intro i j hj
  obtain ⟨a, ha, va⟩ := lift i
  obtain ⟨b, hb, vb⟩ := lift j
  exact va.symm.trans ((h a b (ha.trans (hj.trans hb.symm))).trans vb)

private theorem merge_sound {p : ℕ} {w : Fin p → Bool} {c : Classes p}
    (hc : respects w c) {edges : Comparisons p} (he : ifEqual w edges) :
    respects w (edges.foldl joinClasses c) := by
  induction edges generalizing c with
  | nil => exact hc
  | cons e edges ih =>
    exact ih (join_sound hc (he e (by simp))) (fun i hi => he i (by simp [hi]))

private def search {p : ℕ} (c : Classes p) (todo : List (ℕ × Comparisons p))
    (excluded : List (Comparisons p)) (selected : Finset ℕ) : Finset (Finset ℕ) :=
  if excluded.any (forced c) then ∅ else
    match todo with
    | [] => {selected}
    | (l, edges) :: tail =>
      let merged := if forced c edges then c else edges.foldl joinClasses c
      let included := search merged tail excluded (insert l selected)
      if forced c edges then included else included ∪ search c tail (edges :: excluded) selected
termination_by structural todo

private theorem search_sound {p : ℕ} (w : Fin p → Bool) (todo : List (ℕ × Comparisons p))
    (c : Classes p) (selected : Finset ℕ) (excluded : List (Comparisons p))
    (hc : respects w c) (hn : ∀ e ∈ excluded, ¬ ifEqual w e) :
    selected ∪ ((todo.filter fun e => decide (ifEqual w e.2)).map Prod.fst).toFinset ∈
      search c todo excluded selected := by
  have reject {xs : List (Comparisons p)} {g : Classes p} (hg : respects w g)
      (hx : ∀ e ∈ xs, ¬ ifEqual w e) : xs.any (forced g) = false := by
    cases eq : xs.any (forced g)
    · rfl
    · obtain ⟨e, he, hf⟩ := List.any_eq_true.mp eq
      exact False.elim (hx e he (forced_sound hg hf))
  induction todo generalizing c selected excluded with
  | nil => simp [search, reject hc hn]
  | cons head tail ih =>
    obtain ⟨l, edges⟩ := head
    rw [search, reject hc hn]
    simp only [Bool.false_eq_true, if_false]
    by_cases hd : ifEqual w edges
    · have hmerge : respects w (if forced c edges then c else edges.foldl joinClasses c) := by
        split <;> first | exact hc | exact merge_sound hc hd
      have h := ih _ (insert l selected) excluded hmerge hn
      have hlookup : selected ∪
          (((l, edges) :: tail).filter (fun e => decide (ifEqual w e.2)) |>.map Prod.fst).toFinset =
          insert l selected ∪ ((tail.filter (fun e => decide (ifEqual w e.2))).map Prod.fst).toFinset := by
        simp only [List.filter_cons, decide_eq_true hd, if_true, List.map_cons, List.toFinset_cons,
          insert_union, union_insert]
      rw [hlookup]
      by_cases hf : forced c edges = true
      · simpa only [hf, if_true] using h
      · simp only [hf] at h ⊢
        exact mem_union_left _ h
    · have hf : forced c edges = false := by
        cases h : forced c edges
        · rfl
        · exact False.elim (hd (forced_sound hc h))
      simp only [hf, Bool.false_eq_true, if_false, List.filter_cons, decide_eq_false hd]
      apply mem_union_right
      exact ih c selected (edges :: excluded) hc (by
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hd
        · exact hn e he)

private def tests {p : ℕ} (hp : 0 < p) (shift len : ℕ) : Comparisons p :=
  ((List.finRange p).filter fun i => decide (i.val < len)).map fun i =>
    (i, ⟨(i.val+shift)%p, Nat.mod_lt _ hp⟩)

private theorem tests_iff {p : ℕ} (hp : 0 < p) (shift len : ℕ) (w : Fin p → Bool) :
    ifEqual w (tests hp shift len) ↔
      ∀ i : Fin p, i.val < len → cyclic p w i = cyclic p w (i.val+shift) := by
  constructor
  · intro h i hi
    have hm : (i, ⟨(i.val+shift)%p, Nat.mod_lt _ hp⟩) ∈ tests hp shift len := by
      exact List.mem_map.mpr ⟨i, by simp [hi], rfl⟩
    simpa [cyclic, hp, Nat.mod_eq_of_lt i.isLt] using h _ hm
  · intro h e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    have hil : i.val < len := by simpa using (List.mem_filter.mp hi).2
    simpa [cyclic, hp, Nat.mod_eq_of_lt i.isLt] using h i hil

private def candidates {p : ℕ} (hp : 0 < p) (r : ℕ) :=
  ((List.range (p-1)).reverse).map fun i => (i+1, tests hp (r+p-(i+1)) (i+1))

private def forbidden {p : ℕ} (hp : 0 < p) :=
  ((List.range (p-1)).reverse).map fun i => tests hp (i+1) p

private def outputs {p : ℕ} (hp : 0 < p) (r : ℕ) :=
  search (Vector.ofFn id) (candidates hp r) (forbidden hp) ∅

private theorem upper_sound {p : ℕ} (hp : 0 < p) (r : ℕ) (w : Fin p → Bool)
    (hw : primitive w) : borders r w ∈ outputs hp r := by
  have bad : ∀ e ∈ forbidden hp, ¬ ifEqual w e := by
    intro e he h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    have hi' : i < p-1 := by simpa using hi
    let t : Fin p := ⟨i+1,by omega⟩
    obtain ⟨a, ha⟩ := hw t (by simp [t])
    exact ha ((tests_iff hp _ _ w).mp h a a.isLt)
  have us := search_sound w (candidates hp r) (Vector.ofFn id) ∅ (forbidden hp) (by
    intro i j h
    simpa using congrArg w h) bad
  change ∅ ∪ _ ∈ outputs hp r at us
  rw [empty_union] at us
  convert us using 1
  ext l
  simp only [borders, mem_filter, mem_Ioo, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq, candidates, List.mem_reverse, List.mem_range]
  constructor
  · rintro ⟨⟨hl, hlp⟩, h⟩
    refine ⟨(l, tests hp (r+p-l) l), ⟨⟨l-1, by omega, ?_⟩, (tests_iff hp _ _ w).mpr h⟩, rfl⟩
    rw [Nat.sub_add_cancel hl]
  · rintro ⟨_, ⟨⟨i, hi, rfl⟩, h⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, (tests_iff hp _ _ w).mp h⟩

-- Each entry gives an overlap mask and one primitive binary block realizing it.
private def witnesses : ℕ → ℕ → List (ℕ × ℕ)
  | 1, 0 => [(0, 0)]
  | 2, 0 => [(0, 2)]
  | 2, 1 => [(1, 2)]
  | 3, 0 => [(0, 4), (1, 2)]
  | 3, 1 => [(1, 2)]
  | 3, 2 => [(2, 2), (3, 4)]
  | 4, 1 => [(1, 2), (3, 4)]
  | 4, 2 => [(2, 2), (3, 4)]
  | 5, 0 => [(0, 16), (1, 2), (2, 18), (3, 4), (5, 10)]
  | 5, 1 => [(1, 2), (3, 4), (5, 18)]
  | 5, 2 => [(2, 2), (3, 4), (7, 8)]
  | 5, 3 => [(4, 4), (5, 2), (7, 8)]
  | 5, 4 => [(8, 8), (9, 2), (10, 10), (15, 16)]
  | 6, 0 => [(0, 32), (1, 2), (2, 34), (3, 4)]
  | 6, 1 => [(1, 2), (3, 4), (5, 34), (7, 8)]
  | 6, 2 => [(2, 2), (3, 4), (7, 8)]
  | 6, 3 => [(4, 4), (5, 2), (7, 8), (15, 16)]
  | 6, 4 => [(8, 8), (9, 2), (10, 10), (15, 16)]
  | 6, 5 => [(16, 16), (17, 2), (18, 22), (19, 4), (21, 10), (31, 32)]
  | 7, 0 => [
    (0, 64), (1, 2), (2, 66), (3, 4), (4, 68), (5, 34), (7, 8), (9, 18),
    (21, 42)]
  | 7, 1 => [(1, 2), (3, 4), (5, 66), (7, 8), (9, 34), (19, 36)]
  | 7, 3 => [(4, 4), (5, 2), (7, 8), (15, 16), (21, 74)]
  | 7, 4 => [(8, 8), (9, 2), (10, 10), (15, 16), (31, 32)]
  | 7, 5 => [(16, 16), (17, 2), (18, 18), (19, 4), (21, 10), (31, 32)]
  | 7, 6 => [(32, 32), (33, 2), (34, 34), (35, 4), (36, 36), (37, 18), (42, 42), (63, 64)]
  | 8, 1 => [(1, 2), (3, 4), (5, 130), (7, 8), (9, 66), (15, 16), (37, 146)]
  | 8, 2 => [(2, 2), (3, 4), (7, 8), (10, 138), (15, 16), (18, 82), (19, 132)]
  | 8, 5 => [(16, 16), (17, 2), (18, 18), (19, 4), (21, 10), (31, 32), (63, 64)]
  | 8, 6 => [(32, 32), (33, 2), (34, 38), (35, 4), (36, 36), (37, 18), (42, 42), (63, 64)]
  | 9, 0 => [
    (0, 256), (1, 2), (2, 258), (3, 4), (4, 260), (5, 130), (7, 8), (8, 264),
    (9, 66), (10, 330), (15, 16), (17, 34), (19, 68), (85, 170)]
  | 9, 3 => [(4, 4), (5, 2), (7, 8), (15, 16), (21, 266), (31, 32), (71, 264)]
  | 9, 4 => [(8, 8), (9, 2), (10, 10), (15, 16), (31, 32), (42, 298), (63, 64)]
  | 9, 6 => [
    (32, 32), (33, 2), (34, 34), (35, 4), (36, 36), (37, 18), (42, 42), (63, 64),
    (127, 128)]
  | 9, 7 => [
    (64, 64), (65, 2), (66, 66), (67, 4), (68, 68), (69, 34), (71, 8), (73, 18),
    (85, 42), (127, 128)]
  | 9, 8 => [
    (128, 128), (129, 2), (130, 130), (131, 4), (132, 132), (133, 66), (135, 8), (136, 136),
    (137, 34), (146, 182), (147, 36), (170, 170), (255, 256)]
  | 10, 1 => [
    (1, 2), (3, 4), (5, 514), (7, 8), (9, 258), (15, 16), (17, 130), (19, 260),
    (21, 650), (31, 32), (69, 546), (71, 136), (147, 292)]
  | 10, 2 => [
    (2, 2), (3, 4), (7, 8), (10, 522), (15, 16), (18, 274), (19, 516), (31, 32),
    (34, 162), (35, 260)]
  | 10, 3 => [
    (4, 4), (5, 2), (7, 8), (15, 16), (21, 522), (31, 32), (36, 548), (37, 274),
    (63, 64), (69, 162), (71, 520)]
  | 10, 4 => [(8, 8), (9, 2), (10, 10), (15, 16), (31, 32), (42, 554), (63, 64), (73, 274)]
  | 10, 5 => [
    (16, 16), (17, 2), (18, 18), (19, 4), (21, 10), (31, 32), (63, 64), (85, 554),
    (127, 128), (147, 548)]
  | 10, 6 => [
    (32, 32), (33, 2), (34, 34), (35, 4), (36, 36), (37, 18), (42, 42), (63, 64),
    (127, 128)]
  | 11, 0 => [
    (0, 1024), (1, 2), (2, 1026), (3, 4), (4, 1028), (5, 514), (7, 8), (8, 1032),
    (9, 258), (10, 1290), (15, 16), (16, 1040), (17, 130), (18, 1202), (19, 260), (21, 650),
    (31, 32), (33, 66), (35, 132), (37, 594), (68, 1092), (69, 546), (71, 136), (146, 1170),
    (147, 292), (341, 682)]
  | 11, 1 => [
    (1, 2), (3, 4), (5, 1026), (7, 8), (9, 514), (15, 16), (17, 258), (19, 516),
    (21, 1290), (31, 32), (33, 130), (35, 260), (67, 132), (71, 264), (137, 546), (293, 1170)]
  | 11, 3 => [
    (4, 4), (5, 2), (7, 8), (15, 16), (21, 1034), (31, 32), (36, 1060), (37, 530),
    (63, 64), (68, 580), (69, 290), (71, 1032), (85, 1322), (135, 520), (271, 528)]
  | 11, 4 => [
    (8, 8), (9, 2), (10, 10), (15, 16), (31, 32), (42, 1066), (63, 64), (73, 530),
    (127, 128), (137, 290), (271, 1040)]
  | 12, 1 => [
    (1, 2), (3, 4), (5, 2050), (7, 8), (9, 1026), (15, 16), (17, 514), (19, 1028),
    (21, 2570), (31, 32), (33, 258), (35, 516), (37, 2322), (63, 64), (133, 2114), (135, 264)]
  | 12, 2 => [
    (2, 2), (3, 4), (7, 8), (10, 2058), (15, 16), (18, 1042), (19, 2052), (31, 32),
    (34, 610), (35, 1028), (42, 2602), (63, 64), (66, 322), (67, 516), (71, 1032), (266, 2378),
    (271, 528)]
  | 12, 9 => [
    (256, 256), (257, 2), (258, 258), (259, 4), (260, 268), (261, 138), (263, 8), (264, 264),
    (265, 66), (266, 330), (271, 16), (273, 34), (275, 68), (292, 292), (293, 146), (341, 170),
    (511, 512), (1023, 1024)]
  | 12, 10 => [
    (512, 512), (513, 2), (514, 514), (515, 4), (516, 516), (517, 258), (519, 8), (520, 536),
    (521, 162), (522, 666), (527, 16), (528, 528), (529, 66), (530, 594), (531, 132), (533, 330),
    (546, 614), (547, 68), (585, 146), (682, 682), (1023, 1024)]
  | 13, 0 => [
    (0, 4096), (1, 2), (2, 4098), (3, 4), (4, 4100), (5, 2050), (7, 8), (8, 4104),
    (9, 1026), (10, 5130), (15, 16), (16, 4112), (17, 514), (18, 4626), (19, 1028), (21, 2570),
    (31, 32), (32, 4128), (33, 258), (34, 4386), (35, 516), (36, 4644), (37, 2322), (42, 5418),
    (63, 64), (65, 130), (67, 260), (69, 2210), (71, 520), (132, 4228), (133, 2114), (135, 264),
    (273, 546), (275, 1092), (585, 1170), (1365, 2730)]
  | 13, 7 => [
    (64, 64), (65, 2), (66, 66), (67, 4), (68, 68), (69, 34), (71, 8), (73, 18),
    (85, 42), (127, 128), (255, 256), (341, 4266), (511, 512), (585, 2194), (1095, 4232)]
  | 13, 8 => [
    (128, 128), (129, 2), (130, 130), (131, 4), (132, 132), (133, 66), (135, 8), (136, 136),
    (137, 34), (146, 146), (147, 36), (170, 170), (255, 256), (511, 512), (682, 4778), (1023, 1024),
    (1171, 4388)]
  | 14, 5 => [
    (16, 16), (17, 2), (18, 18), (19, 4), (21, 10), (31, 32), (63, 64), (85, 8234),
    (127, 128), (146, 4242), (147, 8228), (255, 256), (273, 2082), (275, 4164), (341, 10410), (511, 512),
    (529, 1090), (531, 2180), (533, 5450), (1045, 2698), (1055, 8224)]
  | 14, 6 => [
    (32, 32), (33, 2), (34, 34), (35, 4), (36, 36), (37, 18), (42, 42), (63, 64),
    (127, 128), (170, 8362), (255, 256), (292, 8484), (293, 4242), (511, 512), (546, 2594), (547, 4164),
    (1059, 2180)]
  | 15, 3 => [
    (4, 4), (5, 2), (7, 8), (15, 16), (21, 16394), (31, 32), (36, 16420), (37, 8210),
    (63, 64), (68, 8260), (69, 4130), (71, 16392), (85, 20522), (127, 128), (132, 4484), (133, 2370),
    (135, 8200), (255, 256), (260, 2308), (261, 1154), (263, 4104), (271, 8208), (341, 21674), (519, 2056),
    (527, 4112), (1039, 2064), (1055, 4128)]
  | 15, 4 => [
    (8, 8), (9, 2), (10, 10), (15, 16), (31, 32), (42, 16426), (63, 64), (73, 8210),
    (127, 128), (136, 16520), (137, 4130), (170, 20650), (255, 256), (264, 8968), (265, 2626), (266, 11082),
    (271, 16400), (511, 512), (521, 1154), (527, 8208), (1039, 4112), (1055, 8224), (2079, 4128)]
  | 16, 1 => [
    (1, 2), (3, 4), (5, 32770), (7, 8), (9, 16386), (15, 16), (17, 8194), (19, 16388),
    (21, 40970), (31, 32), (33, 4098), (35, 8196), (37, 36882), (63, 64), (65, 2050), (67, 4100),
    (69, 34850), (71, 8200), (73, 18450), (85, 43050), (127, 128), (129, 1026), (131, 2052), (133, 33858),
    (135, 4104), (137, 17442), (147, 18468), (255, 256), (517, 33026), (519, 1032), (527, 2064), (533, 42314),
    (1041, 8322), (1043, 16644), (1045, 41610), (1055, 2080), (2115, 4228), (2119, 8456), (9363, 18724)]
  | 16, 2 => [
    (2, 2), (3, 4), (7, 8), (10, 32778), (15, 16), (18, 16402), (19, 32772), (31, 32),
    (34, 8226), (35, 16388), (42, 41002), (63, 64), (66, 4162), (67, 8196), (71, 16392), (127, 128),
    (130, 2178), (131, 4100), (135, 8200), (146, 18578), (147, 36900), (170, 43178), (255, 256), (258, 1282),
    (259, 2052), (263, 4104), (266, 38218), (271, 8208), (275, 34884), (1034, 34058), (1039, 2064), (1055, 4128),
    (2082, 10402), (2083, 16644), (4231, 8456)]
  | 17, 0 => [
    (0, 65536), (1, 2), (2, 65538), (3, 4), (4, 65540), (5, 32770), (7, 8), (8, 65544),
    (9, 16386), (10, 81930), (15, 16), (16, 65552), (17, 8194), (18, 73746), (19, 16388), (21, 40970),
    (31, 32), (32, 65568), (33, 4098), (34, 69666), (35, 8196), (36, 73764), (37, 36882), (42, 86058),
    (63, 64), (64, 65600), (65, 2050), (66, 67778), (67, 4100), (68, 69700), (69, 34850), (71, 8200),
    (73, 18450), (85, 43050), (127, 128), (128, 65664), (129, 1026), (130, 66690), (131, 2052), (132, 67716),
    (133, 33858), (135, 4104), (136, 69768), (137, 17442), (146, 75154), (147, 18468), (170, 87210), (255, 256),
    (257, 514), (259, 1028), (261, 33410), (263, 2056), (265, 16962), (271, 4112), (293, 37522), (516, 66052),
    (517, 33026), (519, 1032), (527, 2064), (533, 42314), (1040, 66576), (1041, 8322), (1042, 76978), (1043, 16644),
    (1045, 41610), (1055, 2080), (2114, 67650), (2115, 4228), (2119, 8456), (4369, 8738), (4371, 17476), (9362, 74898),
    (9363, 18724), (21845, 43690)]
  | _, _ => []

private def table (p r : ℕ) : Finset (Finset ℕ) :=
  ((witnesses p r).map fun e => decode p e.1).toFinset

private def validWitnesses (p r : ℕ) : Bool :=
  (witnesses p r).all fun e =>
    decide (e.2 < 2^p) && (isPrimitive p e.2 && (overlapCode p r e.2 == e.1))


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check1_0 : validWitnesses 1 0 = true ∧
    outputs (p := 1) (by decide) 0 ⊆ table 1 0 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check2_0 : validWitnesses 2 0 = true ∧
    outputs (p := 2) (by decide) 0 ⊆ table 2 0 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check2_1 : validWitnesses 2 1 = true ∧
    outputs (p := 2) (by decide) 1 ⊆ table 2 1 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check3_0 : validWitnesses 3 0 = true ∧
    outputs (p := 3) (by decide) 0 ⊆ table 3 0 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check3_1 : validWitnesses 3 1 = true ∧
    outputs (p := 3) (by decide) 1 ⊆ table 3 1 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check3_2 : validWitnesses 3 2 = true ∧
    outputs (p := 3) (by decide) 2 ⊆ table 3 2 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check4_1 : validWitnesses 4 1 = true ∧
    outputs (p := 4) (by decide) 1 ⊆ table 4 1 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check4_2 : validWitnesses 4 2 = true ∧
    outputs (p := 4) (by decide) 2 ⊆ table 4 2 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check5_0 : validWitnesses 5 0 = true ∧
    outputs (p := 5) (by decide) 0 ⊆ table 5 0 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check5_1 : validWitnesses 5 1 = true ∧
    outputs (p := 5) (by decide) 1 ⊆ table 5 1 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check5_2 : validWitnesses 5 2 = true ∧
    outputs (p := 5) (by decide) 2 ⊆ table 5 2 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check5_3 : validWitnesses 5 3 = true ∧
    outputs (p := 5) (by decide) 3 ⊆ table 5 3 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check5_4 : validWitnesses 5 4 = true ∧
    outputs (p := 5) (by decide) 4 ⊆ table 5 4 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check6_0 : validWitnesses 6 0 = true ∧
    outputs (p := 6) (by decide) 0 ⊆ table 6 0 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check6_1 : validWitnesses 6 1 = true ∧
    outputs (p := 6) (by decide) 1 ⊆ table 6 1 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check6_2 : validWitnesses 6 2 = true ∧
    outputs (p := 6) (by decide) 2 ⊆ table 6 2 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check6_3 : validWitnesses 6 3 = true ∧
    outputs (p := 6) (by decide) 3 ⊆ table 6 3 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check6_4 : validWitnesses 6 4 = true ∧
    outputs (p := 6) (by decide) 4 ⊆ table 6 4 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check6_5 : validWitnesses 6 5 = true ∧
    outputs (p := 6) (by decide) 5 ⊆ table 6 5 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check7_0 : validWitnesses 7 0 = true ∧
    outputs (p := 7) (by decide) 0 ⊆ table 7 0 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check7_1 : validWitnesses 7 1 = true ∧
    outputs (p := 7) (by decide) 1 ⊆ table 7 1 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check7_3 : validWitnesses 7 3 = true ∧
    outputs (p := 7) (by decide) 3 ⊆ table 7 3 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check7_4 : validWitnesses 7 4 = true ∧
    outputs (p := 7) (by decide) 4 ⊆ table 7 4 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check7_5 : validWitnesses 7 5 = true ∧
    outputs (p := 7) (by decide) 5 ⊆ table 7 5 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check7_6 : validWitnesses 7 6 = true ∧
    outputs (p := 7) (by decide) 6 ⊆ table 7 6 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check8_1 : validWitnesses 8 1 = true ∧
    outputs (p := 8) (by decide) 1 ⊆ table 8 1 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check8_2 : validWitnesses 8 2 = true ∧
    outputs (p := 8) (by decide) 2 ⊆ table 8 2 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check8_5 : validWitnesses 8 5 = true ∧
    outputs (p := 8) (by decide) 5 ⊆ table 8 5 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check8_6 : validWitnesses 8 6 = true ∧
    outputs (p := 8) (by decide) 6 ⊆ table 8 6 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check9_0 : validWitnesses 9 0 = true ∧
    outputs (p := 9) (by decide) 0 ⊆ table 9 0 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check9_3 : validWitnesses 9 3 = true ∧
    outputs (p := 9) (by decide) 3 ⊆ table 9 3 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check9_4 : validWitnesses 9 4 = true ∧
    outputs (p := 9) (by decide) 4 ⊆ table 9 4 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check9_6 : validWitnesses 9 6 = true ∧
    outputs (p := 9) (by decide) 6 ⊆ table 9 6 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check9_7 : validWitnesses 9 7 = true ∧
    outputs (p := 9) (by decide) 7 ⊆ table 9 7 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check9_8 : validWitnesses 9 8 = true ∧
    outputs (p := 9) (by decide) 8 ⊆ table 9 8 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check10_1 : validWitnesses 10 1 = true ∧
    outputs (p := 10) (by decide) 1 ⊆ table 10 1 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check10_2 : validWitnesses 10 2 = true ∧
    outputs (p := 10) (by decide) 2 ⊆ table 10 2 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check10_3 : validWitnesses 10 3 = true ∧
    outputs (p := 10) (by decide) 3 ⊆ table 10 3 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check10_4 : validWitnesses 10 4 = true ∧
    outputs (p := 10) (by decide) 4 ⊆ table 10 4 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check10_5 : validWitnesses 10 5 = true ∧
    outputs (p := 10) (by decide) 5 ⊆ table 10 5 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check10_6 : validWitnesses 10 6 = true ∧
    outputs (p := 10) (by decide) 6 ⊆ table 10 6 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check11_0 : validWitnesses 11 0 = true ∧
    outputs (p := 11) (by decide) 0 ⊆ table 11 0 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check11_1 : validWitnesses 11 1 = true ∧
    outputs (p := 11) (by decide) 1 ⊆ table 11 1 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check11_3 : validWitnesses 11 3 = true ∧
    outputs (p := 11) (by decide) 3 ⊆ table 11 3 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check11_4 : validWitnesses 11 4 = true ∧
    outputs (p := 11) (by decide) 4 ⊆ table 11 4 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check12_1 : validWitnesses 12 1 = true ∧
    outputs (p := 12) (by decide) 1 ⊆ table 12 1 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check12_2 : validWitnesses 12 2 = true ∧
    outputs (p := 12) (by decide) 2 ⊆ table 12 2 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check12_9 : validWitnesses 12 9 = true ∧
    outputs (p := 12) (by decide) 9 ⊆ table 12 9 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check12_10 : validWitnesses 12 10 = true ∧
    outputs (p := 12) (by decide) 10 ⊆ table 12 10 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check13_0 : validWitnesses 13 0 = true ∧
    outputs (p := 13) (by decide) 0 ⊆ table 13 0 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check13_7 : validWitnesses 13 7 = true ∧
    outputs (p := 13) (by decide) 7 ⊆ table 13 7 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check13_8 : validWitnesses 13 8 = true ∧
    outputs (p := 13) (by decide) 8 ⊆ table 13 8 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check14_5 : validWitnesses 14 5 = true ∧
    outputs (p := 14) (by decide) 5 ⊆ table 14 5 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check14_6 : validWitnesses 14 6 = true ∧
    outputs (p := 14) (by decide) 6 ⊆ table 14 6 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check15_3 : validWitnesses 15 3 = true ∧
    outputs (p := 15) (by decide) 3 ⊆ table 15 3 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check15_4 : validWitnesses 15 4 = true ∧
    outputs (p := 15) (by decide) 4 ⊆ table 15 4 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check16_1 : validWitnesses 16 1 = true ∧
    outputs (p := 16) (by decide) 1 ⊆ table 16 1 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check16_2 : validWitnesses 16 2 = true ∧
    outputs (p := 16) (by decide) 2 ⊆ table 16 2 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 30000 in
private theorem check17_0 : validWitnesses 17 0 = true ∧
    outputs (p := 17) (by decide) 0 ⊆ table 17 0 := by
  decide +kernel

private def lengths : Finset ℕ := {5, 6, 13, 14, 17, 18, 21, 22, 25, 26, 33, 34}

private theorem verified {n p : ℕ} (hn : n ∈ lengths) (hp : 0 < p) (hsize : p ≤ n/2) :
    validWitnesses p (n%p) = true ∧ outputs hp (n%p) ⊆ table p (n%p) := by
  simp only [lengths, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have bound : p ≤ 2 := hsize
    interval_cases p
    · exact check1_0
    · exact check2_1
  · have bound : p ≤ 3 := hsize
    interval_cases p
    · exact check1_0
    · exact check2_0
    · exact check3_0
  · have bound : p ≤ 6 := hsize
    interval_cases p
    · exact check1_0
    · exact check2_1
    · exact check3_1
    · exact check4_1
    · exact check5_3
    · exact check6_1
  · have bound : p ≤ 7 := hsize
    interval_cases p
    · exact check1_0
    · exact check2_0
    · exact check3_2
    · exact check4_2
    · exact check5_4
    · exact check6_2
    · exact check7_0
  · have bound : p ≤ 8 := hsize
    interval_cases p
    · exact check1_0
    · exact check2_1
    · exact check3_2
    · exact check4_1
    · exact check5_2
    · exact check6_5
    · exact check7_3
    · exact check8_1
  · have bound : p ≤ 9 := hsize
    interval_cases p
    · exact check1_0
    · exact check2_0
    · exact check3_0
    · exact check4_2
    · exact check5_3
    · exact check6_0
    · exact check7_4
    · exact check8_2
    · exact check9_0
  · have bound : p ≤ 10 := hsize
    interval_cases p
    · exact check1_0
    · exact check2_1
    · exact check3_0
    · exact check4_1
    · exact check5_1
    · exact check6_3
    · exact check7_0
    · exact check8_5
    · exact check9_3
    · exact check10_1
  · have bound : p ≤ 11 := hsize
    interval_cases p
    · exact check1_0
    · exact check2_0
    · exact check3_1
    · exact check4_2
    · exact check5_2
    · exact check6_4
    · exact check7_1
    · exact check8_6
    · exact check9_4
    · exact check10_2
    · exact check11_0
  · have bound : p ≤ 12 := hsize
    interval_cases p
    · exact check1_0
    · exact check2_1
    · exact check3_1
    · exact check4_1
    · exact check5_0
    · exact check6_1
    · exact check7_4
    · exact check8_1
    · exact check9_7
    · exact check10_5
    · exact check11_3
    · exact check12_1
  · have bound : p ≤ 13 := hsize
    interval_cases p
    · exact check1_0
    · exact check2_0
    · exact check3_2
    · exact check4_2
    · exact check5_1
    · exact check6_2
    · exact check7_5
    · exact check8_2
    · exact check9_8
    · exact check10_6
    · exact check11_4
    · exact check12_2
    · exact check13_0
  · have bound : p ≤ 16 := hsize
    interval_cases p
    · exact check1_0
    · exact check2_1
    · exact check3_0
    · exact check4_1
    · exact check5_3
    · exact check6_3
    · exact check7_5
    · exact check8_1
    · exact check9_6
    · exact check10_3
    · exact check11_0
    · exact check12_9
    · exact check13_7
    · exact check14_5
    · exact check15_3
    · exact check16_1
  · have bound : p ≤ 17 := hsize
    interval_cases p
    · exact check1_0
    · exact check2_0
    · exact check3_1
    · exact check4_2
    · exact check5_4
    · exact check6_4
    · exact check7_6
    · exact check8_2
    · exact check9_7
    · exact check10_4
    · exact check11_1
    · exact check12_10
    · exact check13_8
    · exact check14_6
    · exact check15_4
    · exact check16_2
    · exact check17_0
private theorem table_exact {n p : ℕ} (hn : n ∈ lengths) (hp : 0 < p) (hsize : p ≤ n/2) :
    (((univ : Finset (Fin p → Bool)).filter primitive).image (borders (n%p))) = table p (n%p) := by
  obtain ⟨hlo, hhi⟩ := verified hn hp hsize
  apply subset_antisymm
  · intro s hs
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hs
    exact hhi (upper_sound hp (n%p) w (mem_filter.mp hw).2)
  · intro s hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    have h := List.all_eq_true.mp hlo e he
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨hword, hprimitive, hcode⟩ := h
    refine mem_image.mpr ⟨fun i : Fin p => e.2.testBit i.val, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, (primitive_code hp hword).1 hprimitive⟩
    · rw [← hcode]
      exact (overlap_code hp hword).symm


private def totalBlocks (n : ℕ) := ∑ p ∈ Icc 1 (n/2), blockCount p (n%p)
private def totalTable (n : ℕ) := ∑ p ∈ Icc 1 (n/2), (table p (n%p)).card

private theorem total_eq {n : ℕ} (hn : n ∈ lengths) : totalBlocks n = totalTable n := by
  apply sum_congr rfl
  intro p hp
  obtain ⟨hp0, hsize⟩ := mem_Icc.mp hp
  exact congrArg Finset.card (table_exact hn (by omega : 0 < p) hsize)

theorem OMA.solution : OMA.R_oeis_a005434_R1_H1_R1_H1_R1.H3 := by
  change ∀ k : ℕ, k < 12 → k % 4 = 2 →
    (totalBlocks (2*k+2) : ℤ) - totalBlocks (2*k+1) <
      (totalBlocks (2*k+14) : ℤ) - totalBlocks (2*k+13)
  intro k hk hrem
  interval_cases k <;> norm_num at hrem
  · rw [total_eq (by decide : 6 ∈ lengths), total_eq (by decide : 5 ∈ lengths), total_eq (by decide : 18 ∈ lengths), total_eq (by decide : 17 ∈ lengths)]
    decide +kernel
  · rw [total_eq (by decide : 14 ∈ lengths), total_eq (by decide : 13 ∈ lengths), total_eq (by decide : 26 ∈ lengths), total_eq (by decide : 25 ∈ lengths)]
    decide +kernel
  · rw [total_eq (by decide : 22 ∈ lengths), total_eq (by decide : 21 ∈ lengths), total_eq (by decide : 34 ∈ lengths), total_eq (by decide : 33 ∈ lengths)]
    decide +kernel
