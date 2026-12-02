import OMAStatements.S_oeis_a005685

-- Problem: A005685: Number of Twopins positions.
-- Credit: @nishanth83 (Nishanth Ulhas Nair)
-- Proof of Plouffe's conjectured generating function, following R. K. Guy,
-- Anyone for Twopins?, The Mathematical Gardner (1981): a(n) = (t(n) + s(n)) / 2, where t counts
-- all admissible rows and s the symmetric ones; both satisfy linear recurrences whose
-- characteristic polynomials multiply to the denominator of the generating function.

namespace TwopinsProof

/-- forbidden factors: `*0*` and `*00*` -/
abbrev p1 : List Bool := [true, false, true]
abbrev p2 : List Bool := [true, false, false, true]

def Avoid (l : List Bool) : Prop := ¬ p1 <:+: l ∧ ¬ p2 <:+: l

instance : DecidablePred Avoid := fun l => by unfold Avoid; infer_instance

def Ends (l : List Bool) : Prop := l.getLast? = some true

instance : DecidablePred Ends := fun l => by unfold Ends; infer_instance

/-- all lists of length `n` -/
def W : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (W n).map ⟨List.cons true, List.cons_injective⟩ ∪
      (W n).map ⟨List.cons false, List.cons_injective⟩

lemma mem_W {n : ℕ} {l : List Bool} : l ∈ W n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [W]
  | succ n ih =>
    rcases l with _ | ⟨b, l⟩
    · simp [W]
    · cases b <;> simp [W, ih]

lemma card_filter_succ (n : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    ((W (n + 1)).filter P).card =
      ((W n).filter (fun l => P (true :: l))).card +
        ((W n).filter (fun l => P (false :: l))).card := by
  rw [W, Finset.filter_union, Finset.card_union_of_disjoint]
  · simp [Finset.filter_map, Finset.card_map]
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk] at hx hx'
    obtain ⟨⟨a, -, rfl⟩, -⟩ := hx
    obtain ⟨⟨b, -, h⟩, -⟩ := hx'
    simp at h

lemma card_filter_or {S : Finset (List Bool)} (A B : List Bool → Prop) [DecidablePred A]
    [DecidablePred B] (h : ∀ l ∈ S, ¬ (A l ∧ B l)) :
    (S.filter (fun l => A l ∨ B l)).card = (S.filter A).card + (S.filter B).card := by
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_filter] at hx hx'
  exact h x hx.1 ⟨hx.2, hx'.2⟩

/-! cons lemmas -/

lemma avoid_cons_false (l : List Bool) : Avoid (false :: l) ↔ Avoid l := by
  simp [Avoid, List.infix_cons_iff]

lemma avoid_cons_true (l : List Bool) :
    Avoid (true :: l) ↔ Avoid l ∧ ¬ [false, true] <+: l ∧ ¬ [false, false, true] <+: l := by
  simp only [Avoid, List.infix_cons_iff, List.cons_prefix_cons, true_and]
  tauto

lemma ends_cons {b : Bool} {l : List Bool} (hl : l ≠ []) : Ends (b :: l) ↔ Ends l := by
  obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  simp [Ends]

lemma states (l : List Bool) (hl : Ends l) :
    [true] <+: l ∨ [false, true] <+: l ∨ [false, false, true] <+: l ∨
      [false, false, false] <+: l := by
  match l, hl with
  | [], h => simp [Ends] at h
  | true :: _, _ => simp
  | [false], h => simp [Ends] at h
  | false :: true :: _, _ => simp
  | [false, false], h => simp [Ends] at h
  | false :: false :: true :: _, _ => simp
  | false :: false :: false :: _, _ => simp

lemma excl {p q l : List Bool} (hp : p <+: l) (hq : q <+: l) (hle : p.length ≤ q.length)
    (hpq : ¬ p <+: q) : False :=
  hpq (List.prefix_of_prefix_length_le hp hq hle)

/-! counts of all admissible lists, by how they start -/

def cnt (n : ℕ) (s : List Bool) : ℕ :=
  ((W n).filter fun l => Avoid l ∧ Ends l ∧ s <+: l).card

lemma ne_nil_of_mem {n : ℕ} {l : List Bool} (hn : 1 ≤ n) (h : l ∈ W n) : l ≠ [] := by
  rw [mem_W] at h; rintro rfl; simp at h; omega

lemma cnt_T (n : ℕ) (hn : 1 ≤ n) :
    cnt (n + 1) [true] = cnt n [true] + cnt n [false, false, false] := by
  unfold cnt
  rw [card_filter_succ]
  have h0 : (W n).filter (fun l => Avoid (false :: l) ∧ Ends (false :: l) ∧
      [true] <+: false :: l) = ∅ := by
    ext l; simp
  have hd : ∀ l ∈ W n, ¬ ((Avoid l ∧ Ends l ∧ [true] <+: l) ∧
      (Avoid l ∧ Ends l ∧ [false, false, false] <+: l)) := by
    intro l _ ⟨⟨_, _, h⟩, ⟨_, _, h'⟩⟩
    exact excl h h' (by simp) (by decide)
  rw [h0, Finset.card_empty, add_zero, ← card_filter_or _ _ hd]
  congr 1
  apply Finset.filter_congr
  intro l hl
  rw [avoid_cons_true, ends_cons (ne_nil_of_mem hn hl)]
  have := states l
  constructor
  · rintro ⟨⟨ha, h1, h2⟩, he, -⟩
    rcases this he with h | h | h | h
    · exact Or.inl ⟨ha, he, h⟩
    · exact absurd h h1
    · exact absurd h h2
    · exact Or.inr ⟨ha, he, h⟩
  · rintro (⟨ha, he, h⟩ | ⟨ha, he, h⟩)
    · exact ⟨⟨ha, fun h' => excl h h' (by simp) (by decide),
        fun h' => excl h h' (by simp) (by decide)⟩, he, by simp⟩
    · exact ⟨⟨ha, fun h' => excl h' h (by simp) (by decide),
        fun h' => excl h' h (by simp) (by decide)⟩, he, by simp⟩

lemma cnt_F1 (n : ℕ) (hn : 1 ≤ n) : cnt (n + 1) [false, true] = cnt n [true] := by
  unfold cnt
  rw [card_filter_succ]
  have h0 : (W n).filter (fun l => Avoid (true :: l) ∧ Ends (true :: l) ∧
      [false, true] <+: true :: l) = ∅ := by
    ext l; simp
  rw [h0, Finset.card_empty, zero_add]
  congr 1
  apply Finset.filter_congr
  intro l hl
  rw [avoid_cons_false, ends_cons (ne_nil_of_mem hn hl)]
  simp

lemma cnt_F2 (n : ℕ) (hn : 1 ≤ n) : cnt (n + 1) [false, false, true] = cnt n [false, true] := by
  unfold cnt
  rw [card_filter_succ]
  have h0 : (W n).filter (fun l => Avoid (true :: l) ∧ Ends (true :: l) ∧
      [false, false, true] <+: true :: l) = ∅ := by
    ext l; simp
  rw [h0, Finset.card_empty, zero_add]
  congr 1
  apply Finset.filter_congr
  intro l hl
  rw [avoid_cons_false, ends_cons (ne_nil_of_mem hn hl)]
  simp

lemma cnt_F3 (n : ℕ) (hn : 1 ≤ n) :
    cnt (n + 1) [false, false, false] = cnt n [false, false, true] + cnt n [false, false, false] := by
  unfold cnt
  rw [card_filter_succ]
  have h0 : (W n).filter (fun l => Avoid (true :: l) ∧ Ends (true :: l) ∧
      [false, false, false] <+: true :: l) = ∅ := by
    ext l; simp
  have hd : ∀ l ∈ W n, ¬ ((Avoid l ∧ Ends l ∧ [false, false, true] <+: l) ∧
      (Avoid l ∧ Ends l ∧ [false, false, false] <+: l)) := by
    intro l _ ⟨⟨_, _, h⟩, ⟨_, _, h'⟩⟩
    exact excl h h' (by simp) (by decide)
  rw [h0, Finset.card_empty, zero_add, ← card_filter_or _ _ hd]
  congr 1
  apply Finset.filter_congr
  intro l hl
  rw [avoid_cons_false, ends_cons (ne_nil_of_mem hn hl)]
  simp only [List.cons_prefix_cons, true_and]
  constructor
  · rintro ⟨ha, he, h⟩
    rcases states l he with h' | h' | h' | h'
    · exact absurd (excl h' h (by simp) (by decide)) id
    · exact absurd (excl h' h (by simp) (by decide)) id
    · exact Or.inl ⟨ha, he, h'⟩
    · exact Or.inr ⟨ha, he, h'⟩
  · rintro (⟨ha, he, h⟩ | ⟨ha, he, h⟩)
    · exact ⟨ha, he, List.IsPrefix.trans (by decide) h⟩
    · exact ⟨ha, he, List.IsPrefix.trans (by decide) h⟩

/-! palindromes, built by wrapping -/

lemma wrap_injective (b : Bool) : Function.Injective (fun l : List Bool => b :: (l ++ [b])) := by
  intro x y h; simpa using h

def wrapE (b : Bool) : List Bool ↪ List Bool := ⟨_, wrap_injective b⟩

lemma card_filter_wrap (n : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    ((W (n + 2)).filter (fun l => l.reverse = l ∧ P l)).card =
      ((W n).filter (fun l => l.reverse = l ∧ P (true :: (l ++ [true])))).card +
        ((W n).filter (fun l => l.reverse = l ∧ P (false :: (l ++ [false])))).card := by
  have hset : (W (n + 2)).filter (fun l => l.reverse = l ∧ P l) =
      ((W n).filter (fun l => l.reverse = l ∧ P (true :: (l ++ [true])))).map (wrapE true) ∪
        ((W n).filter (fun l => l.reverse = l ∧ P (false :: (l ++ [false])))).map (wrapE false) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_map, mem_W, wrapE,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hx, hr, hp⟩
      rcases List.Palindrome.of_reverse_eq hr with _ | _ | ⟨a, hl⟩
      · simp at hx
      · simp at hx
      · rename_i l
        have hlr := hl.reverse_eq
        have hlen : l.length = n := by simp at hx; omega
        cases a
        · exact Or.inr ⟨l, ⟨hlen, hlr, hp⟩, rfl⟩
        · exact Or.inl ⟨l, ⟨hlen, hlr, hp⟩, rfl⟩
    · rintro (⟨l, ⟨hlen, hlr, hp⟩, rfl⟩ | ⟨l, ⟨hlen, hlr, hp⟩, rfl⟩) <;>
        exact ⟨by simp [hlen], by simp [hlr], hp⟩
  rw [hset, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_map, wrapE, Function.Embedding.coeFn_mk] at hx hx'
  obtain ⟨a, -, rfl⟩ := hx
  obtain ⟨b, -, h⟩ := hx'
  simp at h

lemma prefix_append_iff {q l r : List Bool} (h : q.length ≤ l.length) :
    q <+: l ++ r ↔ q <+: l :=
  ⟨fun hq => List.prefix_of_prefix_length_le hq (List.prefix_append l r) h,
    fun hq => hq.trans (List.prefix_append l r)⟩

lemma infix_wrap {p l : List Bool} (b : Bool) (hp : p.reverse = p) (hl : l.reverse = l)
    (hlen : p.length ≤ l.length + 1) :
    p <:+: b :: (l ++ [b]) ↔ p <+: b :: l ∨ p <:+: l := by
  have e1 : p <+: b :: (l ++ [b]) ↔ p <+: b :: l := by
    rw [show b :: (l ++ [b]) = (b :: l) ++ [b] by simp]
    exact prefix_append_iff (by simpa using hlen)
  have e2 : p <:+: l ++ [b] ↔ p <:+: b :: l := by
    rw [← List.reverse_infix, hp]
    simp [hl]
  rw [List.infix_cons_iff, e1, e2, List.infix_cons_iff]
  tauto

lemma avoid_wrap (b : Bool) {l : List Bool} (hl : l.reverse = l) (hlen : 3 ≤ l.length) :
    Avoid (b :: (l ++ [b])) ↔ Avoid l ∧ ¬ p1 <+: b :: l ∧ ¬ p2 <+: b :: l := by
  unfold Avoid
  rw [infix_wrap b (by decide) hl (by simp; omega), infix_wrap b (by decide) hl (by simp; omega)]
  tauto

lemma states' (l : List Bool) (hl : true ∈ l) :
    [true] <+: l ∨ [false, true] <+: l ∨ [false, false, true] <+: l ∨
      [false, false, false] <+: l := by
  match l, hl with
  | [], h => simp at h
  | true :: _, _ => simp
  | [false], h => simp at h
  | false :: true :: _, _ => simp
  | [false, false], h => simp at h
  | false :: false :: true :: _, _ => simp
  | false :: false :: false :: _, _ => simp

/-- palindromes avoiding the factors, containing a `*`, by how they start -/
def qc (n : ℕ) (s : List Bool) : ℕ :=
  ((W n).filter fun l => l.reverse = l ∧ Avoid l ∧ s <+: l ∧ true ∈ l).card

/-- palindromes with no `*` at all -/
def qZ (n : ℕ) : ℕ :=
  ((W n).filter fun l => l.reverse = l ∧ Avoid l ∧ true ∉ l).card

lemma len_of_mem {n : ℕ} {l : List Bool} (h : l ∈ W n) : l.length = n := mem_W.1 h

lemma qc_T (n : ℕ) (hn : 3 ≤ n) : qc (n + 2) [true] = qc n [true] + qc n [false, false, false] + qZ n := by
  unfold qc qZ
  rw [card_filter_wrap]
  have h0 : (W n).filter (fun l => l.reverse = l ∧ Avoid (false :: (l ++ [false])) ∧
      [true] <+: false :: (l ++ [false]) ∧ true ∈ false :: (l ++ [false])) = ∅ := by
    ext l; simp
  have hd1 : ∀ l ∈ W n, ¬ ((l.reverse = l ∧ Avoid l ∧ [true] <+: l ∧ true ∈ l) ∧
      (l.reverse = l ∧ Avoid l ∧ [false, false, false] <+: l ∧ true ∈ l)) := by
    intro l _ ⟨⟨_, _, h, _⟩, ⟨_, _, h', _⟩⟩
    exact excl h h' (by simp) (by decide)
  have hd2 : ∀ l ∈ W n, ¬ (((l.reverse = l ∧ Avoid l ∧ [true] <+: l ∧ true ∈ l) ∨
      (l.reverse = l ∧ Avoid l ∧ [false, false, false] <+: l ∧ true ∈ l)) ∧
      (l.reverse = l ∧ Avoid l ∧ true ∉ l)) := by
    intro l _ ⟨h, ⟨_, _, h'⟩⟩
    rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> exact h' h
  rw [h0, Finset.card_empty, add_zero, ← card_filter_or _ _ hd1, ← card_filter_or _ _ hd2]
  congr 1
  apply Finset.filter_congr
  intro l hl
  constructor
  · rintro ⟨hr, ha, -, -⟩
    rw [avoid_wrap true hr (by rw [len_of_mem hl]; omega)] at ha
    obtain ⟨ha, h1, h2⟩ := ha
    simp only [List.cons_prefix_cons, true_and] at h1 h2
    by_cases ht : true ∈ l
    · rcases states' l ht with h | h | h | h
      · exact Or.inl (Or.inl ⟨hr, ha, h, ht⟩)
      · exact absurd h h1
      · exact absurd h h2
      · exact Or.inl (Or.inr ⟨hr, ha, h, ht⟩)
    · exact Or.inr ⟨hr, ha, ht⟩
  · intro h
    have hr : l.reverse = l := by rcases h with (⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩ <;> exact h
    refine ⟨hr, ?_, by simp, by simp⟩
    rw [avoid_wrap true hr (by rw [len_of_mem hl]; omega)]
    simp only [List.cons_prefix_cons, true_and]
    rcases h with (⟨-, ha, h, -⟩ | ⟨-, ha, h, -⟩) | ⟨-, ha, ht⟩
    · exact ⟨ha, fun h' => excl h h' (by simp) (by decide),
        fun h' => excl h h' (by simp) (by decide)⟩
    · exact ⟨ha, fun h' => excl h' h (by simp) (by decide),
        fun h' => excl h' h (by simp) (by decide)⟩
    · exact ⟨ha, fun h' => ht (h'.subset (by simp)), fun h' => ht (h'.subset (by simp))⟩

lemma qc_shift (n : ℕ) (hn : 3 ≤ n) (s : List Bool) (hs : s.length ≤ n) :
    qc (n + 2) (false :: s) = ((W n).filter fun l =>
      l.reverse = l ∧ Avoid l ∧ s <+: l ∧ true ∈ l).card := by
  unfold qc
  rw [card_filter_wrap]
  have h0 : (W n).filter (fun l => l.reverse = l ∧ Avoid (true :: (l ++ [true])) ∧
      false :: s <+: true :: (l ++ [true]) ∧ true ∈ true :: (l ++ [true])) = ∅ := by
    ext l; simp
  rw [h0, Finset.card_empty, zero_add]
  congr 1
  apply Finset.filter_congr
  intro l hl
  have hlen := len_of_mem hl
  constructor
  · rintro ⟨hr, ha, hp, ht⟩
    rw [avoid_wrap false hr (by omega)] at ha
    simp only [List.cons_prefix_cons, true_and, prefix_append_iff (show s.length ≤ l.length by omega)] at hp
    simp only [List.mem_cons, List.mem_append] at ht
    exact ⟨hr, ha.1, hp, by simpa using ht⟩
  · rintro ⟨hr, ha, hp, ht⟩
    refine ⟨hr, ?_, ?_, by simp [ht]⟩
    · rw [avoid_wrap false hr (by omega)]; simp [ha]
    · simp only [List.cons_prefix_cons, true_and, prefix_append_iff (show s.length ≤ l.length by omega)]
      exact hp

lemma qc_F1 (n : ℕ) (hn : 3 ≤ n) : qc (n + 2) [false, true] = qc n [true] := by
  rw [qc_shift n hn _ (by simp; omega)]; rfl

lemma qc_F2 (n : ℕ) (hn : 3 ≤ n) : qc (n + 2) [false, false, true] = qc n [false, true] := by
  rw [qc_shift n hn _ (by simp; omega)]; rfl

lemma qc_F3 (n : ℕ) (hn : 3 ≤ n) :
    qc (n + 2) [false, false, false] = qc n [false, false, true] + qc n [false, false, false] := by
  rw [qc_shift n hn _ (by simp; omega)]
  have hd : ∀ l ∈ W n, ¬ ((l.reverse = l ∧ Avoid l ∧ [false, false, true] <+: l ∧ true ∈ l) ∧
      (l.reverse = l ∧ Avoid l ∧ [false, false, false] <+: l ∧ true ∈ l)) := by
    intro l _ ⟨⟨_, _, h, _⟩, ⟨_, _, h', _⟩⟩
    exact excl h h' (by simp) (by decide)
  unfold qc
  rw [← card_filter_or _ _ hd]
  congr 1
  apply Finset.filter_congr
  intro l _
  constructor
  · rintro ⟨hr, ha, h, ht⟩
    rcases states' l ht with h' | h' | h' | h'
    · exact absurd (excl h' h (by simp) (by decide)) id
    · exact absurd (excl h' h (by simp) (by decide)) id
    · exact Or.inl ⟨hr, ha, h', ht⟩
    · exact Or.inr ⟨hr, ha, h', ht⟩
  · rintro (⟨hr, ha, h, ht⟩ | ⟨hr, ha, h, ht⟩)
    · exact ⟨hr, ha, List.IsPrefix.trans (by decide) h, ht⟩
    · exact ⟨hr, ha, List.IsPrefix.trans (by decide) h, ht⟩

lemma qZ_succ (n : ℕ) (hn : 3 ≤ n) : qZ (n + 2) = qZ n := by
  unfold qZ
  rw [card_filter_wrap]
  have h0 : (W n).filter (fun l => l.reverse = l ∧ Avoid (true :: (l ++ [true])) ∧
      true ∉ true :: (l ++ [true])) = ∅ := by
    ext l; simp
  rw [h0, Finset.card_empty, zero_add]
  congr 1
  apply Finset.filter_congr
  intro l hl
  constructor
  · rintro ⟨hr, ha, ht⟩
    rw [avoid_wrap false hr (by rw [len_of_mem hl]; omega)] at ha
    exact ⟨hr, ha.1, by simpa using ht⟩
  · rintro ⟨hr, ha, ht⟩
    refine ⟨hr, ?_, by simp [ht]⟩
    rw [avoid_wrap false hr (by rw [len_of_mem hl]; omega)]
    simp [ha]


/-! from functions to lists -/

lemma ofFn_rev {n : ℕ} (w : Fin n → Bool) : List.ofFn (w ∘ Fin.rev) = (List.ofFn w).reverse := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_reverse, Fin.rev]
  congr 2
  simp at h1; omega

lemma infix_iff_drop {p l : List Bool} : p <:+: l ↔ ∃ i, p <+: l.drop i := by
  constructor
  · rintro ⟨s, t, rfl⟩
    exact ⟨s.length, by simp⟩
  · rintro ⟨i, h⟩
    exact h.isInfix.trans (List.drop_suffix i l).isInfix

lemma prefix3 {a b c : Bool} {m : List Bool} :
    [a, b, c] <+: m ↔ m[0]? = some a ∧ m[1]? = some b ∧ m[2]? = some c := by
  rcases m with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩ <;> simp [@eq_comm Bool a, @eq_comm Bool b, @eq_comm Bool c]

lemma prefix4 {a b c d : Bool} {m : List Bool} :
    [a, b, c, d] <+: m ↔ m[0]? = some a ∧ m[1]? = some b ∧ m[2]? = some c ∧ m[3]? = some d := by
  rcases m with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, r⟩⟩⟩⟩ <;>
    simp [@eq_comm Bool a, @eq_comm Bool b, @eq_comm Bool c, @eq_comm Bool d]

lemma getElem?_ofFn_eq {n : ℕ} {w : Fin n → Bool} {i : ℕ} {b : Bool} :
    (List.ofFn w)[i]? = some b ↔ ∃ h : i < n, w ⟨i, h⟩ = b := by
  rw [List.getElem?_ofFn]
  split_ifs with h <;> simp [h]

lemma p1_infix_iff {n : ℕ} (w : Fin n → Bool) : p1 <:+: List.ofFn w ↔
    ∃ i, ∃ h : i + 2 < n, w ⟨i, by omega⟩ = true ∧ w ⟨i + 1, by omega⟩ = false ∧
      w ⟨i + 2, h⟩ = true := by
  rw [infix_iff_drop]
  simp only [prefix3, List.getElem?_drop, getElem?_ofFn_eq]
  constructor
  · rintro ⟨i, ⟨h0, e0⟩, ⟨h1, e1⟩, ⟨h2, e2⟩⟩
    exact ⟨i, h2, by simpa using e0, by simpa using e1, by simpa using e2⟩
  · rintro ⟨i, h, e0, e1, e2⟩
    exact ⟨i, ⟨by omega, by simpa using e0⟩, ⟨by omega, by simpa using e1⟩, ⟨h, by simpa using e2⟩⟩

lemma p2_infix_iff {n : ℕ} (w : Fin n → Bool) : p2 <:+: List.ofFn w ↔
    ∃ i, ∃ h : i + 3 < n, w ⟨i, by omega⟩ = true ∧ w ⟨i + 1, by omega⟩ = false ∧
      w ⟨i + 2, by omega⟩ = false ∧ w ⟨i + 3, h⟩ = true := by
  rw [infix_iff_drop]
  simp only [prefix4, List.getElem?_drop, getElem?_ofFn_eq]
  constructor
  · rintro ⟨i, ⟨h0, e0⟩, ⟨h1, e1⟩, ⟨h2, e2⟩, ⟨h3, e3⟩⟩
    exact ⟨i, h3, by simpa using e0, by simpa using e1, by simpa using e2, by simpa using e3⟩
  · rintro ⟨i, h, e0, e1, e2, e3⟩
    exact ⟨i, ⟨by omega, by simpa using e0⟩, ⟨by omega, by simpa using e1⟩,
      ⟨by omega, by simpa using e2⟩, ⟨h, by simpa using e3⟩⟩

open OMA.S_oeis_a005685

lemma prefix1 {b : Bool} {m : List Bool} : [b] <+: m ↔ m.head? = some b := by
  rcases m with _ | ⟨x, r⟩ <;> simp [@eq_comm Bool b]

lemma isPosition_iff {n : ℕ} (w : Fin n → Bool) :
    IsPosition w ↔ Avoid (List.ofFn w) ∧ Ends (List.ofFn w) ∧ [true] <+: List.ofFn w := by
  have hE : Ends (List.ofFn w) ↔ ∃ h : n - 1 < n, w ⟨n - 1, h⟩ = true := by
    rw [Ends, List.getLast?_eq_getElem?, List.length_ofFn, getElem?_ofFn_eq]
  have hH : [true] <+: List.ofFn w ↔ ∃ h : 0 < n, w ⟨0, h⟩ = true := by
    rw [prefix1, List.head?_eq_getElem?, getElem?_ofFn_eq]
  rw [Avoid, p1_infix_iff, p2_infix_iff, hE, hH, IsPosition]
  constructor
  · rintro ⟨hn, he, hg⟩
    refine ⟨⟨?_, ?_⟩, ⟨by omega, he _ (Or.inr rfl)⟩, ⟨hn, he _ (Or.inl rfl)⟩⟩
    · rintro ⟨i, h, e0, e1, e2⟩
      have := hg ⟨i, by omega⟩ ⟨i + 2, h⟩ (by simp [Fin.lt_def]) e0 e2 (by
        intro k hk1 hk2
        have : k = ⟨i + 1, by omega⟩ := by
          ext; simp [Fin.lt_def] at hk1 hk2 ⊢; omega
        rw [this]; exact e1)
      simp at this
    · rintro ⟨i, h, e0, e1, e2, e3⟩
      have := hg ⟨i, by omega⟩ ⟨i + 3, h⟩ (by simp [Fin.lt_def]) e0 e3 (by
        intro k hk1 hk2
        simp [Fin.lt_def] at hk1 hk2
        rcases (show (k : ℕ) = i + 1 ∨ (k : ℕ) = i + 2 by omega) with e | e
        · have : k = ⟨i + 1, by omega⟩ := Fin.ext e
          rw [this]; exact e1
        · have : k = ⟨i + 2, by omega⟩ := Fin.ext e
          rw [this]; exact e2)
      simp at this
  · rintro ⟨⟨h3, h4⟩, ⟨_, hl⟩, ⟨hn, h0⟩⟩
    refine ⟨hn, ?_, ?_⟩
    · rintro i (e | e)
      · have : i = ⟨0, hn⟩ := Fin.ext e
        subst this; exact h0
      · have : i = ⟨n - 1, by omega⟩ := Fin.ext e
        subst this; exact hl
    · intro i j hij hi hj hk
      have hij' : (i : ℕ) < j := hij
      by_contra hc
      rcases (show (j : ℕ) = i + 2 ∨ (j : ℕ) = i + 3 by omega) with e | e
      · apply h3
        refine ⟨i, by omega, by simpa using hi, ?_, by simpa [← e] using hj⟩
        exact hk ⟨i + 1, by omega⟩ (by simp [Fin.lt_def]) (by simp [Fin.lt_def]; omega)
      · apply h4
        refine ⟨i, by omega, by simpa using hi, ?_, ?_, by simpa [← e] using hj⟩
        · exact hk ⟨i + 1, by omega⟩ (by simp [Fin.lt_def]) (by simp [Fin.lt_def]; omega)
        · exact hk ⟨i + 2, by omega⟩ (by simp [Fin.lt_def]) (by simp [Fin.lt_def]; omega)

/-- counting unordered pairs `{x, σ x}` for an involution `σ` -/
lemma two_mul_card_pairs {α : Type*} [DecidableEq α] (S : Finset α) (σ : α → α)
    (hσ : ∀ x, σ (σ x) = x) (hS : ∀ x ∈ S, σ x ∈ S) :
    2 * (S.image fun x => ({x, σ x} : Finset α)).card =
      S.card + (S.filter fun x => σ x = x).card := by
  set f := fun x => ({x, σ x} : Finset α) with hf
  have key : ∀ a x, f a = f x ↔ a = x ∨ a = σ x := by
    intro a x
    simp only [hf]
    constructor
    · intro h
      have : a ∈ ({x, σ x} : Finset α) := h ▸ Finset.mem_insert_self _ _
      simpa using this
    · rintro (rfl | rfl)
      · rfl
      · rw [hσ, Finset.pair_comm]
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := S.image f) (fun x hx => Finset.mem_image_of_mem f hx),
    Finset.card_eq_sum_card_fiberwise (f := f) (s := S.filter _) (t := S.image f)
      (fun x hx => Finset.mem_image_of_mem f (Finset.mem_filter.1 hx).1),
    ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
  simp only [Finset.filter_filter, key]
  have hsx := hS x hx
  by_cases h : σ x = x
  · have e1 : S.filter (fun a => a = x ∨ a = σ x) = {x} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_singleton, h, or_self]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨hx, rfl⟩
    have e2 : S.filter (fun a => σ a = a ∧ (a = x ∨ a = σ x)) = {x} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_singleton, h, or_self]
      constructor
      · exact fun h => h.2.2
      · rintro rfl; exact ⟨hx, h, rfl⟩
    rw [e1, e2]; simp
  · have e1 : S.filter (fun a => a = x ∨ a = σ x) = {x, σ x} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl)
        · exact ⟨hx, Or.inl rfl⟩
        · exact ⟨hsx, Or.inr rfl⟩
    have e2 : S.filter (fun a => σ a = a ∧ (a = x ∨ a = σ x)) = ∅ := by
      ext a; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨-, ha, rfl | rfl⟩
      · exact h ha
      · exact h (by rw [hσ] at ha; exact ha.symm)
    rw [e1, e2, Finset.card_pair (Ne.symm h)]
    simp

def ofFnE (n : ℕ) : (Fin n → Bool) ↪ List Bool := ⟨List.ofFn, List.ofFn_injective⟩

lemma map_positions (n : ℕ) : (positions n).map (ofFnE n) =
    (W n).filter (fun l => Avoid l ∧ Ends l ∧ [true] <+: l) := by
  ext l
  simp only [Finset.mem_map, positions, Finset.mem_filter, Finset.mem_univ, true_and, ofFnE,
    Function.Embedding.coeFn_mk, mem_W]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨by simp, (isPosition_iff w).1 hw⟩
  · rintro ⟨hl, hv⟩
    subst hl
    exact ⟨l.get, (isPosition_iff _).2 (by rwa [List.ofFn_get]), List.ofFn_get l⟩

lemma card_positions (n : ℕ) : (positions n).card = cnt n [true] := by
  rw [← Finset.card_map (ofFnE n), map_positions]; rfl

lemma map_fixed (n : ℕ) : ((positions n).filter (fun w => w ∘ Fin.rev = w)).map (ofFnE n) =
    (W n).filter (fun l => l.reverse = l ∧ Avoid l ∧ [true] <+: l ∧ true ∈ l) := by
  ext l
  simp only [Finset.mem_map, positions, Finset.mem_filter, Finset.mem_univ, true_and, ofFnE,
    Function.Embedding.coeFn_mk, mem_W]
  constructor
  · rintro ⟨w, ⟨hw, hfix⟩, rfl⟩
    obtain ⟨ha, -, hh⟩ := (isPosition_iff w).1 hw
    exact ⟨by simp, by rw [← ofFn_rev, hfix], ha, hh, hh.subset (by simp)⟩
  · rintro ⟨hl, hr, ha, hh, -⟩
    subst hl
    refine ⟨l.get, ⟨(isPosition_iff _).2 ?_, ?_⟩, List.ofFn_get l⟩
    · rw [List.ofFn_get]
      refine ⟨ha, ?_, hh⟩
      unfold Ends
      rw [← List.head?_reverse, hr]
      exact prefix1.1 hh
    · apply List.ofFn_injective
      rw [ofFn_rev, List.ofFn_get, hr]

lemma card_fixed (n : ℕ) :
    ((positions n).filter (fun w => w ∘ Fin.rev = w)).card = qc n [true] := by
  rw [← Finset.card_map (ofFnE n), map_fixed]; rfl

lemma valid_reverse {l : List Bool} (h : Avoid l ∧ Ends l ∧ [true] <+: l) :
    Avoid l.reverse ∧ Ends l.reverse ∧ [true] <+: l.reverse := by
  obtain ⟨⟨h1, h2⟩, he, hh⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [show p1 = p1.reverse by decide, List.reverse_infix]; exact h1
  · rw [show p2 = p2.reverse by decide, List.reverse_infix]; exact h2
  · unfold Ends; rw [List.getLast?_reverse]; exact prefix1.1 hh
  · rw [prefix1, List.head?_reverse]; exact he

lemma two_mul_a (n : ℕ) : 2 * a n = cnt n [true] + qc n [true] := by
  unfold a
  rw [two_mul_card_pairs (positions n) (fun w => w ∘ Fin.rev)
    (fun x => by funext i; simp [Fin.rev_rev]), card_positions, card_fixed]
  intro w hw
  simp only [positions, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  rw [isPosition_iff, ofFn_rev]
  exact valid_reverse ((isPosition_iff w).1 hw)

/-! the two recurrences -/

lemma t_rec (m : ℕ) (hm : 1 ≤ m) :
    cnt (m + 4) [true] + cnt (m + 2) [true] = 2 * cnt (m + 3) [true] + cnt m [true] := by
  have e1 := cnt_T (m + 3) (by omega)
  have e2 := cnt_F3 (m + 2) (by omega)
  have e3 := cnt_F2 (m + 1) (by omega)
  have e4 := cnt_F1 m hm
  have e5 := cnt_T (m + 2) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

def Inv (n : ℕ) : Prop :=
  qc n [true] = qc n [false, false, true] + qc n [false, false, false] + qZ n ∧
  qc n [true] = qc n [false, true] + qc n [false, false, true] ∧
  qc n [false, false, false] + qZ n = qc n [false, true]

lemma inv_step (n : ℕ) (hn : 3 ≤ n) (h : Inv n) : Inv (n + 2) := by
  have e1 := qc_T n hn
  have e2 := qc_F1 n hn
  have e3 := qc_F2 n hn
  have e4 := qc_F3 n hn
  have e5 := qZ_succ n hn
  unfold Inv at *
  omega

lemma inv_all (n : ℕ) (hn : 3 ≤ n) : Inv n ∧ Inv (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨by unfold Inv; decide, by unfold Inv; decide⟩
  | succ n hn ih => exact ⟨ih.2, inv_step n hn ih.1⟩

lemma s_rec (m : ℕ) (hm : 3 ≤ m) :
    qc (m + 4) [true] = qc (m + 2) [true] + qc m [true] := by
  have e1 := qc_T (m + 2) (by omega)
  have e2 := qc_F3 m hm
  have e3 := qZ_succ m hm
  have e4 := (inv_all m hm).1
  unfold Inv at e4
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

/-! small values -/

lemma t_rec' (m n2 n3 n4 : ℕ) (hm : 1 ≤ m) (h2 : n2 = m + 2) (h3 : n3 = m + 3)
    (h4 : n4 = m + 4) : cnt n4 [true] + cnt n2 [true] = 2 * cnt n3 [true] + cnt m [true] := by
  subst h2 h3 h4; exact t_rec m hm

lemma s_rec' (m n2 n4 : ℕ) (hm : 3 ≤ m) (h2 : n2 = m + 2) (h4 : n4 = m + 4) :
    qc n4 [true] = qc n2 [true] + qc m [true] := by
  subst h2 h4; exact s_rec m hm

lemma two_mul_a' (n : ℕ) : 2 * a n = cnt n [true] + qc n [true] := two_mul_a n



lemma t_vals : cnt 1 [true] = 1 ∧ cnt 2 [true] = 1 ∧ cnt 3 [true] = 1 ∧ cnt 4 [true] = 1 := by
  decide

lemma s_vals : qc 3 [true] = 1 ∧ qc 4 [true] = 1 ∧ qc 5 [true] = 2 ∧ qc 6 [true] = 2 := by
  have b3 : qc 3 [true] = 1 ∧ qc 3 [false, false, false] = 0 ∧ qZ 3 = 1 := by decide
  have b4 : qc 4 [true] = 1 ∧ qc 4 [false, false, false] = 0 ∧ qZ 4 = 1 := by decide
  have e5 := qc_T 3 le_rfl
  have e6 := qc_T 4 (by omega)
  simp only [Nat.reduceAdd] at e5 e6
  omega

lemma t_more : cnt 5 [true] = 2 ∧ cnt 6 [true] = 4 ∧ cnt 7 [true] = 7 ∧ cnt 8 [true] = 11 ∧
    cnt 9 [true] = 17 ∧ cnt 10 [true] = 27 ∧ cnt 11 [true] = 44 := by
  obtain ⟨t1, t2, t3, t4⟩ := t_vals
  have r1 := t_rec' 1 3 4 5 (by omega) (by omega) (by omega) (by omega)
  have r2 := t_rec' 2 4 5 6 (by omega) (by omega) (by omega) (by omega)
  have r3 := t_rec' 3 5 6 7 (by omega) (by omega) (by omega) (by omega)
  have r4 := t_rec' 4 6 7 8 (by omega) (by omega) (by omega) (by omega)
  have r5 := t_rec' 5 7 8 9 (by omega) (by omega) (by omega) (by omega)
  have r6 := t_rec' 6 8 9 10 (by omega) (by omega) (by omega) (by omega)
  have r7 := t_rec' 7 9 10 11 (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

lemma s_more : qc 7 [true] = 3 ∧ qc 8 [true] = 3 ∧ qc 9 [true] = 5 ∧ qc 10 [true] = 5 ∧
    qc 11 [true] = 8 := by
  obtain ⟨s3, s4, s5, s6⟩ := s_vals
  have q3 := s_rec' 3 5 7 (by omega) (by omega) (by omega)
  have q4 := s_rec' 4 6 8 (by omega) (by omega) (by omega)
  have q5 := s_rec' 5 7 9 (by omega) (by omega) (by omega)
  have q6 := s_rec' 6 8 10 (by omega) (by omega) (by omega)
  have q7 := s_rec' 7 9 11 (by omega) (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

lemma a_vals : a 4 = 1 ∧ a 5 = 2 ∧ a 6 = 3 ∧ a 7 = 5 ∧ a 8 = 7 ∧ a 9 = 11 ∧ a 10 = 16 ∧
    a 11 = 26 := by
  obtain ⟨t1, t2, t3, t4⟩ := t_vals
  obtain ⟨s3, s4, s5, s6⟩ := s_vals
  obtain ⟨t5, t6, t7, t8, t9, t10, t11⟩ := t_more
  obtain ⟨s7, s8, s9, s10, s11⟩ := s_more
  have h4 := two_mul_a 4; have h5 := two_mul_a 5; have h6 := two_mul_a 6
  have h7 := two_mul_a 7; have h8 := two_mul_a 8; have h9 := two_mul_a 9
  have h10 := two_mul_a 10; have h11 := two_mul_a 11
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

open PowerSeries in
lemma expandL (B : ℚ⟦X⟧) : B * ((X ^ 4 + X ^ 2 - 1) * (X ^ 2 - X + 1) * (X ^ 2 + X - 1)) =
      B - C (2 : ℚ) * (B * X ^ 1) + C (2 : ℚ) * (B * X ^ 3) - C (3 : ℚ) * (B * X ^ 4) +
        C (2 : ℚ) * (B * X ^ 5) + B * X ^ 8 := by
  simp only [map_ofNat]; ring

open PowerSeries in
lemma expandR : (-X ^ 4 * (X ^ 7 + X ^ 6 + X ^ 5 + 2 * X ^ 4 - X ^ 3 + X ^ 2 - 1) : ℚ⟦X⟧) =
      X ^ 4 - X ^ 6 + X ^ 7 - C (2 : ℚ) * X ^ 8 - X ^ 9 - X ^ 10 - X ^ 11 := by
  simp only [map_ofNat]; ring

open PowerSeries in
theorem main_proof :
    PowerSeries.mk (fun n => if 4 ≤ n then (a n : ℚ) else 0) *
        ((X ^ 4 + X ^ 2 - 1) * (X ^ 2 - X + 1) * (X ^ 2 + X - 1)) =
      -X ^ 4 * (X ^ 7 + X ^ 6 + X ^ 5 + 2 * X ^ 4 - X ^ 3 + X ^ 2 - 1) := by
  rw [expandL, expandR]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_mk, coeff_C]
  rcases lt_or_ge n 12 with h | h
  · obtain ⟨h4, h5, h6, h7, h8, h9, h10, h11⟩ := a_vals
    interval_cases n <;> simp [h4, h5, h6, h7, h8, h9, h10, h11] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
    rw [show m + 12 - 1 = m + 11 by omega, show m + 12 - 3 = m + 9 by omega,
      show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega,
      show m + 12 - 8 = m + 4 by omega]
    simp only [show (4:ℕ) ≤ m + 12 by omega, show 1 ≤ m + 12 by omega, show (4:ℕ) ≤ m + 11 by omega, show 3 ≤ m + 12 by omega, show (4:ℕ) ≤ m + 9 by omega, show (4:ℕ) ≤ m + 8 by omega, show 5 ≤ m + 12 by omega, show (4:ℕ) ≤ m + 7 by omega, show 8 ≤ m + 12 by omega, show (4:ℕ) ≤ m + 4 by omega,
      show ¬ (m + 12 = 4) by omega, show ¬ (m + 12 = 6) by omega, show ¬ (m + 12 = 7) by omega, show ¬ (m + 4 = 0) by omega, show ¬ (m + 12 = 9) by omega, show ¬ (m + 12 = 10) by omega, show ¬ (m + 12 = 11) by omega, ↓reduceIte]
    have a12 : (2 : ℚ) * (a (m + 12) : ℚ) = (cnt (m + 12) [true] : ℚ) + (qc (m + 12) [true] : ℚ) := by
      exact_mod_cast two_mul_a (m + 12)
    have a11 : (2 : ℚ) * (a (m + 11) : ℚ) = (cnt (m + 11) [true] : ℚ) + (qc (m + 11) [true] : ℚ) := by
      exact_mod_cast two_mul_a (m + 11)
    have a9 : (2 : ℚ) * (a (m + 9) : ℚ) = (cnt (m + 9) [true] : ℚ) + (qc (m + 9) [true] : ℚ) := by
      exact_mod_cast two_mul_a (m + 9)
    have a8 : (2 : ℚ) * (a (m + 8) : ℚ) = (cnt (m + 8) [true] : ℚ) + (qc (m + 8) [true] : ℚ) := by
      exact_mod_cast two_mul_a (m + 8)
    have a7 : (2 : ℚ) * (a (m + 7) : ℚ) = (cnt (m + 7) [true] : ℚ) + (qc (m + 7) [true] : ℚ) := by
      exact_mod_cast two_mul_a (m + 7)
    have a4 : (2 : ℚ) * (a (m + 4) : ℚ) = (cnt (m + 4) [true] : ℚ) + (qc (m + 4) [true] : ℚ) := by
      exact_mod_cast two_mul_a (m + 4)
    have t8 : (cnt (m + 12) [true] : ℚ) + cnt (m + 10) [true] = 2 * cnt (m + 11) [true] + cnt (m + 8) [true] := by
      exact_mod_cast t_rec' (m + 8) (m + 10) (m + 11) (m + 12) (by omega) (by omega) (by omega) (by omega)
    have t6 : (cnt (m + 10) [true] : ℚ) + cnt (m + 8) [true] = 2 * cnt (m + 9) [true] + cnt (m + 6) [true] := by
      exact_mod_cast t_rec' (m + 6) (m + 8) (m + 9) (m + 10) (by omega) (by omega) (by omega) (by omega)
    have t4 : (cnt (m + 8) [true] : ℚ) + cnt (m + 6) [true] = 2 * cnt (m + 7) [true] + cnt (m + 4) [true] := by
      exact_mod_cast t_rec' (m + 4) (m + 6) (m + 7) (m + 8) (by omega) (by omega) (by omega) (by omega)
    have s8 : (qc (m + 12) [true] : ℚ) = qc (m + 10) [true] + qc (m + 8) [true] := by
      exact_mod_cast s_rec' (m + 8) (m + 10) (m + 12) (by omega) (by omega) (by omega)
    have s7 : (qc (m + 11) [true] : ℚ) = qc (m + 9) [true] + qc (m + 7) [true] := by
      exact_mod_cast s_rec' (m + 7) (m + 9) (m + 11) (by omega) (by omega) (by omega)
    have s6 : (qc (m + 10) [true] : ℚ) = qc (m + 8) [true] + qc (m + 6) [true] := by
      exact_mod_cast s_rec' (m + 6) (m + 8) (m + 10) (by omega) (by omega) (by omega)
    have s4 : (qc (m + 8) [true] : ℚ) = qc (m + 6) [true] + qc (m + 4) [true] := by
      exact_mod_cast s_rec' (m + 4) (m + 6) (m + 8) (by omega) (by omega) (by omega)
    linarith

end TwopinsProof

theorem OMA.solution : type_of% @OMA.S_oeis_a005685.main := TwopinsProof.main_proof
