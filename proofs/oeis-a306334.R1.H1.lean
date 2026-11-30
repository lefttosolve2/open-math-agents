import OMAReductions.R_oeis_a306334_R1

/-!
Skeleton for A306334 (linear hydrocarbons). Plan:
* `validSet m` = Finset of valid bond lists of length m, `pal m` = its palindromes.
* `follow b m` = valid lists of length m whose head (if any) y satisfies b + y ≤ 4.
* `cnt1 m, cnt2 m, cnt3 m` = cards of `follow 1 m, follow 2 m, follow 3 m` (transfer recursion).
* `palCnt (2k) = cnt2 k`, `palCnt (2k+1) = cnt1 (k+1)`; `tot m = cnt1 m + palCnt m`.
* Burnside for an involution: `2 * a n = tot (n - 1)`.
* `tot` satisfies the order-9 recurrence, which gives H1, and H2 follows coefficientwise.
-/

namespace A306334

open OMA.S_oeis_a306334

instance decValid : DecidablePred Valid := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- All lists of length `m` with entries in {1,2,3}. -/
def words : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m + 1 => (words m).biUnion (fun l => {1 :: l, 2 :: l, 3 :: l})

/-- Valid bond lists of length `m`. -/
def validSet (m : ℕ) : Finset (List ℕ) := (words m).filter Valid

/-- Valid bond lists of length `m` that may follow a bond of order `b` (head compatible). -/
def follow (b m : ℕ) : Finset (List ℕ) := (validSet m).filter (fun l => ∀ y ∈ l.head?, b + y ≤ 4)

/-- Valid palindromic bond lists of length `m`. -/
def pal (m : ℕ) : Finset (List ℕ) := (validSet m).filter (fun l => l.reverse = l)

/-- Transfer vector: (card of follow 1 m, follow 2 m, follow 3 m). -/
def cntv : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 1, 1)
  | m + 1 => match cntv m with
    | (x, y, z) => (x + y + z, x + y, x)

def cnt1 (m : ℕ) : ℕ := (cntv m).1
def cnt2 (m : ℕ) : ℕ := (cntv m).2.1
def cnt3 (m : ℕ) : ℕ := (cntv m).2.2

/-- Number of valid palindromes of length `m`. -/
def palCnt (m : ℕ) : ℕ := if m % 2 = 0 then cnt2 (m / 2) else cnt1 (m / 2 + 1)

/-- Number of valid lists plus number of valid palindromes, of length `m`. -/
def tot (m : ℕ) : ℕ := cnt1 m + palCnt m

/-- Helper for power-series coefficients: `A (n - j)` if `j ≤ n`, else 0. -/
def shiftAt (A : ℕ → ℚ) (n j : ℕ) : ℚ := if j ≤ n then A (n - j) else 0

@[simp] lemma cnt1_zero : cnt1 0 = 1 := rfl
@[simp] lemma cnt2_zero : cnt2 0 = 1 := rfl
@[simp] lemma cnt3_zero : cnt3 0 = 1 := rfl
@[simp] lemma cnt1_succ (m : ℕ) : cnt1 (m + 1) = cnt1 m + cnt2 m + cnt3 m := rfl
@[simp] lemma cnt2_succ (m : ℕ) : cnt2 (m + 1) = cnt1 m + cnt2 m := rfl
@[simp] lemma cnt3_succ (m : ℕ) : cnt3 (m + 1) = cnt1 m := rfl

/-! Section: Validity lemmas -/

theorem valid_cons (x : ℕ) (l : List ℕ) :
    Valid (x :: l) ↔ (x = 1 ∨ x = 2 ∨ x = 3) ∧ Valid l ∧ ∀ y ∈ l.head?, x + y ≤ 4 := by
  simp only [Valid, List.mem_cons, forall_eq_or_imp, List.isChain_cons]
  tauto

theorem valid_reverse (l : List ℕ) : Valid l.reverse ↔ Valid l := by
  unfold Valid
  rw [List.isChain_reverse]
  simp only [List.mem_reverse, add_comm]

theorem valid_append (l₁ l₂ : List ℕ) :
    Valid (l₁ ++ l₂) ↔ Valid l₁ ∧ Valid l₂ ∧ ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, x + y ≤ 4 := by
  unfold Valid
  rw [List.isChain_append]
  simp only [List.mem_append, or_imp, forall_and]
  tauto

theorem mem_validSet_words (m : ℕ) (l : List ℕ) :
    l ∈ words m ↔ l.length = m ∧ ∀ x ∈ l, x = 1 ∨ x = 2 ∨ x = 3 := by
  induction m generalizing l with
  | zero =>
    constructor
    · intro h
      simp only [words, Finset.mem_singleton] at h
      subst h
      simp
    · rintro ⟨h, -⟩
      simp only [words, Finset.mem_singleton]
      exact List.length_eq_zero_iff.mp h
  | succ m ih =>
    simp only [words, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha, h⟩
      rw [ih] at ha
      obtain ⟨ha1, ha2⟩ := ha
      rcases h with h | h | h <;> subst h <;>
        refine ⟨by simp [ha1], ?_⟩ <;> intro x hx <;> simp only [List.mem_cons] at hx <;>
        rcases hx with hx | hx <;> first | (subst hx; simp) | exact ha2 x hx
    · rintro ⟨h1, h2⟩
      cases l with
      | nil => simp at h1
      | cons y t =>
        refine ⟨t, (ih t).2 ⟨by simpa using h1, fun x hx => h2 x (List.mem_cons_of_mem _ hx)⟩, ?_⟩
        rcases h2 y List.mem_cons_self with h | h | h <;> subst h <;> simp

theorem mem_validSet (m : ℕ) (l : List ℕ) : l ∈ validSet m ↔ l.length = m ∧ Valid l := by
  rw [validSet, Finset.mem_filter, mem_validSet_words]
  constructor
  · rintro ⟨⟨h1, -⟩, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨⟨h1, h3.1⟩, h3⟩

/-! Section: Counting valid lists -/

theorem card_follow_succ (b m : ℕ) :
    (follow b (m + 1)).card =
      ∑ x ∈ ({1, 2, 3} : Finset ℕ).filter (fun x => b + x ≤ 4), (follow x m).card := by
  have key : follow b (m + 1) = (({1, 2, 3} : Finset ℕ).filter (fun x => b + x ≤ 4)).biUnion
      (fun x => (follow x m).map ⟨List.cons x, List.cons_injective⟩) := by
    ext l
    simp only [follow, Finset.mem_filter, mem_validSet, Finset.mem_biUnion, Finset.mem_map,
      Function.Embedding.coeFn_mk, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hlen, hv⟩, hh⟩
      cases l with
      | nil => simp at hlen
      | cons x t =>
        rw [valid_cons] at hv
        exact ⟨x, ⟨hv.1, by simpa using hh⟩, t, ⟨⟨by simpa using hlen, hv.2.1⟩, hv.2.2⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hbx⟩, t, ⟨⟨hlen, hv⟩, hh⟩, rfl⟩
      exact ⟨⟨by simpa using hlen, (valid_cons x t).2 ⟨hx, hv, hh⟩⟩, by simpa using hbx⟩
  rw [key, Finset.card_biUnion]
  · simp only [Finset.card_map]
  · intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
    obtain ⟨t1, _, rfl⟩ := h1
    obtain ⟨t2, _, h⟩ := h2
    exact hxy (List.cons.inj h).1.symm

theorem card_follow_zero (b : ℕ) : (follow b 0).card = 1 := by
  have h : follow b 0 = {[]} := by
    ext l
    simp only [follow, validSet, words, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h, -⟩, -⟩
      exact h
    · rintro rfl
      refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
      · simp
      · simp
      · simp
  rw [h, Finset.card_singleton]

theorem card_follow_filter1 :
    ({1, 2, 3} : Finset ℕ).filter (fun x => 1 + x ≤ 4) = {1, 2, 3} := by decide

theorem card_follow_filter2 :
    ({1, 2, 3} : Finset ℕ).filter (fun x => 2 + x ≤ 4) = {1, 2} := by decide

theorem card_follow_filter3 :
    ({1, 2, 3} : Finset ℕ).filter (fun x => 3 + x ≤ 4) = {1} := by decide

theorem card_follow (m : ℕ) :
    (follow 1 m).card = cnt1 m ∧ (follow 2 m).card = cnt2 m ∧ (follow 3 m).card = cnt3 m := by
  induction m with
  | zero => exact ⟨card_follow_zero 1, card_follow_zero 2, card_follow_zero 3⟩
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [card_follow_succ, card_follow_filter1, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, h1, h2, h3, cnt1_succ, add_assoc]
    · rw [card_follow_succ, card_follow_filter2, Finset.sum_insert (by decide),
        Finset.sum_singleton, h1, h2, cnt2_succ]
    · rw [card_follow_succ, card_follow_filter3, Finset.sum_singleton, h1, cnt3_succ]

theorem card_validSet (m : ℕ) : (validSet m).card = cnt1 m := by
  have h : follow 1 m = validSet m := by
    unfold follow
    apply Finset.filter_true_of_mem
    intro l hl y hy
    have hv := ((mem_validSet m l).1 hl).2
    have hyl : y ∈ l := List.mem_of_mem_head? hy
    rcases hv.1 y hyl with h1 | h1 | h1 <;> omega
  rw [← h]
  exact (card_follow m).1

/-! Section: Counting palindromes -/

theorem pal_decomp_even (k : ℕ) (l : List ℕ) (hl : l.length = 2 * k) (hp : l.reverse = l) :
    (l.drop k).reverse ++ l.drop k = l := by
  have hd : (l.drop k).length = k := by rw [List.length_drop]; omega
  have h1 : l.take k = (l.drop k).reverse := by
    have h2 : l.reverse = (l.drop k).reverse ++ (l.take k).reverse := by
      conv_lhs => rw [<- List.take_append_drop k l]
      rw [List.reverse_append]
    have h3 : l.take k = l.reverse.take k := by rw [hp]
    rw [h3, h2, List.take_left' (by simp [hd])]
  conv_rhs => rw [<- List.take_append_drop k l]
  rw [h1]

theorem pal_decomp_odd (k : ℕ) (l : List ℕ) (hl : l.length = 2 * k + 1) (hp : l.reverse = l) :
    (l.drop k).tail.reverse ++ l.drop k = l := by
  have hd : (l.drop k).length = k + 1 := by simp [List.length_drop, hl]; omega
  obtain ⟨x, s, hxs⟩ : ∃ x s, l.drop k = x :: s := by
    cases h : l.drop k with
    | nil => simp [h] at hd
    | cons x s => exact ⟨x, s, rfl⟩
  have hs : s.length = k := by simp [hxs] at hd; omega
  have hsplit : l = l.take k ++ (x :: s) := by rw [← hxs, List.take_append_drop]
  have ht : l.take k = s.reverse := by
    have h1 : l.reverse = s.reverse ++ (x :: (l.take k).reverse) := by
      conv_lhs => rw [hsplit]
      simp
    have h2 : (l.reverse).take k = s.reverse := by
      rw [h1, List.take_append_of_le_length (by simp [hs])]
      exact List.take_of_length_le (by simp [hs])
    rw [hp] at h2
    exact h2
  rw [hxs]
  simp only [List.tail_cons]
  rw [← ht]
  exact hsplit.symm

theorem card_pal_even_key (r : List ℕ) :
    Valid (r.reverse ++ r) ↔ Valid r ∧ ∀ y ∈ r.head?, 2 + y ≤ 4 := by
  rw [valid_append, valid_reverse, List.getLast?_reverse]
  constructor
  · rintro ⟨h1, -, h3⟩
    refine ⟨h1, ?_⟩
    intro y hy
    have hv := h1.1 y (List.mem_of_mem_head? hy)
    have := h3 y hy y hy
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h1, ?_⟩
    intro x hx y hy
    rw [hx] at hy
    cases hy
    have := h2 x hx
    omega

theorem card_pal_even (k : ℕ) : (pal (2 * k)).card = (follow 2 k).card := by
  apply Finset.card_nbij' (fun l => l.drop k) (fun r => r.reverse ++ r)
  · intro l hl
    simp only [pal, Finset.coe_filter, Set.mem_ofPred_eq, mem_validSet] at hl
    obtain ⟨⟨hlen, hv⟩, hp⟩ := hl
    have hd := pal_decomp_even k l hlen hp
    simp only [follow, Finset.coe_filter, Set.mem_ofPred_eq, mem_validSet]
    rw [← hd, card_pal_even_key] at hv
    refine ⟨⟨?_, hv.1⟩, hv.2⟩
    rw [List.length_drop]
    omega
  · intro r hr
    simp only [follow, Finset.coe_filter, Set.mem_ofPred_eq, mem_validSet] at hr
    obtain ⟨⟨hlen, hv⟩, hh⟩ := hr
    simp only [pal, Finset.coe_filter, Set.mem_ofPred_eq, mem_validSet]
    refine ⟨⟨?_, (card_pal_even_key r).2 ⟨hv, hh⟩⟩, ?_⟩
    · rw [List.length_append, List.length_reverse]
      omega
    · rw [List.reverse_append, List.reverse_reverse]
  · intro l hl
    simp only [pal, Finset.coe_filter, Set.mem_ofPred_eq, mem_validSet] at hl
    exact pal_decomp_even k l hl.1.1 hl.2
  · intro r hr
    simp only [follow, Finset.coe_filter, Set.mem_ofPred_eq, mem_validSet] at hr
    exact List.drop_left' (by rw [List.length_reverse]; exact hr.1.1)

theorem card_pal_odd_valid_mirror (x : ℕ) (t : List ℕ) :
    Valid (t.reverse ++ x :: t) ↔ Valid (x :: t) := by
  constructor
  · intro h
    exact ((valid_append _ _).1 h).2.1
  · intro h
    have h' := (valid_cons x t).1 h
    refine (valid_append _ _).2 ⟨(valid_reverse t).2 h'.2.1, h, ?_⟩
    intro a ha y hy
    rw [List.getLast?_reverse] at ha
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    have := h'.2.2 a ha
    omega

theorem card_pal_odd (k : ℕ) : (pal (2 * k + 1)).card = (validSet (k + 1)).card := by
  apply Finset.card_nbij' (fun l => l.drop k) (fun r => r.tail.reverse ++ r)
  · intro l hl
    have hl' := Finset.mem_filter.1 (Finset.mem_coe.1 hl)
    have hv := (mem_validSet _ _).1 hl'.1
    rw [Finset.mem_coe, mem_validSet]
    refine ⟨by simp [hv.1]; omega, ?_⟩
    have h2 := hv.2
    rw [← List.take_append_drop k l] at h2
    exact ((valid_append _ _).1 h2).2.1
  · intro r hr
    have hv := (mem_validSet _ _).1 (Finset.mem_coe.1 hr)
    rw [Finset.mem_coe]
    unfold pal
    rw [Finset.mem_filter, mem_validSet]
    obtain ⟨hlen, hval⟩ := hv
    cases r with
    | nil => simp at hlen
    | cons x t =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.tail_cons]
      refine ⟨⟨?_, (card_pal_odd_valid_mirror x t).2 hval⟩, ?_⟩
      · simp [hlen]; omega
      · simp
  · intro l hl
    have hl' := Finset.mem_filter.1 (Finset.mem_coe.1 hl)
    have hv := (mem_validSet _ _).1 hl'.1
    exact pal_decomp_odd k l hv.1 hl'.2
  · intro r hr
    have hv := (mem_validSet _ _).1 (Finset.mem_coe.1 hr)
    obtain ⟨hlen, hval⟩ := hv
    cases r with
    | nil => simp at hlen
    | cons x t =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.tail_cons]
      exact List.drop_left' (by simp [hlen])

theorem card_pal (m : ℕ) : (pal m).card = palCnt m := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · have h1 : 2 * k % 2 = 0 := Nat.mul_mod_right 2 k
    have h2 : 2 * k / 2 = k := by omega
    rw [card_pal_even, (card_follow k).2.1]
    unfold palCnt
    rw [if_pos h1, h2]
  · have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    rw [card_pal_odd, card_validSet]
    unfold palCnt
    rw [if_neg (by omega), h2]

/-! Section: Linear recurrences -/

theorem seq_rec (m : ℕ) :
    cnt1 (m + 3) + cnt1 m = 2 * cnt1 (m + 2) + cnt1 (m + 1) ∧
    cnt2 (m + 3) + cnt2 m = 2 * cnt2 (m + 2) + cnt2 (m + 1) ∧
    palCnt (m + 6) + palCnt m = 2 * palCnt (m + 4) + palCnt (m + 2) := by
  have h1 : ∀ k : ℕ, cnt1 (k + 3) + cnt1 k = 2 * cnt1 (k + 2) + cnt1 (k + 1) := by
    intro k
    simp only [cnt1_succ, cnt2_succ, cnt3_succ]
    ring
  have h2 : ∀ k : ℕ, cnt2 (k + 3) + cnt2 k = 2 * cnt2 (k + 2) + cnt2 (k + 1) := by
    intro k
    simp only [cnt1_succ, cnt2_succ, cnt3_succ]
    ring
  refine ⟨h1 m, h2 m, ?_⟩
  unfold palCnt
  have e6 : (m + 6) % 2 = m % 2 := by omega
  have e4 : (m + 4) % 2 = m % 2 := by omega
  have e2 : (m + 2) % 2 = m % 2 := by omega
  have d6 : (m + 6) / 2 = m / 2 + 3 := by omega
  have d4 : (m + 4) / 2 = m / 2 + 2 := by omega
  have d2 : (m + 2) / 2 = m / 2 + 1 := by omega
  rw [e6, e4, e2, d6, d4, d2]
  split_ifs with h
  · exact h2 (m / 2)
  · have := h1 (m / 2 + 1)
    rw [show m / 2 + 3 + 1 = m / 2 + 1 + 3 by omega, show m / 2 + 2 + 1 = m / 2 + 1 + 2 by omega]
    exact this

theorem tot_rec (m : ℕ) :
    (tot (m + 9) : ℤ) = 2 * tot (m + 8) + 3 * tot (m + 7) - 5 * tot (m + 6) - tot (m + 5)
      - 2 * tot (m + 3) + 3 * tot (m + 2) + tot (m + 1) - tot m := by
  have e1 : ∀ j : ℕ, (cnt1 (j + 3) : ℤ) + cnt1 j = 2 * cnt1 (j + 2) + cnt1 (j + 1) := fun j => by
    exact_mod_cast (seq_rec j).1
  have e3 : ∀ j : ℕ, (palCnt (j + 6) : ℤ) + palCnt j = 2 * palCnt (j + 4) + palCnt (j + 2) :=
    fun j => by exact_mod_cast (seq_rec j).2.2
  have a1 := e1 (m + 6)
  have a2 := e1 (m + 4)
  have a3 := e1 (m + 2)
  have a4 := e1 m
  have b1 := e3 (m + 3)
  have b2 := e3 (m + 2)
  have b3 := e3 (m + 1)
  have b4 := e3 m
  simp only [add_assoc, Nat.reduceAdd] at a1 a2 a3 a4 b1 b2 b3 b4
  unfold tot
  push_cast
  linear_combination a1 - 2 * a2 - a3 + a4 + b1 - 2 * b2 - b3 + b4

/-! Section: Orbits of an involution -/

theorem two_mul_card_quot_mk_eq {X : Type*} (σ : X → X) (hσ : Function.Involutive σ)
    {x y : X} :
    Quot.mk (fun x y : X => y = x ∨ y = σ x) x = Quot.mk (fun x y : X => y = x ∨ y = σ x) y ↔
      y = x ∨ y = σ x := by
  have heq : Equivalence (fun x y : X => y = x ∨ y = σ x) := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro a b (h | h)
      · exact Or.inl h.symm
      · right; rw [h, hσ a]
    · rintro a b c (h | h) (h' | h')
      · left; rw [h', h]
      · right; rw [h', h]
      · right; rw [h', h]
      · left; rw [h', h, hσ a]
  constructor
  · intro h
    exact heq.eqvGen_iff.mp (Quot.eqvGen_exact h)
  · intro h
    exact Quot.sound h

theorem two_mul_card_quot {X : Type*} [Finite X] (σ : X → X) (hσ : Function.Involutive σ) :
    2 * Nat.card (Quot (fun x y : X => y = x ∨ y = σ x)) =
      Nat.card X + Nat.card {x : X // σ x = x} := by
  classical
  set r : X → X → Prop := fun x y : X => y = x ∨ y = σ x with hr
  have key : ∀ x y : X, Quot.mk r x = Quot.mk r y ↔ y = x ∨ y = σ x :=
    fun x y => two_mul_card_quot_mk_eq σ hσ
  have keyout : ∀ x : X, (Quot.mk r x).out = x ∨ (Quot.mk r x).out = σ x := by
    intro x
    exact (key x _).mp (Quot.out_eq _).symm
  let f : X ⊕ {x : X // σ x = x} → Quot r × Bool := fun s =>
    match s with
    | Sum.inl x => (Quot.mk r x, decide (x ≠ (Quot.mk r x).out))
    | Sum.inr x => (Quot.mk r x.1, true)
  have hf : Function.Bijective f := by
    constructor
    · rintro (x | ⟨x, hx⟩) (y | ⟨y, hy⟩) h
      · simp only [f, Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        rw [← h1] at h2
        rcases (key x y).mp h1 with h3 | h3
        · rw [h3]
        · by_cases hx : σ x = x
          · rw [h3, hx]
          exfalso
          rcases keyout x with h4 | h4
          · rw [h4, h3] at h2
            simp [hx] at h2
          · rw [h4, h3] at h2
            simp [Ne.symm hx] at h2
      · simp only [f, Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        exfalso
        have hxy : x = y := by
          rcases (key y x).mp h1.symm with h3 | h3
          · exact h3
          · rw [h3, hy]
        subst hxy
        rcases keyout x with h4 | h4
        · rw [h4] at h2; simp at h2
        · rw [h4, hy] at h2; simp at h2
      · simp only [f, Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        exfalso
        have hxy : y = x := by
          rcases (key x y).mp h1 with h3 | h3
          · exact h3
          · rw [h3, hx]
        subst hxy
        rcases keyout y with h4 | h4
        · rw [h4] at h2; simp at h2
        · rw [h4, hx] at h2; simp at h2
      · simp only [f, Prod.mk.injEq] at h
        obtain ⟨h1, -⟩ := h
        have hxy : y = x := by
          rcases (key x y).mp h1 with h3 | h3
          · exact h3
          · rw [h3, hx]
        subst hxy
        rfl
    · rintro ⟨q, b⟩
      cases b with
      | false =>
        refine ⟨Sum.inl q.out, ?_⟩
        simp only [f, Quot.out_eq]
        simp
      | true =>
        by_cases ho : σ q.out = q.out
        · refine ⟨Sum.inr ⟨q.out, ho⟩, ?_⟩
          simp only [f, Quot.out_eq]
        · refine ⟨Sum.inl (σ q.out), ?_⟩
          have hq : Quot.mk r (σ q.out) = q := by
            rw [← (key q.out (σ q.out)).mpr (Or.inr rfl), Quot.out_eq]
          simp only [f, hq]
          simp [ho]
  have hc := Nat.card_congr (Equiv.ofBijective f hf)
  rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hc
  rw [hc, mul_comm]

/-- Reversal of a chain. -/
def rev (n : ℕ) (l : Chains n) : Chains n :=
  ⟨l.1.reverse, by rw [List.length_reverse]; exact ⟨l.2.1, (valid_reverse _).2 l.2.2⟩⟩

theorem two_mul_a (n : ℕ) : 2 * a n = (validSet (n - 1)).card + (pal (n - 1)).card := by
  have hS : Same n = fun x y : Chains n => y = x ∨ y = rev n x := by
    funext x y
    apply propext
    show y.1 = x.1 ∨ y.1 = x.1.reverse ↔ _
    constructor
    · rintro (h | h)
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · rintro (h | h)
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
  have e : Chains n ≃ {l // l ∈ validSet (n - 1)} :=
    Equiv.subtypeEquivRight (fun l => (mem_validSet (n - 1) l).symm)
  have : Finite (Chains n) := Finite.of_equiv _ e.symm
  have hinv : Function.Involutive (rev n) := fun x => Subtype.ext (List.reverse_reverse _)
  let e2 : {x : Chains n // rev n x = x} ≃ {l // l ∈ pal (n - 1)} :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_filter.2
        ⟨(mem_validSet _ _).2 x.1.2, congrArg Subtype.val x.2⟩⟩
      invFun := fun l => ⟨⟨l.1, (mem_validSet _ _).1 (Finset.mem_filter.1 l.2).1⟩,
        Subtype.ext (Finset.mem_filter.1 l.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold a
  rw [hS, two_mul_card_quot (rev n) hinv, Nat.card_congr e, Nat.card_congr e2,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_coe]

theorem two_mul_a_eq_tot (n : ℕ) : 2 * a n = tot (n - 1) := by
  rw [two_mul_a, card_validSet, card_pal]
  rfl

theorem a_small : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 3 ∧ a 3 = 4 ∧ a 4 = 10 ∧ a 5 = 18 ∧ a 6 = 42 ∧
    a 7 = 84 ∧ a 8 = 192 ∧ a 9 = 409 := by
  have t0 : tot 0 = 2 := by decide
  have t1 : tot 1 = 6 := by decide
  have t2 : tot 2 = 8 := by decide
  have t3 : tot 3 = 20 := by decide
  have t4 : tot 4 = 36 := by decide
  have t5 : tot 5 = 84 := by decide
  have t6 : tot 6 = 168 := by decide
  have t7 : tot 7 = 384 := by decide
  have t8 : tot 8 = 818 := by decide
  have e0 : 2 * a 0 = tot 0 := two_mul_a_eq_tot 0
  have e1 : 2 * a 1 = tot 0 := two_mul_a_eq_tot 1
  have e2 : 2 * a 2 = tot 1 := two_mul_a_eq_tot 2
  have e3 : 2 * a 3 = tot 2 := two_mul_a_eq_tot 3
  have e4 : 2 * a 4 = tot 3 := two_mul_a_eq_tot 4
  have e5 : 2 * a 5 = tot 4 := two_mul_a_eq_tot 5
  have e6 : 2 * a 6 = tot 5 := two_mul_a_eq_tot 6
  have e7 : 2 * a 7 = tot 6 := two_mul_a_eq_tot 7
  have e8 : 2 * a 8 = tot 7 := two_mul_a_eq_tot 8
  have e9 : 2 * a 9 = tot 8 := two_mul_a_eq_tot 9
  omega

theorem h1_main : OMA.R_oeis_a306334_R1.H1 := by
  unfold OMA.R_oeis_a306334_R1.H1
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
  have e : ∀ j, j ≤ 9 → 2 * a (m + 10 - j) = tot (m + 9 - j) := by
    intro j hj
    have h := two_mul_a_eq_tot (m + 10 - j)
    rwa [show m + 10 - j - 1 = m + 9 - j by omega] at h
  have h0 := e 0 (by norm_num)
  have h1 := e 1 (by norm_num)
  have h2 := e 2 (by norm_num)
  have h3 := e 3 (by norm_num)
  have h4 := e 4 (by norm_num)
  have h6 := e 6 (by norm_num)
  have h7 := e 7 (by norm_num)
  have h8 := e 8 (by norm_num)
  have h9 := e 9 (by norm_num)
  have hr := tot_rec m
  simp only [Nat.sub_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega,
    show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega,
    show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega,
    show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega,
    show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega,
    show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega,
    show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega,
    show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega] at h0 h1 h2 h3 h4 h6 h7 h8 h9 ⊢
  zify at h0 h1 h2 h3 h4 h6 h7 h8 h9
  linarith

/-! Section: Power series -/

theorem coeff_mul_D (A : ℕ → ℚ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk A *
        ((1 - 2 * PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) *
          (1 - 2 * PowerSeries.X ^ 2 - PowerSeries.X ^ 4 + PowerSeries.X ^ 6))) =
      shiftAt A n 0 - 2 * shiftAt A n 1 - 3 * shiftAt A n 2 + 5 * shiftAt A n 3
        + shiftAt A n 4 + 2 * shiftAt A n 6 - 3 * shiftAt A n 7 - shiftAt A n 8
        + shiftAt A n 9 := by
  have hD : (PowerSeries.mk A *
        ((1 - 2 * PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) *
          (1 - 2 * PowerSeries.X ^ 2 - PowerSeries.X ^ 4 + PowerSeries.X ^ 6)) : PowerSeries ℚ) =
      PowerSeries.mk A * PowerSeries.X ^ 0 - PowerSeries.C (2 : ℚ) * (PowerSeries.mk A * PowerSeries.X ^ 1)
        - PowerSeries.C (3 : ℚ) * (PowerSeries.mk A * PowerSeries.X ^ 2)
        + PowerSeries.C (5 : ℚ) * (PowerSeries.mk A * PowerSeries.X ^ 3)
        + PowerSeries.mk A * PowerSeries.X ^ 4
        + PowerSeries.C (2 : ℚ) * (PowerSeries.mk A * PowerSeries.X ^ 6)
        - PowerSeries.C (3 : ℚ) * (PowerSeries.mk A * PowerSeries.X ^ 7)
        - PowerSeries.mk A * PowerSeries.X ^ 8
        + PowerSeries.mk A * PowerSeries.X ^ 9 := by
    simp only [map_ofNat]
    ring
  rw [hD]
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk, shiftAt]

theorem h2_of_seq (A : ℕ → ℚ)
    (h0 : A 0 = 1 ∧ A 1 = 1 ∧ A 2 = 3 ∧ A 3 = 4 ∧ A 4 = 10 ∧ A 5 = 18 ∧ A 6 = 42 ∧
      A 7 = 84 ∧ A 8 = 192 ∧ A 9 = 409)
    (hrec : ∀ n : ℕ, 10 ≤ n → A n = 2 * A (n - 1) + 3 * A (n - 2) - 5 * A (n - 3)
      - A (n - 4) - 2 * A (n - 6) + 3 * A (n - 7) + A (n - 8) - A (n - 9)) :
    PowerSeries.mk A *
        ((1 - 2 * PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) *
          (1 - 2 * PowerSeries.X ^ 2 - PowerSeries.X ^ 4 + PowerSeries.X ^ 6)) =
      1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 - PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 5
        + PowerSeries.X ^ 6 - PowerSeries.X ^ 7 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h0
  ext n
  rw [coeff_mul_D]
  have h2X : ∀ k : ℕ, (2 * PowerSeries.X ^ k : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) * PowerSeries.X ^ k := by
    intro k; rw [map_ofNat]
  rw [h2X, h2X]
  simp only [map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_C_mul]
  by_cases hn : n < 10
  · interval_cases n <;> simp [shiftAt, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] <;> norm_num
  · replace hn : 10 ≤ n := by omega
    have h := hrec n hn
    simp only [shiftAt, if_pos (show 0 ≤ n by omega), if_pos (show 1 ≤ n by omega),
      if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega),
      if_pos (show 6 ≤ n by omega), if_pos (show 7 ≤ n by omega), if_pos (show 8 ≤ n by omega),
      if_pos (show 9 ≤ n by omega), Nat.sub_zero]
    simp only [if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 5 by omega),
      if_neg (show n ≠ 6 by omega), if_neg (show n ≠ 7 by omega)]
    linarith

theorem h2_main : OMA.R_oeis_a306334_R1.H2 := by
  unfold OMA.R_oeis_a306334_R1.H2
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9⟩ := a_small
  have hmk : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) + 1 =
      PowerSeries.mk (fun n => (a n : ℚ)) := by
    ext n
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn
      simp [ha0]
    · simp [hn]
  rw [hmk]
  apply h2_of_seq
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9]
  · intro n hn
    have h := h1_main n hn
    exact_mod_cast h

end A306334


theorem OMA.solution : OMA.R_oeis_a306334_R1.H1 := A306334.h1_main
