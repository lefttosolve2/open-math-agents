import OMAStatements.S_oeis_a220037
import Mathlib

namespace OMA.S_oeis_a220037
namespace BarkerCounting
open Finset

abbrev CD (q Rp : ℕ) := Fin (q ^ (Rp + 1))

variable {q Rp : ℕ}

def col (c : CD q Rp) : Fin (Rp + 1) → Fin q := finFunctionFinEquiv.symm c

def LexOK {α : Type} (x y : α → Fin q) : List α → Prop
  | [] => True
  | c :: t => x c < y c ∨ (x c = y c ∧ LexOK x y t)

theorem cons_lt_cons' {α : Type} [LinearOrder α] (a b : α) (l m : List α) :
    a :: l < b :: m ↔ a < b ∨ (a = b ∧ l < m) := by
  show List.Lex (· < ·) (a :: l) (b :: m) ↔ _
  constructor
  · intro h
    cases h with
    | cons h => exact Or.inr ⟨rfl, h⟩
    | rel h => exact Or.inl h
  · rintro (h | ⟨rfl, h⟩)
    · exact .rel h
    · exact .cons h

theorem cons_le_cons' {α : Type} [LinearOrder α] (a b : α) (l m : List α) :
    a :: l ≤ b :: m ↔ a < b ∨ (a = b ∧ l ≤ m) := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq (a := l), cons_lt_cons']
  simp only [List.cons.injEq]
  constructor
  · rintro ((h | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inl h2⟩
    · exact Or.inr ⟨h1, Or.inr h2⟩
  · rintro (h | ⟨h1, h2 | h2⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr ⟨h1, h2⟩

theorem lexok_iff {α : Type} (x y : α → Fin q) (l : List α) :
    (l.map x ≤ l.map y) ↔ LexOK x y l := by
  induction l with
  | nil => simp [LexOK]
  | cons c t ih =>
    simp only [List.map_cons, LexOK]
    rw [cons_le_cons', ih]

def lo (rd : Bool) (i : Fin Rp) : Fin (Rp + 1) := if rd then i.castSucc else i.succ
def hi (rd : Bool) (i : Fin Rp) : Fin (Rp + 1) := if rd then i.succ else i.castSucc

theorem rows_iff (rd : Bool) {L : ℕ} (B : Fin (Rp + 1) → Fin L → Fin q) :
    (if rd then Monotone (fun i => List.ofFn (B i)) else Antitone (fun i => List.ofFn (B i))) ↔
    ∀ i : Fin Rp, List.ofFn (B (lo rd i)) ≤ List.ofFn (B (hi rd i)) := by
  cases rd
  · simp only [Bool.false_eq_true, if_false, lo, hi]
    rw [Fin.antitone_iff_succ_le]
  · simp only [if_true, lo, hi]
    rw [Fin.monotone_iff_le_succ]

theorem ofFn_col {L : ℕ} (s : Fin L → CD q Rp) (B : Fin (Rp + 1) → Fin L → Fin q)
    (hB : ∀ i j, B i j = col (s j) i) (x : Fin (Rp + 1)) :
    List.ofFn (B x) = (List.ofFn s).map (fun c => col c x) := by
  rw [List.map_ofFn]
  congr 1
  funext j
  exact hB x j

def colrel (cd : Bool) (c c' : CD q Rp) : Prop :=
  if cd then List.ofFn (col c) ≤ List.ofFn (col c') else List.ofFn (col c') ≤ List.ofFn (col c)

theorem cols_iff (cd : Bool) {L : ℕ} (s : Fin L → CD q Rp) (B : Fin (Rp + 1) → Fin L → Fin q)
    (hB : ∀ i j, B i j = col (s j) i) :
    (if cd then Monotone (fun j => List.ofFn (fun i => B i j))
      else Antitone (fun j => List.ofFn (fun i => B i j))) ↔
    List.IsChain (colrel cd) (List.ofFn s) := by
  have e : (fun j => List.ofFn (fun i => B i j)) = fun j => List.ofFn (col (s j)) := by
    funext j; congr 1; funext i; exact hB i j
  rw [e]
  have e2 : List.ofFn (fun j => List.ofFn (col (s j))) = (List.ofFn s).map (fun c => List.ofFn (col c)) := by
    rw [List.map_ofFn]; rfl
  cases cd
  · simp only [Bool.false_eq_true, if_false]
    rw [← List.sortedGE_ofFn_iff (f := fun j : Fin L => List.ofFn (col (s j))), List.sortedGE_iff_isChain, e2,
      List.isChain_map]
    rfl
  · simp only [if_true]
    rw [← List.sortedLE_ofFn_iff (f := fun j : Fin L => List.ofFn (col (s j))), List.sortedLE_iff_isChain, e2,
      List.isChain_map]
    rfl

-- masks
def bitsOfList (l : List ℕ) : ℕ := l.foldr (fun k a => 2 ^ k ||| a) 0

theorem testBit_bitsOfList (l : List ℕ) (j : ℕ) : (bitsOfList l).testBit j = true ↔ j ∈ l := by
  induction l with
  | nil => simp [bitsOfList]
  | cons k l ih =>
    simp only [bitsOfList, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow]
    simp [eq_comm]

def eqmask (rd : Bool) (c : CD q Rp) : ℕ :=
  bitsOfList (((List.finRange Rp).filter (fun i => col c (lo rd i) = col c (hi rd i))).map Fin.val)

def badmask (rd : Bool) (c : CD q Rp) : ℕ :=
  bitsOfList (((List.finRange Rp).filter (fun i => col c (hi rd i) < col c (lo rd i))).map Fin.val)

theorem testBit_eqmask (rd : Bool) (c : CD q Rp) (j : ℕ) :
    (eqmask rd c).testBit j = true ↔ ∃ i : Fin Rp, i.val = j ∧ col c (lo rd i) = col c (hi rd i) := by
  unfold eqmask
  rw [testBit_bitsOfList]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨a, h1, h2⟩; exact ⟨a, h2, h1⟩
  · rintro ⟨a, h1, h2⟩; exact ⟨a, h2, h1⟩

theorem testBit_badmask (rd : Bool) (c : CD q Rp) (j : ℕ) :
    (badmask rd c).testBit j = true ↔ ∃ i : Fin Rp, i.val = j ∧ col c (hi rd i) < col c (lo rd i) := by
  unfold badmask
  rw [testBit_bitsOfList]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨a, h1, h2⟩; exact ⟨a, h2, h1⟩
  · rintro ⟨a, h1, h2⟩; exact ⟨a, h2, h1⟩

def okfl (rd : Bool) (fl : ℕ) (c : CD q Rp) : Prop := (fl &&& badmask rd c) = 0
instance (rd : Bool) (fl : ℕ) (c : CD q Rp) : Decidable (okfl rd fl c) := by unfold okfl; infer_instance

def flnext (rd : Bool) (fl : ℕ) (c : CD q Rp) : ℕ := fl &&& eqmask rd c

theorem okfl_iff (rd : Bool) (fl : ℕ) (c : CD q Rp) :
    okfl rd fl c ↔ ∀ i : Fin Rp, fl.testBit i.val = true → ¬ (col c (hi rd i) < col c (lo rd i)) := by
  unfold okfl
  constructor
  · intro h i hf hlt
    have : (fl &&& badmask rd c).testBit i.val = true := by
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hf, (testBit_badmask rd c i.val).2 ⟨i, rfl, hlt⟩⟩
    rw [h] at this
    simp at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_contra hne
    simp only [Bool.and_eq_true, ne_eq, Bool.not_eq_false] at hne
    obtain ⟨hj1, hj2⟩ := hne
    obtain ⟨i, rfl, hlt⟩ := (testBit_badmask rd c j).1 hj2
    exact h i hj1 hlt

theorem testBit_flnext (rd : Bool) (fl : ℕ) (c : CD q Rp) (j : ℕ) :
    (flnext rd fl c).testBit j = true ↔
      (fl.testBit j = true ∧ ∃ i : Fin Rp, i.val = j ∧ col c (lo rd i) = col c (hi rd i)) := by
  unfold flnext
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_eqmask]

def LexRest (rd : Bool) (fl : ℕ) (u : List (CD q Rp)) : Prop :=
  ∀ i : Fin Rp, fl.testBit i.val = true → LexOK (fun c => col c (lo rd i)) (fun c => col c (hi rd i)) u

theorem lexrest_cons (rd : Bool) (fl : ℕ) (c : CD q Rp) (u : List (CD q Rp)) :
    LexRest rd fl (c :: u) ↔ okfl rd fl c ∧ LexRest rd (flnext rd fl c) u := by
  rw [okfl_iff]
  unfold LexRest
  constructor
  · intro h
    refine ⟨fun i hf hlt => ?_, fun i hf => ?_⟩
    · have := h i hf
      simp only [LexOK] at this
      rcases this with h1 | ⟨h1, _⟩
      · exact absurd h1 (not_lt.2 hlt.le)
      · rw [h1] at hlt; exact lt_irrefl _ hlt
    · rw [testBit_flnext] at hf
      obtain ⟨h1, i', hi', h2⟩ := hf
      have hii : i' = i := Fin.ext hi'
      subst hii
      have := h i' h1
      simp only [LexOK] at this
      rcases this with h3 | ⟨_, h3⟩
      · exact absurd h3 (by rw [h2]; exact lt_irrefl _)
      · exact h3
  · rintro ⟨h1, h2⟩ i hf
    simp only [LexOK]
    by_cases hlt : col c (lo rd i) < col c (hi rd i)
    · exact Or.inl hlt
    · have hle := h1 i hf
      have heq : col c (lo rd i) = col c (hi rd i) := le_antisymm (not_lt.1 hle) (not_lt.1 hlt)
      refine Or.inr ⟨heq, h2 i ?_⟩
      rw [testBit_flnext]
      exact ⟨hf, i, rfl, heq⟩

-- windows
def Wn (p c n : Option (CD q Rp)) (k : ℤ) : Option (CD q Rp) :=
  if k = -1 then p else if k = 0 then c else if k = 1 then n else none

def nbv (p c n : Option (CD q Rp)) (i : Fin (Rp + 1)) (d : ℤ × ℤ) : Option (Fin q) :=
  (Wn p c n d.2).bind (fun c' =>
    if h : 0 ≤ (i : ℤ) + d.1 ∧ ((i : ℤ) + d.1).toNat < Rp + 1 then
      some (col c' ⟨((i : ℤ) + d.1).toNat, h.2⟩) else none)

variable [NeZero q]

def rowmin (offs : List (ℤ × ℤ)) (p : Option (CD q Rp)) (c : CD q Rp) (n : Option (CD q Rp))
    (i : Fin (Rp + 1)) : Fin q :=
  ((offs.filterMap (nbv p (some c) n i)).foldl min (col c i))

instance : NeZero (q ^ (Rp + 1)) := ⟨pow_ne_zero _ (NeZero.ne q)⟩

def wm (offs : List (ℤ × ℤ)) (p : Option (CD q Rp)) (c : CD q Rp) (n : Option (CD q Rp)) : CD q Rp :=
  finFunctionFinEquiv (fun i : Fin (Rp + 1) => rowmin offs p c n i)

def outAux (offs : List (ℤ × ℤ)) : Option (CD q Rp) → List (CD q Rp) → List (CD q Rp)
  | _, [] => []
  | p, c :: u => wm offs p c u.head? :: outAux offs (some c) u

abbrev ST (q Rp : ℕ) := Option (CD q Rp) × CD q Rp × ℕ

def nxt (rd : Bool) (t : ST q Rp) (c' : CD q Rp) : ST q Rp := (some t.2.1, c', flnext rd t.2.2 c')

def ContU (rd cd : Bool) (offs : List (ℤ × ℤ)) : ST q Rp → List (CD q Rp) → List (CD q Rp) → Prop
  | t, [], m => m = [wm offs t.1 t.2.1 none]
  | _, _ :: _, [] => False
  | t, c' :: u, g :: m' =>
      (colrel cd t.2.1 c' ∧ okfl rd t.2.2 c' ∧ wm offs t.1 t.2.1 (some c') = g) ∧
        ContU rd cd offs (nxt rd t c') u m'

theorem contU_iff (rd cd : Bool) (offs : List (ℤ × ℤ)) (u : List (CD q Rp)) :
    ∀ (t : ST q Rp) (m : List (CD q Rp)), ContU rd cd offs t u m ↔
      (List.IsChain (colrel cd) (t.2.1 :: u) ∧ LexRest rd t.2.2 u ∧ outAux offs t.1 (t.2.1 :: u) = m) := by
  induction u with
  | nil =>
    intro t m
    have h0 : LexRest rd t.2.2 ([] : List (CD q Rp)) := fun i _ => trivial
    simp only [ContU, outAux, List.head?_nil, List.isChain_singleton, true_and, h0]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  | cons c' u ih =>
    intro t m
    cases m with
    | nil => simp [ContU, outAux]
    | cons g m' =>
      simp only [ContU, ih, nxt, List.isChain_cons_cons, lexrest_cons, outAux, List.cons.injEq, List.head?_cons]
      tauto

def E {n : ℕ} : (Fin (Rp + 1) → Fin n → Fin q) ≃ (Fin n → CD q Rp) :=
  (Equiv.piComm (fun _ _ => Fin q)).trans (Equiv.piCongrRight (fun _ => finFunctionFinEquiv))

theorem col_E {n : ℕ} (B : Fin (Rp + 1) → Fin n → Fin q) (i : Fin (Rp + 1)) (j : Fin n) :
    col (E B j) i = B i j := by
  simp [E, col, Equiv.piCongrRight, Equiv.piComm]

def SortedG (rd cd : Bool) {n : ℕ} (B : Fin (Rp + 1) → Fin n → Fin q) : Prop :=
  (if rd then Monotone (fun i => List.ofFn (B i)) else Antitone (fun i => List.ofFn (B i))) ∧
  (if cd then Monotone (fun j => List.ofFn (fun i => B i j))
      else Antitone (fun j => List.ofFn (fun i => B i j)))

noncomputable instance (rd cd : Bool) {n : ℕ} (B : Fin (Rp + 1) → Fin n → Fin q) : Decidable (SortedG rd cd B) :=
  Classical.propDecidable _

def GoodL (rd cd : Bool) (l : List (CD q Rp)) : Prop :=
  (∀ i : Fin Rp, LexOK (fun c => col c (lo rd i)) (fun c => col c (hi rd i)) l) ∧
    List.IsChain (colrel cd) l

theorem sorted_iff (rd cd : Bool) {n : ℕ} (B : Fin (Rp + 1) → Fin n → Fin q) :
    SortedG rd cd B ↔ GoodL rd cd (List.ofFn (E B)) := by
  have hB : ∀ i j, B i j = col (E B j) i := fun i j => (col_E B i j).symm
  unfold SortedG GoodL
  rw [rows_iff, cols_iff cd (E B) B hB]
  apply and_congr_left'
  apply forall_congr'
  intro i
  rw [ofFn_col (E B) B hB, ofFn_col (E B) B hB, lexok_iff]

def colAt {n : ℕ} (s : Fin n → CD q Rp) (k : ℤ) : Option (CD q Rp) :=
  if h : 0 ≤ k ∧ k.toNat < n then some (s ⟨k.toNat, h.2⟩) else none

theorem colAt_eq_some {n : ℕ} (s : Fin n → CD q Rp) (k : ℤ) (c' : CD q Rp) :
    colAt s k = some c' ↔ ∃ j' : Fin n, (j' : ℤ) = k ∧ s j' = c' := by
  unfold colAt
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · intro e; exact ⟨⟨k.toNat, h.2⟩, by simp; omega, e⟩
    · rintro ⟨j', hj', e⟩
      have : j' = ⟨k.toNat, h.2⟩ := Fin.ext (by simp; omega)
      rw [← this]; exact e
  · simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro j' hj'
    exfalso; apply h; refine ⟨by omega, ?_⟩
    have := j'.2; omega

theorem nbv_some (p c n : Option (CD q Rp)) (i : Fin (Rp + 1)) (d : ℤ × ℤ) (x : Fin q) :
    nbv p c n i d = some x ↔
      ∃ c' : CD q Rp, Wn p c n d.2 = some c' ∧ ∃ i' : Fin (Rp + 1), (i' : ℤ) = i + d.1 ∧ x = col c' i' := by
  unfold nbv
  cases hw : Wn p c n d.2 with
  | none => simp
  | some c' =>
    simp only [Option.bind_some, Option.some.injEq]
    split_ifs with h
    · simp only [Option.some.injEq]
      constructor
      · intro e; exact ⟨c', rfl, ⟨⟨((i : ℤ) + d.1).toNat, h.2⟩, by simp; omega, e.symm⟩⟩
      · rintro ⟨c'', e1, i', hi', e2⟩
        have : c'' = c' := e1.symm
        subst this
        have : i' = ⟨((i : ℤ) + d.1).toNat, h.2⟩ := Fin.ext (by simp; omega)
        rw [← this]; exact e2.symm
    · simp only [reduceCtorEq, false_iff, not_exists, not_and]
      intro c'' e1 i' hi'
      exfalso; apply h; refine ⟨by omega, ?_⟩
      have := i'.2; omega

theorem foldl_min_le_init {α : Type} [LinearOrder α] (l : List α) (a : α) : l.foldl min a ≤ a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x l ih => exact le_trans (ih _) (min_le_left _ _)

theorem foldl_min_le_mem {α : Type} [LinearOrder α] (l : List α) (a x : α) (h : x ∈ l) :
    l.foldl min a ≤ x := by
  induction l generalizing a with
  | nil => simp at h
  | cons y l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_trans (foldl_min_le_init _ _) (min_le_right _ _)
    · exact ih _ h

theorem le_foldl_min {α : Type} [LinearOrder α] (l : List α) (a b : α) (ha : b ≤ a)
    (h : ∀ x ∈ l, b ≤ x) : b ≤ l.foldl min a := by
  induction l generalizing a with
  | nil => exact ha
  | cons y l ih =>
    simp only [List.foldl_cons]
    exact ih _ (le_min ha (h y (List.mem_cons_self))) (fun x hx => h x (List.mem_cons_of_mem _ hx))

def minNbG (nb : ℕ → ℕ → ℕ → ℕ → Prop) [∀ i j i' j', Decidable (nb i j i' j')] {r c : ℕ}
    (A : Fin r → Fin c → Fin q) : Fin r → Fin c → Fin q := fun i j =>
  ((Finset.univ : Finset (Fin r × Fin c)).filter (fun p => nb i j p.1 p.2)).inf (fun p => A p.1 p.2)

theorem Wn_eq {n : ℕ} (s : Fin n → CD q Rp) (j : Fin n) (d : ℤ × ℤ)
    (hd : d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1) :
    Wn (colAt s ((j : ℤ) - 1)) (some (s j)) (colAt s ((j : ℤ) + 1)) d.2 = colAt s ((j : ℤ) + d.2) := by
  unfold Wn
  rcases hd with h | h | h
  · rw [if_pos h, h]; rfl
  · rw [if_neg (by omega), if_pos h, h]
    simp only [add_zero, colAt]
    rw [dif_pos ⟨by omega, by have := j.2; omega⟩]
    congr 2
  · rw [if_neg (by omega), if_neg (by omega), if_pos h, h]

theorem minNb_eq (offs : List (ℤ × ℤ)) (nb : ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ i j i' j', Decidable (nb i j i' j')]
    (hnb : ∀ i j i' j' : ℕ, nb i j i' j' ↔
      ((i' = i ∧ j' = j) ∨ ∃ d ∈ offs, (i' : ℤ) = i + d.1 ∧ (j' : ℤ) = j + d.2))
    (hoffs : ∀ d ∈ offs, d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1) {n : ℕ}
    (B : Fin (Rp + 1) → Fin n → Fin q) (i : Fin (Rp + 1)) (j : Fin n) :
    minNbG nb B i j = rowmin offs (colAt (E B) ((j : ℤ) - 1)) (E B j) (colAt (E B) ((j : ℤ) + 1)) i := by
  unfold minNbG rowmin
  rw [col_E]
  apply le_antisymm
  · apply le_foldl_min
    · have hm : (i, j) ∈ (Finset.univ : Finset (Fin (Rp + 1) × Fin n)).filter
          (fun p => nb (i : ℕ) (j : ℕ) p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (hnb _ _ _ _).2 (Or.inl ⟨rfl, rfl⟩)⟩
      exact Finset.inf_le (f := fun p : Fin (Rp + 1) × Fin n => B p.1 p.2) hm
    · intro x hx
      obtain ⟨d, hd, hx⟩ := List.mem_filterMap.1 hx
      obtain ⟨c', hc', i', hi', rfl⟩ := (nbv_some _ _ _ _ _ _).1 hx
      rw [Wn_eq _ _ _ (hoffs d hd)] at hc'
      obtain ⟨j', hj', rfl⟩ := (colAt_eq_some _ _ _).1 hc'
      rw [col_E]
      have hm : (i', j') ∈ (Finset.univ : Finset (Fin (Rp + 1) × Fin n)).filter
          (fun p => nb (i : ℕ) (j : ℕ) p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (hnb _ _ _ _).2 (Or.inr ⟨d, hd, by simpa using hi', by simpa using hj'⟩)⟩
      exact Finset.inf_le (f := fun p : Fin (Rp + 1) × Fin n => B p.1 p.2) hm
  · apply Finset.le_inf
    intro p hp
    have := (hnb _ _ _ _).1 (Finset.mem_filter.1 hp).2
    rcases this with ⟨h1, h2⟩ | ⟨d, hd, h1, h2⟩
    · have e1 : p.1 = i := Fin.ext h1
      have e2 : p.2 = j := Fin.ext h2
      rw [e1, e2]
      exact foldl_min_le_init _ _
    · apply foldl_min_le_mem
      apply List.mem_filterMap.2
      refine ⟨d, hd, (nbv_some _ _ _ _ _ _).2 ⟨E B p.2, ?_, p.1, by simpa using h1, (col_E B _ _).symm⟩⟩
      rw [Wn_eq _ _ _ (hoffs d hd)]
      exact (colAt_eq_some _ _ _).2 ⟨p.2, by simpa using h2, rfl⟩

-- list-level outputs
theorem outAux_length (offs : List (ℤ × ℤ)) (p : Option (CD q Rp)) (l : List (CD q Rp)) :
    (outAux offs p l).length = l.length := by
  induction l generalizing p with
  | nil => rfl
  | cons c u ih => simp [outAux, ih]

theorem outAux_getElem (offs : List (ℤ × ℤ)) (l : List (CD q Rp)) :
    ∀ (p : Option (CD q Rp)) (j : ℕ) (hj : j < (outAux offs p l).length),
      (outAux offs p l)[j] = wm offs (if j = 0 then p else l[j - 1]?)
        (l[j]'(by rwa [outAux_length] at hj)) l[j + 1]? := by
  induction l with
  | nil => intro p j hj; simp [outAux] at hj
  | cons c u ih =>
    intro p j hj
    cases j with
    | zero => cases u <;> simp [outAux]
    | succ j =>
      simp only [outAux, List.getElem_cons_succ]
      rw [ih (some c) j (by simpa [outAux] using hj)]
      cases j with
      | zero => simp
      | succ j => simp

theorem col_wm (offs : List (ℤ × ℤ)) (p : Option (CD q Rp)) (c : CD q Rp) (n : Option (CD q Rp))
    (i : Fin (Rp + 1)) : col (wm offs p c n) i = rowmin offs p c n i := by
  simp [col, wm]

theorem ofFn_getElem?_colAt {n : ℕ} (s : Fin n → CD q Rp) (k : ℕ) :
    (List.ofFn s)[k]? = colAt s (k : ℤ) := by
  unfold colAt
  by_cases h : k < n
  · rw [dif_pos ⟨by omega, by simpa using h⟩]
    simp [List.getElem?_ofFn, h]
  · rw [dif_neg (by simp; omega)]
    simp [h]

theorem outAux_ofFn_col (offs : List (ℤ × ℤ)) {n : ℕ} (s : Fin n → CD q Rp) (j : Fin n)
    (hj : (j : ℕ) < (outAux offs none (List.ofFn s)).length) (i : Fin (Rp + 1)) :
    col ((outAux offs none (List.ofFn s))[(j : ℕ)]) i =
      rowmin offs (colAt s ((j : ℤ) - 1)) (s j) (colAt s ((j : ℤ) + 1)) i := by
  rw [outAux_getElem offs _ none j hj, col_wm]
  have e1 : (if (j : ℕ) = 0 then none else (List.ofFn s)[(j : ℕ) - 1]?) = colAt s ((j : ℤ) - 1) := by
    by_cases h0 : (j : ℕ) = 0
    · rw [if_pos h0]
      unfold colAt
      rw [dif_neg (by omega)]
    · rw [if_neg h0, ofFn_getElem?_colAt]
      congr 1
      omega
  have e2 : (List.ofFn s)[(j : ℕ) + 1]? = colAt s ((j : ℤ) + 1) := by
    rw [ofFn_getElem?_colAt]
    congr 1
  have e3 : (List.ofFn s)[(j : ℕ)]'(by simpa using j.2) = s j := by simp
  rw [e1, e2, e3]

def Dec {n : ℕ} (m : List (CD q Rp)) : Fin (Rp + 1) → Fin n → Fin q :=
  fun i j => col (m.getD j 0) i

theorem minNbG_eq_Dec (offs : List (ℤ × ℤ)) (nb : ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ i j i' j', Decidable (nb i j i' j')]
    (hnb : ∀ i j i' j' : ℕ, nb i j i' j' ↔
      ((i' = i ∧ j' = j) ∨ ∃ d ∈ offs, (i' : ℤ) = i + d.1 ∧ (j' : ℤ) = j + d.2))
    (hoffs : ∀ d ∈ offs, d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1) {n : ℕ}
    (B : Fin (Rp + 1) → Fin n → Fin q) :
    minNbG nb B = Dec (outAux offs none (List.ofFn (E B))) := by
  funext i j
  have hj : (j : ℕ) < (outAux offs none (List.ofFn (E B))).length := by
    rw [outAux_length]; simp
  rw [minNb_eq offs nb hnb hoffs B i j]
  unfold Dec
  rw [List.getD_eq_getElem _ _ hj, outAux_ofFn_col offs (E B) j hj]

theorem Dec_inj {n : ℕ} (m m' : List (CD q Rp)) (h1 : m.length = n) (h2 : m'.length = n)
    (h : (Dec m : Fin (Rp + 1) → Fin n → Fin q) = Dec m') : m = m' := by
  apply List.ext_getElem (by rw [h1, h2])
  intro j hj hj'
  have e : ∀ i : Fin (Rp + 1), col (m[j]) i = col (m'[j]) i := by
    intro i
    have := congrFun (congrFun h i) ⟨j, by omega⟩
    unfold Dec at this
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] at this
    exact this
  have : col (m[j]) = col (m'[j]) := funext e
  exact finFunctionFinEquiv.symm.injective this

theorem card_eq (rd cd : Bool) (offs : List (ℤ × ℤ)) (nb : ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ i j i' j', Decidable (nb i j i' j')]
    (hnb : ∀ i j i' j' : ℕ, nb i j i' j' ↔
      ((i' = i ∧ j' = j) ∨ ∃ d ∈ offs, (i' : ℤ) = i + d.1 ∧ (j' : ℤ) = j + d.2))
    (hoffs : ∀ d ∈ offs, d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1) (n : ℕ)
    (P : (Fin (Rp + 1) → Fin n → Fin q) → Prop) [DecidablePred P]
    (hP : ∀ B, P B ↔ SortedG rd cd B) :
    (((Finset.univ : Finset (Fin (Rp + 1) → Fin n → Fin q)).filter P).image (minNbG nb)).card =
      Nat.card {m : List (CD q Rp) // m.length = n ∧
        ∃ l : List (CD q Rp), l.length = n ∧ GoodL rd cd l ∧ outAux offs none l = m} := by
  set S := (Finset.univ : Finset (Fin (Rp + 1) → Fin n → Fin q)).filter P with hS
  set g : (Fin (Rp + 1) → Fin n → Fin q) → List (CD q Rp) := fun B => outAux offs none (List.ofFn (E B)) with hg
  have h1 : S.image (minNbG nb) = (S.image g).image Dec := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro B _
    exact minNbG_eq_Dec offs nb hnb hoffs B
  rw [h1, Finset.card_image_of_injOn]
  · have : ∀ m : List (CD q Rp), (m.length = n ∧
        ∃ l : List (CD q Rp), l.length = n ∧ GoodL rd cd l ∧ outAux offs none l = m) ↔ m ∈ S.image g := by
      intro m
      rw [Finset.mem_image]
      constructor
      · rintro ⟨hm, l, hl, hgood, rfl⟩
        subst hl
        refine ⟨E.symm (fun j => l.get j), ?_, ?_⟩
        · rw [hS, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, (hP _).2 ?_⟩
          rw [sorted_iff]
          simpa using hgood
        · simp [hg]
      · rintro ⟨B, hB, rfl⟩
        refine ⟨by simp [hg, outAux_length], List.ofFn (E B), by simp, ?_, rfl⟩
        have := (hP B).1 (Finset.mem_filter.1 hB).2
        rwa [sorted_iff] at this
    rw [Nat.card_congr (Equiv.subtypeEquivRight this)]
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  · intro m hm m' hm' h
    have l1 : ∀ x ∈ S.image g, x.length = n := by
      intro x hx
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.1 hx
      simp [hg, outAux_length]
    exact Dec_inj m m' (l1 m hm) (l1 m' hm') h

instance (cd : Bool) (c c' : CD q Rp) : Decidable (colrel cd c c') := by unfold colrel; infer_instance

def Lang (rd cd : Bool) (offs : List (ℤ × ℤ)) (t : ST q Rp) (m : List (CD q Rp)) : Prop :=
  ∃ u, ContU rd cd offs t u m

theorem lang_nil (rd cd : Bool) (offs : List (ℤ × ℤ)) (t : ST q Rp) : ¬ Lang rd cd offs t [] := by
  rintro ⟨u, h⟩
  cases u with
  | nil => simp [ContU] at h
  | cons c' u => simp [ContU] at h

theorem lang_single (rd cd : Bool) (offs : List (ℤ × ℤ)) (t : ST q Rp) (g : CD q Rp) :
    Lang rd cd offs t [g] ↔ wm offs t.1 t.2.1 none = g := by
  constructor
  · rintro ⟨u, h⟩
    cases u with
    | nil => simp only [ContU, List.cons.injEq, and_true] at h; exact h.symm
    | cons c' u =>
      simp only [ContU] at h
      exact absurd ⟨u, h.2⟩ (lang_nil _ _ _ _)
  · intro h
    exact ⟨[], by simp [ContU, h]⟩

theorem lang_cons (rd cd : Bool) (offs : List (ℤ × ℤ)) (t : ST q Rp) (g h : CD q Rp) (m : List (CD q Rp)) :
    Lang rd cd offs t (g :: h :: m) ↔ ∃ c', colrel cd t.2.1 c' ∧ okfl rd t.2.2 c' ∧
      wm offs t.1 t.2.1 (some c') = g ∧ Lang rd cd offs (nxt rd t c') (h :: m) := by
  constructor
  · rintro ⟨u, hu⟩
    cases u with
    | nil => simp [ContU] at hu
    | cons c' u =>
      simp only [ContU] at hu
      exact ⟨c', hu.1.1, hu.1.2.1, hu.1.2.2, u, hu.2⟩
  · rintro ⟨c', h1, h2, h3, u, hu⟩
    exact ⟨c' :: u, by simp only [ContU]; exact ⟨⟨h1, h2, h3⟩, hu⟩⟩

def init (rd : Bool) (c0 : CD q Rp) : ST q Rp := (none, c0, flnext rd (2 ^ Rp - 1) c0)

theorem lang0_iff (rd cd : Bool) (offs : List (ℤ × ℤ)) (n : ℕ) (m : List (CD q Rp)) :
    (m.length = n + 1 ∧ ∃ l : List (CD q Rp), l.length = n + 1 ∧ GoodL rd cd l ∧ outAux offs none l = m) ↔
    (m.length = n + 1 ∧ ∃ c0, okfl rd (2 ^ Rp - 1) c0 ∧ Lang rd cd offs (init rd c0) m) := by
  apply and_congr_right
  intro hm
  constructor
  · rintro ⟨l, hl, ⟨hlex, hch⟩, hout⟩
    cases l with
    | nil => simp at hl
    | cons c0 u =>
      have hlr : LexRest rd (2 ^ Rp - 1) (c0 :: u) := by
        intro i _
        exact hlex i
      rw [lexrest_cons] at hlr
      refine ⟨c0, hlr.1, u, ?_⟩
      rw [contU_iff]
      exact ⟨hch, hlr.2, hout⟩
  · rintro ⟨c0, hok, u, hu⟩
    rw [contU_iff] at hu
    obtain ⟨hch, hlr, hout⟩ := hu
    refine ⟨c0 :: u, ?_, ⟨?_, hch⟩, hout⟩
    · rw [← hout] at hm
      simpa [outAux_length] using hm
    · have : LexRest rd (2 ^ Rp - 1) (c0 :: u) := by
        rw [lexrest_cons]; exact ⟨hok, hlr⟩
      intro i
      refine this i ?_
      rw [Nat.testBit_two_pow_sub_one]
      simp

def pidx (p : Option (CD q Rp)) : ℕ := p.elim (q ^ (Rp + 1)) Fin.val

def idx (t : ST q Rp) : ℕ := t.2.2 + 2 ^ Rp * (t.2.1.val + q ^ (Rp + 1) * pidx t.1)

theorem idx_inj (t t' : ST q Rp) (h1 : t.2.2 < 2 ^ Rp) (h2 : t'.2.2 < 2 ^ Rp)
    (h : idx t = idx t') : t = t' := by
  obtain ⟨p, c, fl⟩ := t
  obtain ⟨p', c', fl'⟩ := t'
  simp only [idx] at h h1 h2
  have hF : 0 < 2 ^ Rp := by positivity
  have hM : 0 < q ^ (Rp + 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (NeZero.ne q))
  have e1 : fl = fl' := by
    have := congrArg (· % 2 ^ Rp) h
    simp only [Nat.add_mul_mod_self_left] at this
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
  subst e1
  have h3 : c.val + q ^ (Rp + 1) * pidx p = c'.val + q ^ (Rp + 1) * pidx p' := by
    have := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_left hF this
  have e2 : c = c' := by
    have := congrArg (· % q ^ (Rp + 1)) h3
    simp only [Nat.add_mul_mod_self_left] at this
    rw [Nat.mod_eq_of_lt c.2, Nat.mod_eq_of_lt c'.2] at this
    exact Fin.ext this
  subst e2
  have h4 : pidx p = pidx p' := by
    have := Nat.add_left_cancel h3
    exact Nat.eq_of_mul_eq_mul_left hM this
  have e3 : p = p' := by
    cases p with
    | none =>
      cases p' with
      | none => rfl
      | some x => simp only [pidx, Option.elim] at h4; have := x.2; omega
    | some x =>
      cases p' with
      | none => simp only [pidx, Option.elim] at h4; have := x.2; omega
      | some y => simp only [pidx, Option.elim] at h4; exact congrArg some (Fin.ext h4)
  rw [e3]

def allST (q Rp : ℕ) : List (ST q Rp) :=
  (none :: (List.finRange (q ^ (Rp + 1))).map some).flatMap (fun p =>
    (List.finRange (q ^ (Rp + 1))).flatMap (fun c => (List.range (2 ^ Rp)).map (fun fl => (p, c, fl))))

theorem mem_allST (t : ST q Rp) (h : t.2.2 < 2 ^ Rp) : t ∈ allST q Rp := by
  obtain ⟨p, c, fl⟩ := t
  simp only [allST, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_finRange, List.mem_range,
    Prod.mk.injEq]
  refine ⟨p, ?_, c, trivial, fl, h, rfl, rfl, rfl⟩
  cases p with
  | none => exact Or.inl rfl
  | some x => exact Or.inr ⟨x, trivial, rfl⟩

theorem allST_fl (t : ST q Rp) (h : t ∈ allST q Rp) : t.2.2 < 2 ^ Rp := by
  obtain ⟨p, c, fl⟩ := t
  simp only [allST, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at h
  obtain ⟨_, _, _, _, fl', hfl, _, _, rfl⟩ := h
  exact hfl

theorem flnext_lt (rd : Bool) (fl : ℕ) (c : CD q Rp) (h : fl < 2 ^ Rp) : flnext rd fl c < 2 ^ Rp :=
  lt_of_le_of_lt Nat.and_le_left h

def decodeST (q Rp : ℕ) [NeZero q] (k : ℕ) : ST q Rp :=
  ((if k / 2 ^ Rp / q ^ (Rp + 1) < q ^ (Rp + 1) then
      some (Fin.ofNat (q ^ (Rp + 1)) (k / 2 ^ Rp / q ^ (Rp + 1))) else none),
    Fin.ofNat (q ^ (Rp + 1)) (k / 2 ^ Rp % q ^ (Rp + 1)), k % 2 ^ Rp)

theorem decode_idx (t : ST q Rp) (h : t.2.2 < 2 ^ Rp) : decodeST q Rp (idx t) = t := by
  obtain ⟨p, c, fl⟩ := t
  simp only at h
  have hF : 0 < 2 ^ Rp := by positivity
  have hM : 0 < q ^ (Rp + 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (NeZero.ne q))
  have e1 : idx (p, c, fl) % 2 ^ Rp = fl := by
    simp only [idx, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt h
  have e2 : idx (p, c, fl) / 2 ^ Rp = c.val + q ^ (Rp + 1) * pidx p := by
    simp only [idx]
    rw [Nat.add_mul_div_left _ _ hF, Nat.div_eq_of_lt h, zero_add]
  have e3 : idx (p, c, fl) / 2 ^ Rp % q ^ (Rp + 1) = c.val := by
    rw [e2, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt c.2
  have e4 : idx (p, c, fl) / 2 ^ Rp / q ^ (Rp + 1) = pidx p := by
    rw [e2, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt c.2, zero_add]
  unfold decodeST
  rw [e1, e3, e4]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · cases p with
    | none => simp [pidx]
    | some x => simp [pidx, x.2]
  · exact Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt c.2])

theorem decode_valid (k : ℕ) (hk : k < (q ^ (Rp + 1) + 1) * q ^ (Rp + 1) * 2 ^ Rp) :
    idx (decodeST q Rp k) = k ∧ (decodeST q Rp k).2.2 < 2 ^ Rp := by
  have hF : 0 < 2 ^ Rp := by positivity
  have hM : 0 < q ^ (Rp + 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (NeZero.ne q))
  have hpa : k / 2 ^ Rp / q ^ (Rp + 1) < q ^ (Rp + 1) + 1 := by
    rw [Nat.div_lt_iff_lt_mul hM, Nat.div_lt_iff_lt_mul hF]
    nlinarith [hk]
  refine ⟨?_, Nat.mod_lt _ hF⟩
  have hp : pidx (decodeST q Rp k).1 = k / 2 ^ Rp / q ^ (Rp + 1) := by
    unfold decodeST
    simp only
    split_ifs with h
    · simp [pidx, Fin.ofNat, Nat.mod_eq_of_lt h]
    · simp only [pidx, Option.elim]
      omega
  have hc : ((decodeST q Rp k).2.1).val = k / 2 ^ Rp % q ^ (Rp + 1) := by
    simp [decodeST, Fin.ofNat, Nat.mod_mod]
  unfold idx
  rw [hp, hc]
  simp only [decodeST]
  rw [Nat.mod_add_div (k / 2 ^ Rp) (q ^ (Rp + 1)), Nat.mod_add_div k (2 ^ Rp)]

structure Orc (q Rp : ℕ) [NeZero q] (rd cd : Bool) (offs : List (ℤ × ℤ)) where
  cr : ℕ → ℕ → Bool
  bm : ℕ → ℕ
  em : ℕ → ℕ
  hcr : ∀ c c' : CD q Rp, cr c.val c'.val = true ↔ colrel cd c c'
  hbm : ∀ c : CD q Rp, bm c.val = badmask rd c
  hem : ∀ c : CD q Rp, em c.val = eqmask rd c

variable {rd cd : Bool} {offs : List (ℤ × ℤ)}

def rowOfT (o : Orc q Rp rd cd offs) (t : ST q Rp) : List (ℕ × ℕ) :=
  (List.finRange (q ^ (Rp + 1))).filterMap (fun c' =>
    if o.cr t.2.1.val c'.val = true ∧ (t.2.2 &&& o.bm c'.val) = 0 then
      some ((wm offs t.1 t.2.1 (some c')).val,
        (t.2.2 &&& o.em c'.val) + 2 ^ Rp * (c'.val + q ^ (Rp + 1) * t.2.1.val))
    else none)

theorem mem_rowOfT (o : Orc q Rp rd cd offs) (t : ST q Rp) (g k : ℕ) :
    (g, k) ∈ rowOfT o t ↔ ∃ c', colrel cd t.2.1 c' ∧ okfl rd t.2.2 c' ∧
      (wm offs t.1 t.2.1 (some c')).val = g ∧ idx (nxt rd t c') = k := by
  unfold rowOfT
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨c', _, h⟩
    split_ifs at h with hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      refine ⟨c', (o.hcr _ _).1 hc.1, ?_, h.1, ?_⟩
      · unfold okfl
        rw [← o.hbm c']
        exact hc.2
      · rw [← h.2]
        simp only [idx, nxt, flnext, pidx, Option.elim]
        rw [o.hem c']
  · rintro ⟨c', h1, h2, h3, h4⟩
    refine ⟨c', List.mem_finRange _, ?_⟩
    have e1 : o.cr t.2.1.val c'.val = true := (o.hcr _ _).2 h1
    have e2 : (t.2.2 &&& o.bm c'.val) = 0 := by
      rw [o.hbm]; exact h2
    rw [if_pos ⟨e1, e2⟩, h3, ← h4]
    simp only [idx, nxt, flnext, pidx, Option.elim]
    rw [o.hem c']

def sortedTransitions (o : Orc q Rp rd cd offs) (X : List ℕ) : List (ℕ × ℕ) :=
  ((X.flatMap (fun k => rowOfT o (decodeST q Rp k))).insertionSort
    (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))).eraseDups

theorem mem_sortedTransitions (o : Orc q Rp rd cd offs) (X : List ℕ) (g j : ℕ) :
    (g,j) ∈ sortedTransitions o X ↔
      ∃ k ∈ X, (g,j) ∈ rowOfT o (decodeST q Rp k) := by
  simp [sortedTransitions, List.mem_eraseDups]

def sparseDest (dead : ℕ) (r : List (ℕ × ℕ)) (g : ℕ) : ℕ :=
  (r.lookup g).getD dead

def denseTable (m dead : ℕ) (rows : List (List (ℕ × ℕ))) : List (List ℕ) :=
  rows.map (fun r => (List.range m).map (sparseDest dead r))

def sparseLabels (Xs : List (List ℕ)) (r : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  r.flatMap (fun e => (Xs.getD e.2 []).map (fun j => (e.1,j)))

theorem lookup_of_pair_mem {r : List (ℕ × ℕ)} (hn : (r.map Prod.fst).Nodup)
    {g d : ℕ} (h : (g,d) ∈ r) : r.lookup g = some d := by
  induction r with
  | nil => simp at h
  | cons e r ih =>
    obtain ⟨a,b⟩ := e
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with he | hr
    · cases he
      simp [List.lookup]
    · have hg : g ≠ a := by
        intro he
        apply hn.1
        exact List.mem_map.mpr ⟨(g,d),hr,he⟩
      simp [List.lookup, beq_eq_false_iff_ne.mpr hg, ih hn.2 hr]

theorem pair_mem_of_lookup {r : List (ℕ × ℕ)} {g d : ℕ} (h : r.lookup g = some d) :
    (g,d) ∈ r := by
  induction r with
  | nil => simp at h
  | cons e r ih =>
    obtain ⟨a,b⟩ := e
    by_cases hg : g = a
    · subst a
      simp [List.lookup] at h
      subst b
      simp
    · simp [List.lookup, beq_eq_false_iff_ne.mpr hg] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem mem_sparseLabels (Xs : List (List ℕ)) (dead : ℕ) (r : List (ℕ × ℕ))
    (hd : Xs.getD dead [] = []) (hn : (r.map Prod.fst).Nodup) (g j : ℕ) :
    (g,j) ∈ sparseLabels Xs r ↔ j ∈ Xs.getD (sparseDest dead r g) [] := by
  constructor
  · intro h
    obtain ⟨⟨x,d⟩,he,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨k,hk,heq⟩ := List.mem_map.mp hm
    cases heq
    simpa [sparseDest, lookup_of_pair_mem hn he] using hk
  · intro hj
    cases h : r.lookup g with
    | none =>
      have he : sparseDest dead r g = dead := by simp [sparseDest, h]
      rw [he, hd] at hj
      simp at hj
    | some d =>
      exact List.mem_flatMap.mpr ⟨(g,d),pair_mem_of_lookup h,
        List.mem_map.mpr ⟨j, by simpa [sparseDest, h] using hj, rfl⟩⟩

theorem denseTable_getD {m dead : ℕ} {rows : List (List (ℕ × ℕ))}
    {k g : ℕ} (hk : k < rows.length) (hg : g < m) :
    ((denseTable m dead rows).getD k []).getD g 0 =
      sparseDest dead (rows.getD k []) g := by
  simp [denseTable, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hg]

theorem sem_step (o : Orc q Rp rd cd offs) (XL : List ℕ)
    (hv : ∀ k ∈ XL, k < (q ^ (Rp + 1) + 1) * q ^ (Rp + 1) * 2 ^ Rp)
    (g : CD q Rp) (t' : ST q Rp)
    (ht' : t'.2.2 < 2 ^ Rp) :
    (g.val, idx t') ∈ sortedTransitions o XL ↔ ∃ t : ST q Rp, t.2.2 < 2 ^ Rp ∧ idx t ∈ XL ∧
      ∃ c', colrel cd t.2.1 c' ∧ okfl rd t.2.2 c' ∧ wm offs t.1 t.2.1 (some c') = g ∧ t' = nxt rd t c' := by
  rw [mem_sortedTransitions]
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨hk1, hk2⟩ := decode_valid k (hv k hk)
    rw [mem_rowOfT] at h
    obtain ⟨c', h3, h4, h5, h6⟩ := h
    refine ⟨decodeST q Rp k, hk2, by rw [hk1]; exact hk, c', h3, h4, Fin.ext h5, ?_⟩
    exact (idx_inj _ _ (flnext_lt _ _ _ hk2) ht' h6).symm
  · rintro ⟨t, h1, h2, c', h3, h4, h5, h6⟩
    refine ⟨idx t, h2, ?_⟩
    rw [decode_idx t h1, mem_rowOfT]
    exact ⟨c', h3, h4, by rw [h5], by rw [h6]⟩

def finLetters (offs : List (ℤ × ℤ)) (XL : List ℕ) : List ℕ :=
  XL.map (fun k => (wm offs (decodeST q Rp k).1 (decodeST q Rp k).2.1 none).val)

theorem mem_finLetters (offs : List (ℤ × ℤ)) (XL : List ℕ)
    (hv : ∀ k ∈ XL, k < (q ^ (Rp + 1) + 1) * q ^ (Rp + 1) * 2 ^ Rp) (g : CD q Rp) :
    g.val ∈ finLetters (q := q) (Rp := Rp) offs XL ↔ ∃ t : ST q Rp, t.2.2 < 2 ^ Rp ∧ idx t ∈ XL ∧
      wm offs t.1 t.2.1 none = g := by
  unfold finLetters
  simp only [List.mem_map]
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨hk1, hk2⟩ := decode_valid k (hv k hk)
    exact ⟨decodeST q Rp k, hk2, by rw [hk1]; exact hk, Fin.ext h⟩
  · rintro ⟨t, h1, h2, h3⟩
    exact ⟨idx t, h2, by rw [decode_idx t h1, h3]⟩

def accCnt (q Rp : ℕ) [NeZero q] (offs : List (ℤ × ℤ)) (XL : List ℕ) : ℕ :=
  let fl := finLetters (q := q) (Rp := Rp) offs XL
  (Finset.univ.filter (fun g : CD q Rp => g.val ∈ fl)).card

theorem acc_count_labels (offs : List (ℤ × ℤ)) (XL : List ℕ) :
    accCnt q Rp offs XL = (finLetters (q := q) (Rp := Rp) offs XL).dedup.length := by
  let labels := finLetters (q := q) (Rp := Rp) offs XL
  have hbound : ∀ g ∈ labels, g < q ^ (Rp + 1) := by
    intro g hg
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hg
    exact Fin.isLt _
  have heq : (Finset.univ.filter (fun g : CD q Rp => g.val ∈ labels)).image Fin.val = labels.toFinset := by
    ext g
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    exact ⟨fun ⟨i,hi,h⟩ => h ▸ hi, fun hg => ⟨⟨g,hbound g hg⟩,hg,rfl⟩⟩
  have hinj : Function.Injective (Fin.val : CD q Rp → ℕ) := fun _ _ => Fin.ext
  calc
    accCnt q Rp offs XL = ((Finset.univ.filter (fun g : CD q Rp => g.val ∈ labels)).image Fin.val).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ = labels.toFinset.card := congrArg Finset.card heq
    _ = labels.dedup.length := by
      rw [← List.toFinset_card_of_nodup (List.nodup_dedup labels)]
      congr 1
      ext g
      simp [List.mem_dedup]

theorem denseTable_row_bound {m dead limit : ℕ} {rows : List (List (ℕ × ℕ))}
    {k : ℕ} (hk : k < rows.length) (hd : dead < limit)
    (hr : ∀ e ∈ rows.getD k [], e.2 < limit) :
    ((denseTable m dead rows).getD k []).length = m ∧
      ∀ d ∈ (denseTable m dead rows).getD k [], d < limit := by
  have hx : (denseTable m dead rows).getD k [] = (List.range m).map
      (sparseDest dead (rows.getD k [])) := by
    simp [denseTable, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rw [hx]
  refine ⟨by simp, ?_⟩
  intro d h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  cases he : (rows.getD k []).lookup i with
  | none =>
    unfold sparseDest
    rw [he]
    exact hd
  | some j =>
    unfold sparseDest
    rw [he]
    exact hr (i,j) (pair_mem_of_lookup he)

def PK (q Rp : ℕ) [NeZero q] (rd cd : Bool) (offs : List (ℤ × ℤ)) (XL : List ℕ) (m : List (CD q Rp)) : Prop :=
  ∃ t : ST q Rp, t.2.2 < 2 ^ Rp ∧ idx t ∈ XL ∧ Lang rd cd offs t m

theorem PK_cons (o : Orc q Rp rd cd offs) (XL YL : List ℕ)
    (hv : ∀ k ∈ XL, k < (q ^ (Rp + 1) + 1) * q ^ (Rp + 1) * 2 ^ Rp) (g h : CD q Rp) (m : List (CD q Rp))
    (hY : ∀ j, (g.val,j) ∈ sortedTransitions o XL ↔ j ∈ YL) :
    PK q Rp rd cd offs XL (g :: h :: m) ↔ PK q Rp rd cd offs YL (h :: m) := by
  constructor
  · rintro ⟨t, h1, h2, hl⟩
    rw [lang_cons] at hl
    obtain ⟨c', c1, c2, c3, hl⟩ := hl
    refine ⟨nxt rd t c', flnext_lt _ _ _ h1, ?_, hl⟩
    have := (sem_step o XL hv g (nxt rd t c') (flnext_lt _ _ _ h1)).2 ⟨t, h1, h2, c', c1, c2, c3, rfl⟩
    exact (hY _).1 this
  · rintro ⟨t', h1, h2, hl⟩
    have := (sem_step o XL hv g t' h1).1 ((hY _).2 h2)
    obtain ⟨t, t1, t2, c', c1, c2, c3, rfl⟩ := this
    refine ⟨t, t1, t2, ?_⟩
    rw [lang_cons]
    exact ⟨c', c1, c2, c3, hl⟩

theorem PK_single (XL : List ℕ) (hv : ∀ k ∈ XL, k < (q ^ (Rp + 1) + 1) * q ^ (Rp + 1) * 2 ^ Rp)
    (g : CD q Rp) :
    PK q Rp rd cd offs XL [g] ↔ g.val ∈ finLetters (q := q) (Rp := Rp) offs XL := by
  rw [mem_finLetters offs XL hv]
  constructor
  · rintro ⟨t, h1, h2, hl⟩
    exact ⟨t, h1, h2, (lang_single _ _ _ _ _).1 hl⟩
  · rintro ⟨t, h1, h2, h3⟩
    exact ⟨t, h1, h2, (lang_single _ _ _ _ _).2 h3⟩

instance finLen (C : Type) [Fintype C] (n : ℕ) (P : List C → Prop) :
    Finite {l : List C // l.length = n ∧ P l} := by
  have : Finite {l : List C // l.length = n} := inferInstanceAs (Finite (List.Vector C n))
  exact Finite.of_injective (fun x : {l : List C // l.length = n ∧ P l} =>
    (⟨x.1, x.2.1⟩ : {l : List C // l.length = n})) (fun x y h => by
    simp only [Subtype.mk.injEq] at h
    exact Subtype.ext h)

theorem card_succ {C : Type} [Fintype C] (n : ℕ) (P : List C → Prop) (Q : C → List C → Prop)
    (h : ∀ g m', m'.length = n + 1 → (P (g :: m') ↔ Q g m')) :
    Nat.card {m : List C // m.length = n + 2 ∧ P m} =
      ∑ g : C, Nat.card {m : List C // m.length = n + 1 ∧ Q g m} := by
  have e : {m : List C // m.length = n + 2 ∧ P m} ≃ Σ g : C, {m : List C // m.length = n + 1 ∧ Q g m} :=
    { toFun := fun x => match x with
        | ⟨[], hl, _⟩ => absurd hl (by simp)
        | ⟨g :: m', hl, hp⟩ => ⟨g, ⟨m', by simpa using hl, (h g m' (by simpa using hl)).1 hp⟩⟩
      invFun := fun p => ⟨p.1 :: p.2.1, by simp [p.2.2.1], (h p.1 p.2.1 p.2.2.1).2 p.2.2.2⟩
      left_inv := by
        rintro ⟨l, hl, hp⟩
        cases l with
        | nil => simp at hl
        | cons g m' => rfl
      right_inv := by
        rintro ⟨g, m', hl⟩
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]

def stepV (NX : List (List ℕ)) (v : List ℕ) : List ℕ :=
  NX.map (fun row => (row.map (fun j => v.getD j 0)).sum)

def iterV (NX : List (List ℕ)) (ac : List ℕ) : ℕ → List ℕ
  | 0 => ac
  | n + 1 => stepV NX (iterV NX ac n)

theorem sum_map_getD (f : ℕ → ℕ) (row : List ℕ) :
    (row.map f).sum = ∑ i ∈ Finset.range row.length, f (row.getD i 0) := by
  induction row with
  | nil => simp
  | cons a row ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Finset.sum_range_succ', ih]
    simp [add_comm]

theorem iterV_succ (NX : List (List ℕ)) (ac : List ℕ) (n k : ℕ) (hk : k < NX.length) :
    (iterV NX ac (n + 1)).getD k 0 = ((NX.getD k []).map (fun j => (iterV NX ac n).getD j 0)).sum := by
  simp [iterV, stepV, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]

theorem count_PK (o : Orc q Rp rd cd offs) (Ms : List ℕ) (Xs : List (List ℕ)) (NX : List (List ℕ))
    (ac : List ℕ)
    (hN : NX.length = Ms.length)
    (hrow : ∀ k < Ms.length, (NX.getD k []).length = q ^ (Rp + 1) ∧ ∀ j ∈ NX.getD k [], j < Ms.length)
    (hv : ∀ k < Ms.length, ∀ j ∈ Xs.getD k [], j < (q ^ (Rp + 1) + 1) * q ^ (Rp + 1) * 2 ^ Rp)
    (hlink : ∀ k < Ms.length, Ms.getD k 0 = bitsOfList (Xs.getD k []))
    (hstep : ∀ k < Ms.length, ∀ g : CD q Rp, ∀ j, (g.val,j) ∈ sortedTransitions o (Xs.getD k []) ↔
      j ∈ Xs.getD ((NX.getD k []).getD g.val 0) [])
    (hacc : ∀ k < Ms.length, ac.getD k 0 = accCnt q Rp offs (Xs.getD k [])) :
    ∀ (n k : ℕ), k < Ms.length →
      Nat.card {m : List (CD q Rp) // m.length = n + 1 ∧ PK q Rp rd cd offs (Xs.getD k []) m} =
        (iterV NX ac n).getD k 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    simp only [iterV]
    rw [hacc k hk]
    have e : {m : List (CD q Rp) // m.length = 0 + 1 ∧ PK q Rp rd cd offs (Xs.getD k []) m} ≃
        {g : CD q Rp // g.val ∈ finLetters (q := q) (Rp := Rp) offs (Xs.getD k [])} :=
      { toFun := fun x => match x with
          | ⟨[], hl, _⟩ => absurd hl (by simp)
          | ⟨[g], _, hp⟩ => ⟨g, (PK_single _ (hv k hk) _).1 hp⟩
          | ⟨_ :: _ :: _, hl, _⟩ => absurd hl (by simp)
        invFun := fun g => ⟨[g.1], by simp, (PK_single _ (hv k hk) _).2 g.2⟩
        left_inv := by
          rintro ⟨l, hl, hp⟩
          match l, hl, hp with
          | [], hl, _ => simp at hl
          | [g], _, _ => rfl
          | _ :: _ :: _, hl, _ => simp at hl
        right_inv := by
          rintro ⟨g, hg⟩
          rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  | succ n ih =>
    intro k hk
    have hk' : k < NX.length := by rw [hN]; exact hk
    obtain ⟨hlen, hlt⟩ := hrow k hk
    rw [card_succ n (PK q Rp rd cd offs (Xs.getD k []))
      (fun g m' => PK q Rp rd cd offs (Xs.getD ((NX.getD k []).getD g.val 0) []) m')]
    · rw [iterV_succ NX ac n k hk', sum_map_getD, hlen]
      rw [← Fin.sum_univ_eq_sum_range (fun i => (iterV NX ac n).getD ((NX.getD k []).getD i 0) 0)]
      apply Finset.sum_congr rfl
      intro g _
      have hj : (NX.getD k []).getD g.val 0 < Ms.length := by
        apply hlt
        have : g.val < (NX.getD k []).length := by rw [hlen]; exact g.2
        rw [List.getD_eq_getElem _ _ this]
        exact List.getElem_mem _
      exact ih _ hj
    · intro g m' hm'
      cases m' with
      | nil => simp at hm'
      | cons h m =>
        exact PK_cons o _ _ (hv k hk) g h m (hstep k hk g)

def initMask (q Rp : ℕ) [NeZero q] (rd : Bool) : ℕ :=
  bitsOfList (((List.finRange (q ^ (Rp + 1))).filter (fun c0 => decide (okfl rd (2 ^ Rp - 1) c0))).map
    (fun c0 => idx (init rd c0)))

theorem PK_init (rd cd : Bool) (offs : List (ℤ × ℤ)) (XL : List ℕ)
    (hX : bitsOfList XL = initMask q Rp rd) (m : List (CD q Rp)) :
    PK q Rp rd cd offs XL m ↔ ∃ c0, okfl rd (2 ^ Rp - 1) c0 ∧ Lang rd cd offs (init rd c0) m := by
  have hmem : ∀ j, j ∈ XL ↔ (initMask q Rp rd).testBit j = true := by
    intro j
    rw [← hX, testBit_bitsOfList]
  constructor
  · rintro ⟨t, h1, h2, hl⟩
    have h2' := (hmem _).1 h2
    unfold initMask at h2'
    rw [testBit_bitsOfList, List.mem_map] at h2'
    obtain ⟨c0, hc0, he⟩ := h2'
    rw [List.mem_filter] at hc0
    have := idx_inj _ _ (flnext_lt _ _ _ (by
      have : 2 ^ Rp - 1 < 2 ^ Rp := Nat.sub_lt (by positivity) one_pos
      exact this)) h1 he
    subst this
    exact ⟨c0, by simpa using hc0.2, hl⟩
  · rintro ⟨c0, hok, hl⟩
    have hlt : 2 ^ Rp - 1 < 2 ^ Rp := Nat.sub_lt (by positivity) one_pos
    refine ⟨init rd c0, flnext_lt _ _ _ hlt, ?_, hl⟩
    rw [hmem]
    unfold initMask
    rw [testBit_bitsOfList, List.mem_map]
    exact ⟨c0, List.mem_filter.2 ⟨List.mem_finRange _, by simpa using hok⟩, rfl⟩

theorem a_eq (o : Orc q Rp rd cd offs) (nb : ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ i j i' j', Decidable (nb i j i' j')]
    (hnb : ∀ i j i' j' : ℕ, nb i j i' j' ↔
      ((i' = i ∧ j' = j) ∨ ∃ d ∈ offs, (i' : ℤ) = i + d.1 ∧ (j' : ℤ) = j + d.2))
    (hoffs : ∀ d ∈ offs, d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1) (n : ℕ)
    (P : (Fin (Rp + 1) → Fin (n + 1) → Fin q) → Prop) [DecidablePred P]
    (hP : ∀ B, P B ↔ SortedG rd cd B)
    (Ms : List ℕ) (Xs : List (List ℕ)) (NX : List (List ℕ)) (ac : List ℕ)
    (hN : NX.length = Ms.length)
    (hrow : ∀ k < Ms.length, (NX.getD k []).length = q ^ (Rp + 1) ∧ ∀ j ∈ NX.getD k [], j < Ms.length)
    (hv : ∀ k < Ms.length, ∀ j ∈ Xs.getD k [], j < (q ^ (Rp + 1) + 1) * q ^ (Rp + 1) * 2 ^ Rp)
    (hlink : ∀ k < Ms.length, Ms.getD k 0 = bitsOfList (Xs.getD k []))
    (hstep : ∀ k < Ms.length, ∀ g : CD q Rp, ∀ j, (g.val,j) ∈ sortedTransitions o (Xs.getD k []) ↔
      j ∈ Xs.getD ((NX.getD k []).getD g.val 0) [])
    (hacc : ∀ k < Ms.length, ac.getD k 0 = accCnt q Rp offs (Xs.getD k []))
    (k0 : ℕ) (hk0 : k0 < Ms.length) (hinit : Ms.getD k0 0 = initMask q Rp rd) :
    (((Finset.univ : Finset (Fin (Rp + 1) → Fin (n + 1) → Fin q)).filter P).image (minNbG nb)).card =
      (iterV NX ac n).getD k0 0 := by
  rw [card_eq rd cd offs nb hnb hoffs (n + 1) P hP,
    ← count_PK o Ms Xs NX ac hN hrow hv hlink hstep hacc n k0 hk0]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro m
  rw [lang0_iff, PK_init rd cd offs (Xs.getD k0 []) ((hlink k0 hk0).symm.trans hinit)]

theorem minNbG_transpose (nb : ℕ → ℕ → ℕ → ℕ → Prop) [∀ i j i' j', Decidable (nb i j i' j')]
    {n k : ℕ} (A : Fin n → Fin k → Fin q) (i : Fin n) (j : Fin k) :
    minNbG nb A i j =
      minNbG (fun x y x' y' => nb y x y' x') (fun a b => A b a) j i := by
  unfold minNbG
  apply le_antisymm
  · apply Finset.le_inf
    intro p hp
    have hp' := (Finset.mem_filter.1 hp).2
    exact Finset.inf_le (f := fun p : Fin n × Fin k => A p.1 p.2)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp'⟩ : (p.2, p.1) ∈ _) |> fun h => by simpa using h
  · apply Finset.le_inf
    intro p hp
    have hp' := (Finset.mem_filter.1 hp).2
    exact Finset.inf_le (f := fun p : Fin k × Fin n => A p.2 p.1)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp'⟩ : (p.2, p.1) ∈ _) |> fun h => by simpa using h

theorem card_transpose (n k : ℕ) (PA : (Fin n → Fin k → Fin q) → Prop) [DecidablePred PA]
    (PB : (Fin k → Fin n → Fin q) → Prop) [DecidablePred PB]
    (hP : ∀ A, PA A ↔ PB ((Equiv.piComm (fun _ _ => Fin q)) A))
    (f : (Fin n → Fin k → Fin q) → (Fin n → Fin k → Fin q))
    (g : (Fin k → Fin n → Fin q) → (Fin k → Fin n → Fin q))
    (hf : ∀ A, f A = (Equiv.piComm (fun _ _ => Fin q)).symm (g ((Equiv.piComm (fun _ _ => Fin q)) A))) :
    (((Finset.univ : Finset (Fin n → Fin k → Fin q)).filter PA).image f).card =
      (((Finset.univ : Finset (Fin k → Fin n → Fin q)).filter PB).image g).card := by
  set T := Equiv.piComm (fun (_ : Fin n) (_ : Fin k) => Fin q) with hT
  have h1 : ((Finset.univ : Finset (Fin n → Fin k → Fin q)).filter PA).image T =
      (Finset.univ : Finset (Fin k → Fin n → Fin q)).filter PB := by
    ext B
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact (hP A).1 hA
    · intro hB
      exact ⟨T.symm B, (hP _).2 (by simpa using hB), by simp⟩
  have h2 : ((Finset.univ : Finset (Fin n → Fin k → Fin q)).filter PA).image f =
      ((((Finset.univ : Finset (Fin n → Fin k → Fin q)).filter PA).image T).image g).image T.symm := by
    rw [Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro A _
    exact hf A
  rw [h2, Finset.card_image_of_injective _ T.symm.injective, h1]

theorem row_sum (width dead : ℕ) (r : List (ℕ × ℕ)) (v : List ℕ)
    (hn : (r.map Prod.fst).Nodup) (hr : ∀ e ∈ r, e.1 < width)
    (hv : v.getD dead 0 = 0) :
    (((List.range width).map (sparseDest dead r)).map (fun j => v.getD j 0)).sum =
      ((r.map Prod.snd).map (fun j => v.getD j 0)).sum := by
  let f : ℕ → ℕ := fun g => v.getD (sparseDest dead r g) 0
  have hs : (r.map Prod.fst).toFinset ⊆ Finset.range width := by
    intro g hg
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
    exact Finset.mem_range.mpr (hr e he)
  have hz : ∀ g ∈ Finset.range width, g ∉ (r.map Prod.fst).toFinset → f g = 0 := by
    intro g hg hk
    cases h : r.lookup g with
    | none => simpa [f, sparseDest, h] using hv
    | some d =>
      exfalso
      apply hk
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(g,d), pair_mem_of_lookup h, rfl⟩)
  have he : ((r.map Prod.fst).map f) = (r.map (fun e => v.getD e.2 0)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e he
    simp [f, sparseDest, lookup_of_pair_mem hn he]
  simp only [List.map_map]
  change ((List.range width).map f).sum = (r.map (fun e => v.getD e.2 0)).sum
  rw [← he, ← List.sum_toFinset _ hn, ← List.sum_toFinset _ (List.nodup_range)]
  have ht : (List.range width).toFinset = Finset.range width := by
    ext x; simp
  rw [ht]
  exact (Finset.sum_subset hs hz).symm
theorem sparse_dead (rows : List (List (ℕ × ℕ))) (dead : ℕ) (v : List ℕ)
    (hd : rows.getD dead [] = []) :
    (stepV (rows.map (List.map Prod.snd)) v).getD dead 0 = 0 := by
  by_cases h : dead < rows.length
  · simp [stepV, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem h] at hd ⊢
    simp [hd]
  · simp [stepV, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (by omega : rows.length ≤ dead)]

theorem iter_sparse_eq (width dead : ℕ) (rows : List (List (ℕ × ℕ))) (ac : List ℕ)
    (hn : ∀ r ∈ rows, (r.map Prod.fst).Nodup)
    (hr : ∀ r ∈ rows, ∀ e ∈ r, e.1 < width)
    (hd : rows.getD dead [] = []) (ha : ac.getD dead 0 = 0) (n : ℕ) :
    iterV (denseTable width dead rows) ac n =
      iterV (rows.map (List.map Prod.snd)) ac n := by
  have hv : ∀ n, (iterV (rows.map (List.map Prod.snd)) ac n).getD dead 0 = 0 := by
    intro n
    cases n with
    | zero => exact ha
    | succ n => exact sparse_dead rows dead _ hd
  induction n with
  | zero => rfl
  | succ n ih =>
    change stepV (denseTable width dead rows) _ = stepV (rows.map (List.map Prod.snd)) _
    rw [ih]
    simp only [stepV, denseTable, List.map_map]
    apply List.map_congr_left
    intro r h
    exact row_sum width dead r _ (hn r h) (hr r h) (hv n)

theorem iterV_lump (NX : List (List ℕ)) (ac : List ℕ)
    (Q : List (List ℕ)) (qc : List ℕ) (cls : ℕ → ℕ)
    (hcls : ∀ k < NX.length, cls k < Q.length)
    (hrow : ∀ k < NX.length, ∀ j ∈ NX.getD k [], j < NX.length)
    (hac : ∀ k < NX.length, ac.getD k 0 = qc.getD (cls k) 0)
    (hstep : ∀ k < NX.length,
      ((NX.getD k []).map cls).insertionSort (· ≤ ·) = Q.getD (cls k) []) :
    ∀ n k, k < NX.length → (iterV NX ac n).getD k 0 = (iterV Q qc n).getD (cls k) 0 := by
  intro n
  induction n with
  | zero => exact hac
  | succ n ih =>
    intro k hk
    rw [iterV_succ NX ac n k hk, iterV_succ Q qc n (cls k) (hcls k hk)]
    have hreplace : ((NX.getD k []).map fun j => (iterV NX ac n).getD j 0) =
        ((NX.getD k []).map fun j => (iterV Q qc n).getD (cls j) 0) :=
      List.map_congr_left fun j hj => ih j (hrow k hk j hj)
    rw [hreplace, ← hstep k hk]
    simpa only [List.map_map, Function.comp_def] using
      ((List.perm_insertionSort (· ≤ ·) ((NX.getD k []).map cls)).map
        (fun j => (iterV Q qc n).getD j 0)).sum_eq.symm

theorem rec_iterV (Ms : List ℕ) (NX : List (List ℕ)) (ac : List ℕ) (M : ℕ)
    (hN : NX.length = Ms.length)
    (hrow : ∀ k < Ms.length, (NX.getD k []).length = M ∧ ∀ j ∈ NX.getD k [], j < Ms.length)
    (m n0 : ℕ) (c : ℕ → ℤ)
    (h0 : ∀ k < Ms.length, ∑ j ∈ Finset.range (m + 1), c j * ((iterV NX ac (n0 + j)).getD k 0 : ℤ) = 0) :
    ∀ n, ∀ k < Ms.length, ∑ j ∈ Finset.range (m + 1), c j * ((iterV NX ac (n0 + n + j)).getD k 0 : ℤ) = 0 := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    intro k hk
    have hk' : k < NX.length := by rw [hN]; exact hk
    have e : ∀ j, ((iterV NX ac (n0 + (n + 1) + j)).getD k 0 : ℤ) =
        ∑ i ∈ Finset.range (NX.getD k []).length,
          ((iterV NX ac (n0 + n + j)).getD ((NX.getD k []).getD i 0) 0 : ℤ) := by
      intro j
      rw [show n0 + (n + 1) + j = (n0 + n + j) + 1 by omega, iterV_succ NX ac _ k hk', sum_map_getD]
      push_cast
      rfl
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : i < (NX.getD k []).length := Finset.mem_range.1 hi
    have hj : (NX.getD k []).getD i 0 < Ms.length := by
      apply (hrow k hk).2
      rw [List.getD_eq_getElem _ _ hi']
      exact List.getElem_mem _
    exact ih _ hj
end BarkerCounting

namespace BarkerCounting
open Finset

theorem toLex_lt_cons {m : ℕ} {α : Type} [LinearOrder α] (x y : Fin (m + 1) → α) :
    toLex x < toLex y ↔ x 0 < y 0 ∨ (x 0 = y 0 ∧ toLex (Fin.tail x) < toLex (Fin.tail y)) := by
  constructor
  · rintro ⟨i, hi, hlt⟩
    induction i using Fin.cases with
    | zero => exact Or.inl hlt
    | succ i' =>
      refine Or.inr ⟨hi 0 (Fin.succ_pos _), i', fun j hj => ?_, hlt⟩
      exact hi j.succ (Fin.succ_lt_succ_iff.2 hj)
  · rintro (h | ⟨h0, i', hi, hlt⟩)
    · exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero _), h⟩
    · refine ⟨i'.succ, fun j hj => ?_, hlt⟩
      induction j using Fin.cases with
      | zero => exact h0
      | succ j' => exact hi j' (Fin.succ_lt_succ_iff.1 hj)

theorem toLex_lt_ofFn {α : Type} [LinearOrder α] : ∀ {m : ℕ} (x y : Fin m → α),
    toLex x < toLex y ↔ List.ofFn x < List.ofFn y
  | 0, x, y => by
    simp only [List.ofFn_zero, lt_self_iff_false, iff_false]
    rintro ⟨i, _⟩
    exact i.elim0
  | m + 1, x, y => by
    rw [toLex_lt_cons, List.ofFn_succ, List.ofFn_succ, cons_lt_cons', toLex_lt_ofFn]
    rfl

theorem toLex_le_ofFn {α : Type} [LinearOrder α] {m : ℕ} (x y : Fin m → α) :
    toLex x ≤ toLex y ↔ List.ofFn x ≤ List.ofFn y := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq (a := List.ofFn x)]
  refine or_congr (toLex_lt_ofFn x y) ?_
  constructor
  · intro h
    have : x = y := toLex.injective h
    rw [this]
  · intro h
    exact congrArg toLex (List.ofFn_injective h)

theorem mono_toLex {α ι : Type} [LinearOrder α] [Preorder ι] {m : ℕ} (f : ι → Fin m → α) :
    Monotone (fun i => toLex (f i)) ↔ Monotone (fun i => List.ofFn (f i)) := by
  simp only [Monotone, toLex_le_ofFn]

theorem anti_toLex {α ι : Type} [LinearOrder α] [Preorder ι] {m : ℕ} (f : ι → Fin m → α) :
    Antitone (fun i => toLex (f i)) ↔ Antitone (fun i => List.ofFn (f i)) := by
  simp only [Antitone, toLex_le_ofFn]

theorem card_equiv {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (T : α ≃ β)
    (PA : α → Prop) [DecidablePred PA] (PB : β → Prop) [DecidablePred PB]
    (hP : ∀ A, PA A ↔ PB (T A)) (f : α → α) (g : β → β) (hf : ∀ A, T (f A) = g (T A)) :
    (((Finset.univ : Finset α).filter PA).image f).card =
      (((Finset.univ : Finset β).filter PB).image g).card := by
  have h1 : (((Finset.univ : Finset α).filter PA).image f).image T =
      ((Finset.univ : Finset β).filter PB).image g := by
    ext B
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨T A, (hP A).1 hA, (hf A).symm⟩
    · rintro ⟨B', hB', rfl⟩
      refine ⟨f (T.symm B'), ⟨T.symm B', (hP _).2 (by simpa using hB'), rfl⟩, ?_⟩
      rw [hf]; simp
  rw [← h1, Finset.card_image_of_injective _ T.injective]

end BarkerCounting

namespace BarkerCounting
open Finset

theorem poly_ind (D s0 N1 : ℕ) (c : ℕ → ℚ) (f p : ℕ → ℚ) (hs : N1 ≤ s0 + 1)
    (hf : ∀ m, N1 ≤ m → ∑ j ∈ Finset.range (D + 1), c j * f (m + j) = 0)
    (hp : ∀ m, ∑ j ∈ Finset.range (D + 1), c j * p (m + j) = 0) (hcD : c D = 1)
    (hinit : ∀ k, s0 < k → k < s0 + 1 + D → f k = p k) :
    ∀ n, s0 < n → f n = p n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : n < s0 + 1 + D
    · exact hinit n hn h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + D := ⟨n - D, by omega⟩
      have e1 := hf m (by omega)
      have e2 := hp m
      rw [Finset.sum_range_succ, hcD] at e1 e2
      have : ∑ j ∈ Finset.range D, c j * f (m + j) = ∑ j ∈ Finset.range D, c j * p (m + j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.1 hj
        rw [ih (m + j) (by omega) (by omega)]
      linarith

end BarkerCounting

open BarkerCounting

def offs : List (ℤ × ℤ) := [(0, -1), (0, 1), (-1, -1), (1, 1)]
def Xs0 : List (List ℕ) := [[1048639, 1052703, 1054767, 1055799, 1056315, 1056573, 1056702, 1056767], [63, 524319, 786479, 917559, 983099, 1015869, 1032254, 1040447], [528415, 790543, 921623, 987163, 1019933, 1036318, 1044511], [792623, 923687, 989227, 1021997, 1038382, 1046575], [924727, 990259, 1023029, 1039414, 1047607], [990779, 1023545, 1039930, 1048123], [1023805, 1040188, 1048381], [1040318, 1048510], [1048575], [31, 47, 55, 59, 61, 62, 63], [524303, 524311, 524315, 524317, 524318, 524319, 528415], [528399, 528407, 528411, 528413, 528414, 528415], [786471, 786475, 786477, 786478, 786479], [790535, 790539, 790541, 790542, 790543, 792623], [792615, 792619, 792621, 792622, 792623], [917555, 917557, 917558, 917559], [921619, 921621, 921622, 921623], [923683, 923685, 923686, 923687, 924727], [924723, 924725, 924726, 924727], [983097, 983098, 983099], [987161, 987162, 987163], [989225, 989226, 989227], [990257, 990258, 990259, 990779], [990777, 990778, 990779]]
def Xs1 : List (List ℕ) := [[1015868, 1015869], [1019932, 1019933], [1021996, 1021997], [1023028, 1023029], [1023544, 1023545, 1023805], [1023804, 1023805], [1032254], [1036318], [1038382], [1039414], [1039930], [1040188, 1040318], [1040318], [1040447], [1044511], [1046575], [1047607], [1048123], [1048381], [1048510], [15, 23, 27, 29, 30, 31, 524319, 528415], [524303, 524311, 524315, 524317, 524318, 524319, 528399, 528407, 528411, 528413, 528414, 528415], [39, 43, 45, 46, 47], [524295, 524299, 524301, 524302, 524303, 786479]]
def Xs2 : List (List ℕ) := [[528391, 528395, 528397, 528398, 528399, 790543, 792623], [790535, 790539, 790541, 790542, 790543, 792615, 792619, 792621, 792622, 792623], [51, 53, 54, 55], [524307, 524309, 524310, 524311], [528403, 528405, 528406, 528407], [786467, 786469, 786470, 786471, 917559], [790531, 790533, 790534, 790535, 921623], [792611, 792613, 792614, 792615, 923687, 924727], [923683, 923685, 923686, 923687, 924723, 924725, 924726, 924727], [57, 58, 59], [524313, 524314, 524315], [528409, 528410, 528411], [786473, 786474, 786475], [790537, 790538, 790539], [792617, 792618, 792619], [917553, 917554, 917555, 983099], [921617, 921618, 921619, 987163], [923681, 923682, 923683, 989227], [924721, 924722, 924723, 990259, 990779], [990257, 990258, 990259, 990777, 990778, 990779], [60, 61], [524316, 524317], [528412, 528413], [786476, 786477]]
def Xs3 : List (List ℕ) := [[790540, 790541], [792620, 792621], [917556, 917557], [921620, 921621], [923684, 923685], [924724, 924725], [983096, 983097, 1015869], [987160, 987161, 1019933], [989224, 989225, 1021997], [990256, 990257, 1023029], [990776, 990777, 1023545, 1023805], [1023544, 1023545, 1023804, 1023805], [62], [524318], [528414], [786478], [790542], [792622], [917558], [921622], [923686], [924726], [983098], [987162]]
def Xs4 : List (List ℕ) := [[989226], [990258], [990778], [1015868, 1032254], [1019932, 1036318], [1021996, 1038382], [1023028, 1039414], [1023544, 1039930], [1023804, 1040188, 1040318], [63], [524319], [528415], [786479], [790543], [792623], [917559], [921623], [923687], [924727], [983099], [987163], [989227], [990259], [990779]]
def Xs5 : List (List ℕ) := [[1015869], [1019933], [1021997], [1023029], [1023545], [1023805], [1040188], [15, 23, 27, 29, 30, 31, 524303, 524311, 524315, 524317, 524318, 524319, 528399, 528407, 528411, 528413, 528414, 528415], [7, 11, 13, 14, 15, 47], [524295, 524299, 524301, 524302, 524303, 528391, 528395, 528397, 528398, 528399, 786479], [528399, 790543, 792623], [524295, 524299, 524301, 524302, 524303, 786471, 786475, 786477, 786478, 786479], [528391, 528395, 528397, 528398, 528399, 790535, 790539, 790541, 790542, 790543, 792615, 792619, 792621, 792622, 792623], [19, 21, 22, 23], [524307, 524309, 524310, 524311, 528403, 528405, 528406, 528407], [35, 37, 38, 39, 55], [524291, 524293, 524294, 524295, 524311], [528387, 528389, 528390, 528391, 528407], [790531, 790533, 790534, 790535, 792611, 792613, 792614, 792615, 921623], [792615, 923687, 924727], [786467, 786469, 786470, 786471, 917555, 917557, 917558, 917559], [790531, 790533, 790534, 790535, 921619, 921621, 921622, 921623], [792611, 792613, 792614, 792615, 923683, 923685, 923686, 923687, 924723, 924725, 924726, 924727], [25, 26, 27]]
def Xs6 : List (List ℕ) := [[524313, 524314, 524315, 528409, 528410, 528411], [41, 42, 43], [524297, 524298, 524299], [528393, 528394, 528395], [790537, 790538, 790539, 792617, 792618, 792619], [49, 50, 51, 59], [524305, 524306, 524307, 524315], [528401, 528402, 528403, 528411], [786465, 786466, 786467, 786475], [790529, 790530, 790531, 790539], [792609, 792610, 792611, 792619], [923681, 923682, 923683, 924721, 924722, 924723, 989227], [924723, 990259, 990779], [917553, 917554, 917555, 983097, 983098, 983099], [921617, 921618, 921619, 987161, 987162, 987163], [923681, 923682, 923683, 989225, 989226, 989227], [924721, 924722, 924723, 990257, 990258, 990259, 990777, 990778, 990779], [28, 29], [524316, 524317, 528412, 528413], [44, 45], [524300, 524301], [528396, 528397], [790540, 790541, 792620, 792621], [52, 53]]
def Xs7 : List (List ℕ) := [[524308, 524309], [528404, 528405], [786468, 786469], [790532, 790533], [792612, 792613], [923684, 923685, 924724, 924725], [56, 57, 61], [524312, 524313, 524317], [528408, 528409, 528413], [786472, 786473, 786477], [790536, 790537, 790541], [792616, 792617, 792621], [917552, 917553, 917557], [921616, 921617, 921621], [923680, 923681, 923685], [924720, 924721, 924725], [990256, 990257, 990776, 990777, 1023029], [990777, 1023545, 1023805], [983096, 983097, 1015868, 1015869], [987160, 987161, 1019932, 1019933], [989224, 989225, 1021996, 1021997], [990256, 990257, 1023028, 1023029], [990776, 990777, 1023544, 1023545, 1023804, 1023805], [30]]
def Xs8 : List (List ℕ) := [[524318, 528414], [46], [524302], [528398], [790542, 792622], [54], [524310], [528406], [786470], [790534], [792614], [923686, 924726], [58], [524314], [528410], [786474], [790538], [792618], [917554], [921618], [923682], [924722], [990258, 990778], [60, 62]]
def Xs9 : List (List ℕ) := [[524316, 524318], [528412, 528414], [786476, 786478], [790540, 790542], [792620, 792622], [917556, 917558], [921620, 921622], [923684, 923686], [924724, 924726], [983096, 983098], [987160, 987162], [989224, 989226], [990256, 990258], [990776, 990778], [1023544, 1023804, 1039930], [31], [524319, 528415], [47], [524303], [528399], [790543, 792623], [55], [524311], [528407]]
def Xs10 : List (List ℕ) := [[786471], [790535], [792615], [923687, 924727], [59], [524315], [528411], [786475], [790539], [792619], [917555], [921619], [923683], [924723], [990259, 990779], [61], [524317], [528413], [786477], [790541], [792621], [917557], [921621], [923685]]
def Xs11 : List (List ℕ) := [[924725], [983097], [987161], [989225], [990257], [990777], [1023545, 1023805], [1015868], [1019932], [1021996], [1023028], [1023544], [1023804], [7, 11, 13, 14, 15, 47, 524295, 524299, 524301, 524302, 524303, 528391, 528395, 528397, 528398, 528399], [524303, 528399, 786479], [7, 11, 13, 14, 15, 39, 43, 45, 46, 47], [524295, 524299, 524301, 524302, 524303, 528391, 528395, 528397, 528398, 528399, 786471, 786475, 786477, 786478, 786479], [19, 21, 22, 23, 524307, 524309, 524310, 524311, 528403, 528405, 528406, 528407], [3, 5, 6, 7, 23], [524291, 524293, 524294, 524295, 524311, 528387, 528389, 528390, 528391, 528407], [524291, 524293, 524294, 524295, 524311, 786467, 786469, 786470, 786471], [528387, 528389, 528390, 528391, 528407, 790531, 790533, 790534, 790535, 792611, 792613, 792614, 792615], [786471, 917559], [790535, 792615, 921623]]
def Xs12 : List (List ℕ) := [[35, 37, 38, 39, 51, 53, 54, 55], [524291, 524293, 524294, 524295, 524307, 524309, 524310, 524311], [528387, 528389, 528390, 528391, 528403, 528405, 528406, 528407], [790531, 790533, 790534, 790535, 792611, 792613, 792614, 792615, 921619, 921621, 921622, 921623], [25, 26, 27, 524313, 524314, 524315, 528409, 528410, 528411], [9, 10, 11], [524297, 524298, 524299, 528393, 528394, 528395], [524297, 524298, 524299, 786473, 786474, 786475], [528393, 528394, 528395, 790537, 790538, 790539, 792617, 792618, 792619], [17, 18, 19, 27], [524305, 524306, 524307, 524315, 528401, 528402, 528403, 528411], [33, 34, 35, 43], [524289, 524290, 524291, 524299], [528385, 528386, 528387, 528395], [790529, 790530, 790531, 790539, 792609, 792610, 792611, 792619], [786465, 786466, 786467, 786475, 917553, 917554, 917555], [790529, 790530, 790531, 790539, 921617, 921618, 921619], [792609, 792610, 792611, 792619, 923681, 923682, 923683, 924721, 924722, 924723], [917555, 983099], [921619, 987163], [923683, 924723, 989227], [49, 50, 51, 57, 58, 59], [524305, 524306, 524307, 524313, 524314, 524315], [528401, 528402, 528403, 528409, 528410, 528411]]
def Xs13 : List (List ℕ) := [[786465, 786466, 786467, 786473, 786474, 786475], [790529, 790530, 790531, 790537, 790538, 790539], [792609, 792610, 792611, 792617, 792618, 792619], [923681, 923682, 923683, 924721, 924722, 924723, 989225, 989226, 989227], [28, 29, 524316, 524317, 528412, 528413], [12, 13], [524300, 524301, 528396, 528397], [524300, 524301, 786476, 786477], [528396, 528397, 790540, 790541, 792620, 792621], [20, 21], [524308, 524309, 528404, 528405], [36, 37], [524292, 524293], [528388, 528389], [790532, 790533, 792612, 792613], [786468, 786469, 917556, 917557], [790532, 790533, 921620, 921621], [792612, 792613, 923684, 923685, 924724, 924725], [24, 25, 29], [524312, 524313, 524317, 528408, 528409, 528413], [40, 41, 45], [524296, 524297, 524301], [528392, 528393, 528397], [790536, 790537, 790541, 792616, 792617, 792621]]
def Xs14 : List (List ℕ) := [[48, 49, 53], [524304, 524305, 524309], [528400, 528401, 528405], [786464, 786465, 786469], [790528, 790529, 790533], [792608, 792609, 792613], [923680, 923681, 923685, 924720, 924721, 924725], [917552, 917553, 917557, 983096, 983097], [921616, 921617, 921621, 987160, 987161], [923680, 923681, 923685, 989224, 989225], [924720, 924721, 924725, 990256, 990257, 990776, 990777], [983097, 1015869], [987161, 1019933], [989225, 1021997], [990257, 990777, 1023029], [56, 57, 60, 61], [524312, 524313, 524316, 524317], [528408, 528409, 528412, 528413], [786472, 786473, 786476, 786477], [790536, 790537, 790540, 790541], [792616, 792617, 792620, 792621], [917552, 917553, 917556, 917557], [921616, 921617, 921620, 921621], [923680, 923681, 923684, 923685]]
def Xs15 : List (List ℕ) := [[924720, 924721, 924724, 924725], [990256, 990257, 990776, 990777, 1023028, 1023029], [30, 524318, 528414], [14], [524302, 528398], [524302, 786478], [528398, 790542, 792622], [22], [524310, 528406], [38], [524294], [528390], [790534, 792614], [786470, 917558], [790534, 921622], [792614, 923686, 924726], [26], [524314, 528410], [42], [524298], [528394], [790538, 792618], [50], [524306]]
def Xs16 : List (List ℕ) := [[528402], [786466], [790530], [792610], [923682, 924722], [917554, 983098], [921618, 987162], [923682, 989226], [924722, 990258, 990778], [28, 30], [524316, 524318, 528412, 528414], [44, 46], [524300, 524302], [528396, 528398], [790540, 790542, 792620, 792622], [52, 54], [524308, 524310], [528404, 528406], [786468, 786470], [790532, 790534], [792612, 792614], [923684, 923686, 924724, 924726], [56, 58], [524312, 524314]]
def Xs17 : List (List ℕ) := [[528408, 528410], [786472, 786474], [790536, 790538], [792616, 792618], [917552, 917554], [921616, 921618], [923680, 923682], [924720, 924722], [990256, 990258, 990776, 990778], [983096, 983098, 1015868], [987160, 987162, 1019932], [989224, 989226, 1021996], [990256, 990258, 1023028], [990776, 990778, 1023544, 1023804], [31, 524319, 528415], [15], [524303, 528399], [524303, 786479], [23], [524311, 528407], [39], [524295], [528391], [790535, 792615]]
def Xs18 : List (List ℕ) := [[790535, 921623], [27], [524315, 528411], [43], [524299], [528395], [790539, 792619], [51], [524307], [528403], [786467], [790531], [792611], [923683, 924723], [923683, 989227], [29], [524317, 528413], [45], [524301], [528397], [790541, 792621], [53], [524309], [528405]]
def Xs19 : List (List ℕ) := [[786469], [790533], [792613], [923685, 924725], [57], [524313], [528409], [786473], [790537], [792617], [917553], [921617], [923681], [924721], [990257, 990777], [990257, 1023029], [60], [524316], [528412], [786476], [790540], [792620], [917556], [921620]]
def Xs20 : List (List ℕ) := [[923684], [924724], [983096], [987160], [989224], [990256], [990776], [1023544, 1023804], [15, 47, 524303, 528399], [7, 11, 13, 14, 15, 39, 43, 45, 46, 47, 524295, 524299, 524301, 524302, 524303, 528391, 528395, 528397, 528398, 528399], [3, 5, 6, 7, 23, 524291, 524293, 524294, 524295, 524311, 528387, 528389, 528390, 528391, 528407], [3, 5, 6, 7, 23, 35, 37, 38, 39], [524291, 524293, 524294, 524295, 524311, 528387, 528389, 528390, 528391, 528407, 786467, 786469, 786470, 786471], [528387, 528389, 528390, 528391, 790531, 790533, 790534, 790535, 792611, 792613, 792614, 792615], [39, 55], [524295, 524311, 786471], [528391, 528407, 790535, 792615], [3, 5, 6, 7, 19, 21, 22, 23], [524291, 524293, 524294, 524295, 524307, 524309, 524310, 524311, 528387, 528389, 528390, 528391, 528403, 528405, 528406, 528407], [524291, 524293, 524294, 524295, 524307, 524309, 524310, 524311, 786467, 786469, 786470, 786471], [528387, 528389, 528390, 528391, 528403, 528405, 528406, 528407, 790531, 790533, 790534, 790535, 792611, 792613, 792614, 792615], [9, 10, 11, 524297, 524298, 524299, 528393, 528394, 528395], [9, 10, 11, 41, 42, 43], [524297, 524298, 524299, 528393, 528394, 528395, 786473, 786474, 786475]]
def Xs21 : List (List ℕ) := [[17, 18, 19, 27, 524305, 524306, 524307, 524315, 528401, 528402, 528403, 528411], [1, 2, 3, 11], [524289, 524290, 524291, 524299, 528385, 528386, 528387, 528395], [524289, 524290, 524291, 524299, 786465, 786466, 786467, 786475], [528385, 528386, 528387, 528395, 790529, 790530, 790531, 790539, 792609, 792610, 792611, 792619], [33, 34, 35, 43, 49, 50, 51], [524289, 524290, 524291, 524299, 524305, 524306, 524307], [528385, 528386, 528387, 528395, 528401, 528402, 528403], [790529, 790530, 790531, 790539, 792609, 792610, 792611, 792619, 921617, 921618, 921619], [792609, 792610, 792611, 923681, 923682, 923683, 924721, 924722, 924723], [51, 59], [524307, 524315], [528403, 528411], [786467, 786475, 917555], [790531, 790539, 921619], [792611, 792619, 923683, 924723], [17, 18, 19, 25, 26, 27], [524305, 524306, 524307, 524313, 524314, 524315, 528401, 528402, 528403, 528409, 528410, 528411], [33, 34, 35, 41, 42, 43], [524289, 524290, 524291, 524297, 524298, 524299], [528385, 528386, 528387, 528393, 528394, 528395], [790529, 790530, 790531, 790537, 790538, 790539, 792609, 792610, 792611, 792617, 792618, 792619], [786465, 786466, 786467, 786473, 786474, 786475, 917553, 917554, 917555], [790529, 790530, 790531, 790537, 790538, 790539, 921617, 921618, 921619]]
def Xs22 : List (List ℕ) := [[792609, 792610, 792611, 792617, 792618, 792619, 923681, 923682, 923683, 924721, 924722, 924723], [12, 13, 524300, 524301, 528396, 528397], [12, 13, 44, 45], [524300, 524301, 528396, 528397, 786476, 786477], [20, 21, 524308, 524309, 528404, 528405], [4, 5], [524292, 524293, 528388, 528389], [524292, 524293, 786468, 786469], [528388, 528389, 790532, 790533, 792612, 792613], [36, 37, 52, 53], [524292, 524293, 524308, 524309], [528388, 528389, 528404, 528405], [790532, 790533, 792612, 792613, 921620, 921621], [24, 25, 29, 524312, 524313, 524317, 528408, 528409, 528413], [8, 9, 13], [524296, 524297, 524301, 528392, 528393, 528397], [524296, 524297, 524301, 786472, 786473, 786477], [528392, 528393, 528397, 790536, 790537, 790541, 792616, 792617, 792621], [16, 17, 21], [524304, 524305, 524309, 528400, 528401, 528405], [32, 33, 37], [524288, 524289, 524293], [528384, 528385, 528389], [790528, 790529, 790533, 792608, 792609, 792613]]
def Xs23 : List (List ℕ) := [[786464, 786465, 786469, 917552, 917553, 917557], [790528, 790529, 790533, 921616, 921617, 921621], [792608, 792609, 792613, 923680, 923681, 923685, 924720, 924721, 924725], [48, 49, 53, 56, 57], [524304, 524305, 524309, 524312, 524313], [528400, 528401, 528405, 528408, 528409], [786464, 786465, 786469, 786472, 786473], [790528, 790529, 790533, 790536, 790537], [792608, 792609, 792613, 792616, 792617], [923680, 923681, 923685, 924720, 924721, 924725, 989224, 989225], [924720, 924721, 990256, 990257, 990776, 990777], [57, 61], [524313, 524317], [528409, 528413], [786473, 786477], [790537, 790541], [792617, 792621], [917553, 917557, 983097], [921617, 921621, 987161], [923681, 923685, 989225], [924721, 924725, 990257, 990777], [24, 25, 28, 29], [524312, 524313, 524316, 524317, 528408, 528409, 528412, 528413], [40, 41, 44, 45]]
def Xs24 : List (List ℕ) := [[524296, 524297, 524300, 524301], [528392, 528393, 528396, 528397], [790536, 790537, 790540, 790541, 792616, 792617, 792620, 792621], [48, 49, 52, 53], [524304, 524305, 524308, 524309], [528400, 528401, 528404, 528405], [786464, 786465, 786468, 786469], [790528, 790529, 790532, 790533], [792608, 792609, 792612, 792613], [923680, 923681, 923684, 923685, 924720, 924721, 924724, 924725], [917552, 917553, 917556, 917557, 983096, 983097], [921616, 921617, 921620, 921621, 987160, 987161], [923680, 923681, 923684, 923685, 989224, 989225], [924720, 924721, 924724, 924725, 990256, 990257, 990776, 990777], [14, 524302, 528398], [14, 46], [524302, 528398, 786478], [22, 524310, 528406], [6], [524294, 528390], [524294, 786470], [528390, 790534, 792614], [38, 54], [524294, 524310]]
def Xs25 : List (List ℕ) := [[528390, 528406], [790534, 792614, 921622], [26, 524314, 528410], [10], [524298, 528394], [524298, 786474], [528394, 790538, 792618], [18], [524306, 528402], [34], [524290], [528386], [790530, 792610], [786466, 917554], [790530, 921618], [792610, 923682, 924722], [50, 58], [524306, 524314], [528402, 528410], [786466, 786474], [790530, 790538], [792610, 792618], [923682, 924722, 989226], [28, 30, 524316, 524318, 528412, 528414]]
def Xs26 : List (List ℕ) := [[12, 14], [524300, 524302, 528396, 528398], [524300, 524302, 786476, 786478], [528396, 528398, 790540, 790542, 792620, 792622], [20, 22], [524308, 524310, 528404, 528406], [36, 38], [524292, 524294], [528388, 528390], [790532, 790534, 792612, 792614], [786468, 786470, 917556, 917558], [790532, 790534, 921620, 921622], [792612, 792614, 923684, 923686, 924724, 924726], [24, 26], [524312, 524314, 528408, 528410], [40, 42], [524296, 524298], [528392, 528394], [790536, 790538, 792616, 792618], [48, 50], [524304, 524306], [528400, 528402], [786464, 786466], [790528, 790530]]
def Xs27 : List (List ℕ) := [[792608, 792610], [923680, 923682, 924720, 924722], [917552, 917554, 983096, 983098], [921616, 921618, 987160, 987162], [923680, 923682, 989224, 989226], [924720, 924722, 990256, 990258, 990776, 990778], [56, 58, 60], [524312, 524314, 524316], [528408, 528410, 528412], [786472, 786474, 786476], [790536, 790538, 790540], [792616, 792618, 792620], [917552, 917554, 917556], [921616, 921618, 921620], [923680, 923682, 923684], [924720, 924722, 924724], [990256, 990258, 990776, 990778, 1023028], [990776, 1023544, 1023804], [15, 524303, 528399], [15, 47], [23, 524311, 528407], [7], [524295, 528391], [524295, 786471]]
def Xs28 : List (List ℕ) := [[528391, 790535, 792615], [524295, 524311], [528391, 528407], [27, 524315, 528411], [11], [524299, 528395], [524299, 786475], [528395, 790539, 792619], [19], [524307, 528403], [35], [524291], [528387], [790531, 792611], [786467, 917555], [790531, 921619], [792611, 923683, 924723], [786467, 786475], [790531, 790539], [792611, 792619], [29, 524317, 528413], [13], [524301, 528397], [524301, 786477]]
def Xs29 : List (List ℕ) := [[528397, 790541, 792621], [21], [524309, 528405], [37], [524293], [528389], [790533, 792613], [786469, 917557], [790533, 921621], [792613, 923685, 924725], [25], [524313, 528409], [41], [524297], [528393], [790537, 792617], [49], [524305], [528401], [786465], [790529], [792609], [923681, 924721], [917553, 983097]]
def Xs30 : List (List ℕ) := [[921617, 987161], [923681, 989225], [924721, 990257, 990777], [917553, 917557], [921617, 921621], [923681, 923685], [924721, 924725], [28], [524316, 528412], [44], [524300], [528396], [790540, 792620], [52], [524308], [528404], [786468], [790532], [792612], [923684, 924724], [56], [524312], [528408], [786472]]
def Xs31 : List (List ℕ) := [[790536], [792616], [917552], [921616], [923680], [924720], [990256, 990776], [983096, 1015868], [987160, 1019932], [989224, 1021996], [990256, 1023028], [3, 5, 6, 7, 23, 35, 37, 38, 39, 524291, 524293, 524294, 524295, 524311, 528387, 528389, 528390, 528391, 528407], [524291, 524293, 524294, 524295, 528387, 528389, 528390, 528391, 786467, 786469, 786470, 786471], [7, 23, 39], [524295, 524311, 528391, 528407, 786471], [3, 5, 6, 7, 19, 21, 22, 23, 524291, 524293, 524294, 524295, 524307, 524309, 524310, 524311, 528387, 528389, 528390, 528391, 528403, 528405, 528406, 528407], [3, 5, 6, 7, 19, 21, 22, 23, 35, 37, 38, 39], [524291, 524293, 524294, 524295, 524307, 524309, 524310, 524311, 528387, 528389, 528390, 528391, 528403, 528405, 528406, 528407, 786467, 786469, 786470, 786471], [9, 10, 11, 41, 42, 43, 524297, 524298, 524299, 528393, 528394, 528395], [1, 2, 3, 11, 524289, 524290, 524291, 524299, 528385, 528386, 528387, 528395], [1, 2, 3, 11, 33, 34, 35, 43], [524289, 524290, 524291, 524299, 528385, 528386, 528387, 528395, 786465, 786466, 786467, 786475], [1, 2, 3, 11, 17, 18, 19], [524289, 524290, 524291, 524299, 524305, 524306, 524307, 528385, 528386, 528387, 528395, 528401, 528402, 528403]]
def Xs32 : List (List ℕ) := [[524289, 524290, 524291, 524299, 524305, 524306, 524307, 786465, 786466, 786467, 786475], [528385, 528386, 528387, 528395, 528401, 528402, 528403, 790529, 790530, 790531, 790539, 792609, 792610, 792611, 792619], [786465, 786466, 786467, 917553, 917554, 917555], [790529, 790530, 790531, 792609, 792610, 792611, 921617, 921618, 921619], [19, 27], [524307, 524315, 528403, 528411], [35, 43, 51], [524291, 524299, 524307], [528387, 528395, 528403], [790531, 790539, 792611, 792619, 921619], [17, 18, 19, 25, 26, 27, 524305, 524306, 524307, 524313, 524314, 524315, 528401, 528402, 528403, 528409, 528410, 528411], [1, 2, 3, 9, 10, 11], [524289, 524290, 524291, 524297, 524298, 524299, 528385, 528386, 528387, 528393, 528394, 528395], [524289, 524290, 524291, 524297, 524298, 524299, 786465, 786466, 786467, 786473, 786474, 786475], [528385, 528386, 528387, 528393, 528394, 528395, 790529, 790530, 790531, 790537, 790538, 790539, 792609, 792610, 792611, 792617, 792618, 792619], [33, 34, 35, 41, 42, 43, 49, 50, 51], [524289, 524290, 524291, 524297, 524298, 524299, 524305, 524306, 524307], [528385, 528386, 528387, 528393, 528394, 528395, 528401, 528402, 528403], [790529, 790530, 790531, 790537, 790538, 790539, 792609, 792610, 792611, 792617, 792618, 792619, 921617, 921618, 921619], [12, 13, 44, 45, 524300, 524301, 528396, 528397], [4, 5, 524292, 524293, 528388, 528389], [4, 5, 36, 37], [524292, 524293, 528388, 528389, 786468, 786469], [4, 5, 20, 21]]
def Xs33 : List (List ℕ) := [[524292, 524293, 524308, 524309, 528388, 528389, 528404, 528405], [524292, 524293, 524308, 524309, 786468, 786469], [528388, 528389, 528404, 528405, 790532, 790533, 792612, 792613], [8, 9, 13, 524296, 524297, 524301, 528392, 528393, 528397], [8, 9, 13, 40, 41, 45], [524296, 524297, 524301, 528392, 528393, 528397, 786472, 786473, 786477], [16, 17, 21, 524304, 524305, 524309, 528400, 528401, 528405], [0, 1, 5], [524288, 524289, 524293, 528384, 528385, 528389], [524288, 524289, 524293, 786464, 786465, 786469], [528384, 528385, 528389, 790528, 790529, 790533, 792608, 792609, 792613], [32, 33, 37, 48, 49, 53], [524288, 524289, 524293, 524304, 524305, 524309], [528384, 528385, 528389, 528400, 528401, 528405], [790528, 790529, 790533, 792608, 792609, 792613, 921616, 921617, 921621], [16, 17, 21, 24, 25], [524304, 524305, 524309, 524312, 524313, 528400, 528401, 528405, 528408, 528409], [32, 33, 37, 40, 41], [524288, 524289, 524293, 524296, 524297], [528384, 528385, 528389, 528392, 528393], [790528, 790529, 790533, 790536, 790537, 792608, 792609, 792613, 792616, 792617], [786464, 786465, 786469, 786472, 786473, 917552, 917553, 917557], [790528, 790529, 790533, 790536, 790537, 921616, 921617, 921621], [792608, 792609, 792613, 792616, 792617, 923680, 923681, 923685, 924720, 924721, 924725]]
def Xs34 : List (List ℕ) := [[917552, 917553, 983096, 983097], [921616, 921617, 987160, 987161], [923680, 923681, 924720, 924721, 989224, 989225], [25, 29], [524313, 524317, 528409, 528413], [41, 45], [524297, 524301], [528393, 528397], [790537, 790541, 792617, 792621], [49, 53, 57], [524305, 524309, 524313], [528401, 528405, 528409], [786465, 786469, 786473], [790529, 790533, 790537], [792609, 792613, 792617], [923681, 923685, 924721, 924725, 989225], [24, 25, 28, 29, 524312, 524313, 524316, 524317, 528408, 528409, 528412, 528413], [8, 9, 12, 13], [524296, 524297, 524300, 524301, 528392, 528393, 528396, 528397], [524296, 524297, 524300, 524301, 786472, 786473, 786476, 786477], [528392, 528393, 528396, 528397, 790536, 790537, 790540, 790541, 792616, 792617, 792620, 792621], [16, 17, 20, 21], [524304, 524305, 524308, 524309, 528400, 528401, 528404, 528405], [32, 33, 36, 37]]
def Xs35 : List (List ℕ) := [[524288, 524289, 524292, 524293], [528384, 528385, 528388, 528389], [790528, 790529, 790532, 790533, 792608, 792609, 792612, 792613], [786464, 786465, 786468, 786469, 917552, 917553, 917556, 917557], [790528, 790529, 790532, 790533, 921616, 921617, 921620, 921621], [792608, 792609, 792612, 792613, 923680, 923681, 923684, 923685, 924720, 924721, 924724, 924725], [48, 49, 52, 53, 56, 57], [524304, 524305, 524308, 524309, 524312, 524313], [528400, 528401, 528404, 528405, 528408, 528409], [786464, 786465, 786468, 786469, 786472, 786473], [790528, 790529, 790532, 790533, 790536, 790537], [792608, 792609, 792612, 792613, 792616, 792617], [923680, 923681, 923684, 923685, 924720, 924721, 924724, 924725, 989224, 989225], [14, 46, 524302, 528398], [6, 524294, 528390], [6, 38], [524294, 528390, 786470], [6, 22], [524294, 524310, 528390, 528406], [524294, 524310, 786470], [528390, 528406, 790534, 792614], [10, 524298, 528394], [10, 42], [524298, 528394, 786474]]
def Xs36 : List (List ℕ) := [[18, 524306, 528402], [2], [524290, 528386], [524290, 786466], [528386, 790530, 792610], [34, 50], [524290, 524306], [528386, 528402], [790530, 792610, 921618], [18, 26], [524306, 524314, 528402, 528410], [34, 42], [524290, 524298], [528386, 528394], [790530, 790538, 792610, 792618], [786466, 786474, 917554], [790530, 790538, 921618], [792610, 792618, 923682, 924722], [12, 14, 524300, 524302, 528396, 528398], [12, 14, 44, 46], [524300, 524302, 528396, 528398, 786476, 786478], [20, 22, 524308, 524310, 528404, 528406], [4, 6], [524292, 524294, 528388, 528390]]
def Xs37 : List (List ℕ) := [[524292, 524294, 786468, 786470], [528388, 528390, 790532, 790534, 792612, 792614], [36, 38, 52, 54], [524292, 524294, 524308, 524310], [528388, 528390, 528404, 528406], [790532, 790534, 792612, 792614, 921620, 921622], [24, 26, 524312, 524314, 528408, 528410], [8, 10], [524296, 524298, 528392, 528394], [524296, 524298, 786472, 786474], [528392, 528394, 790536, 790538, 792616, 792618], [16, 18], [524304, 524306, 528400, 528402], [32, 34], [524288, 524290], [528384, 528386], [790528, 790530, 792608, 792610], [786464, 786466, 917552, 917554], [790528, 790530, 921616, 921618], [792608, 792610, 923680, 923682, 924720, 924722], [48, 50, 56, 58], [524304, 524306, 524312, 524314], [528400, 528402, 528408, 528410], [786464, 786466, 786472, 786474]]
def Xs38 : List (List ℕ) := [[790528, 790530, 790536, 790538], [792608, 792610, 792616, 792618], [923680, 923682, 924720, 924722, 989224, 989226], [24, 26, 28], [524312, 524314, 524316, 528408, 528410, 528412], [40, 42, 44], [524296, 524298, 524300], [528392, 528394, 528396], [790536, 790538, 790540, 792616, 792618, 792620], [48, 50, 52], [524304, 524306, 524308], [528400, 528402, 528404], [786464, 786466, 786468], [790528, 790530, 790532], [792608, 792610, 792612], [923680, 923682, 923684, 924720, 924722, 924724], [917552, 917554, 917556, 983096, 983098], [921616, 921618, 921620, 987160, 987162], [923680, 923682, 923684, 989224, 989226], [924720, 924722, 924724, 990256, 990258, 990776, 990778], [990256, 990776, 1023028], [7, 524295, 528391], [7, 39], [524295, 528391, 786471]]
def Xs39 : List (List ℕ) := [[7, 23], [524295, 524311, 528391, 528407], [11, 524299, 528395], [11, 43], [524299, 528395, 786475], [19, 524307, 528403], [3], [524291, 528387], [524291, 786467], [528387, 790531, 792611], [35, 51], [524291, 524307], [528387, 528403], [790531, 792611, 921619], [35, 43], [524291, 524299], [528387, 528395], [790531, 790539, 792611, 792619], [13, 524301, 528397], [13, 45], [524301, 528397, 786477], [21, 524309, 528405], [5], [524293, 528389]]
def Xs40 : List (List ℕ) := [[524293, 786469], [528389, 790533, 792613], [37, 53], [524293, 524309], [528389, 528405], [790533, 792613, 921621], [25, 524313, 528409], [9], [524297, 528393], [524297, 786473], [528393, 790537, 792617], [17], [524305, 528401], [33], [524289], [528385], [790529, 792609], [786465, 917553], [790529, 921617], [792609, 923681, 924721], [49, 57], [524305, 524313], [528401, 528409], [786465, 786473]]
def Xs41 : List (List ℕ) := [[790529, 790537], [792609, 792617], [923681, 924721, 989225], [49, 53], [524305, 524309], [528401, 528405], [786465, 786469], [790529, 790533], [792609, 792613], [923681, 923685, 924721, 924725], [28, 524316, 528412], [12], [524300, 528396], [524300, 786476], [528396, 790540, 792620], [20], [524308, 528404], [36], [524292], [528388], [790532, 792612], [786468, 917556], [790532, 921620], [792612, 923684, 924724]]
def Xs42 : List (List ℕ) := [[24], [524312, 528408], [40], [524296], [528392], [790536, 792616], [48], [524304], [528400], [786464], [790528], [792608], [923680, 924720], [917552, 983096], [921616, 987160], [923680, 989224], [924720, 990256, 990776], [56, 60], [524312, 524316], [528408, 528412], [786472, 786476], [790536, 790540], [792616, 792620], [917552, 917556]]
def Xs43 : List (List ℕ) := [[921616, 921620], [923680, 923684], [924720, 924724], [3, 5, 6, 7, 35, 37, 38, 39, 524291, 524293, 524294, 524295, 528387, 528389, 528390, 528391], [7, 23, 39, 524295, 524311, 528391, 528407], [3, 5, 6, 7, 19, 21, 22, 23, 35, 37, 38, 39, 524291, 524293, 524294, 524295, 524307, 524309, 524310, 524311, 528387, 528389, 528390, 528391, 528403, 528405, 528406, 528407], [1, 2, 3, 11, 33, 34, 35, 43, 524289, 524290, 524291, 524299, 528385, 528386, 528387, 528395], [1, 2, 3, 11, 17, 18, 19, 524289, 524290, 524291, 524299, 524305, 524306, 524307, 528385, 528386, 528387, 528395, 528401, 528402, 528403], [1, 2, 3, 11, 17, 18, 19, 33, 34, 35, 43], [524289, 524290, 524291, 524299, 524305, 524306, 524307, 528385, 528386, 528387, 528395, 528401, 528402, 528403, 786465, 786466, 786467, 786475], [33, 34, 35, 49, 50, 51], [524289, 524290, 524291, 524305, 524306, 524307, 786465, 786466, 786467], [528385, 528386, 528387, 528401, 528402, 528403, 790529, 790530, 790531, 792609, 792610, 792611], [19, 27, 524307, 524315, 528403, 528411], [3, 11, 19], [524291, 524299, 524307, 528387, 528395, 528403], [524291, 524299, 524307, 786467, 786475], [528387, 528395, 528403, 790531, 790539, 792611, 792619], [1, 2, 3, 9, 10, 11, 524289, 524290, 524291, 524297, 524298, 524299, 528385, 528386, 528387, 528393, 528394, 528395], [1, 2, 3, 9, 10, 11, 33, 34, 35, 41, 42, 43], [524289, 524290, 524291, 524297, 524298, 524299, 528385, 528386, 528387, 528393, 528394, 528395, 786465, 786466, 786467, 786473, 786474, 786475], [1, 2, 3, 9, 10, 11, 17, 18, 19], [524289, 524290, 524291, 524297, 524298, 524299, 524305, 524306, 524307, 528385, 528386, 528387, 528393, 528394, 528395, 528401, 528402, 528403], [524289, 524290, 524291, 524297, 524298, 524299, 524305, 524306, 524307, 786465, 786466, 786467, 786473, 786474, 786475]]
def Xs44 : List (List ℕ) := [[528385, 528386, 528387, 528393, 528394, 528395, 528401, 528402, 528403, 790529, 790530, 790531, 790537, 790538, 790539, 792609, 792610, 792611, 792617, 792618, 792619], [4, 5, 36, 37, 524292, 524293, 528388, 528389], [4, 5, 20, 21, 524292, 524293, 524308, 524309, 528388, 528389, 528404, 528405], [4, 5, 20, 21, 36, 37], [524292, 524293, 524308, 524309, 528388, 528389, 528404, 528405, 786468, 786469], [8, 9, 13, 40, 41, 45, 524296, 524297, 524301, 528392, 528393, 528397], [0, 1, 5, 524288, 524289, 524293, 528384, 528385, 528389], [0, 1, 5, 32, 33, 37], [524288, 524289, 524293, 528384, 528385, 528389, 786464, 786465, 786469], [0, 1, 5, 16, 17, 21], [524288, 524289, 524293, 524304, 524305, 524309, 528384, 528385, 528389, 528400, 528401, 528405], [524288, 524289, 524293, 524304, 524305, 524309, 786464, 786465, 786469], [528384, 528385, 528389, 528400, 528401, 528405, 790528, 790529, 790533, 792608, 792609, 792613], [16, 17, 21, 24, 25, 524304, 524305, 524309, 524312, 524313, 528400, 528401, 528405, 528408, 528409], [0, 1, 5, 8, 9], [524288, 524289, 524293, 524296, 524297, 528384, 528385, 528389, 528392, 528393], [524288, 524289, 524293, 524296, 524297, 786464, 786465, 786469, 786472, 786473], [528384, 528385, 528389, 528392, 528393, 790528, 790529, 790533, 790536, 790537, 792608, 792609, 792613, 792616, 792617], [32, 33, 37, 40, 41, 48, 49, 53], [524288, 524289, 524293, 524296, 524297, 524304, 524305, 524309], [528384, 528385, 528389, 528392, 528393, 528400, 528401, 528405], [790528, 790529, 790533, 790536, 790537, 792608, 792609, 792613, 792616, 792617, 921616, 921617, 921621], [48, 49, 56, 57], [524304, 524305, 524312, 524313]]
def Xs45 : List (List ℕ) := [[528400, 528401, 528408, 528409], [786464, 786465, 786472, 786473, 917552, 917553], [790528, 790529, 790536, 790537, 921616, 921617], [792608, 792609, 792616, 792617, 923680, 923681, 924720, 924721], [25, 29, 524313, 524317, 528409, 528413], [9, 13], [524297, 524301, 528393, 528397], [524297, 524301, 786473, 786477], [528393, 528397, 790537, 790541, 792617, 792621], [17, 21, 25], [524305, 524309, 524313, 528401, 528405, 528409], [33, 37, 41], [524289, 524293, 524297], [528385, 528389, 528393], [790529, 790533, 790537, 792609, 792613, 792617], [786465, 786469, 786473, 917553, 917557], [790529, 790533, 790537, 921617, 921621], [792609, 792613, 792617, 923681, 923685, 924721, 924725], [8, 9, 12, 13, 524296, 524297, 524300, 524301, 528392, 528393, 528396, 528397], [8, 9, 12, 13, 40, 41, 44, 45], [524296, 524297, 524300, 524301, 528392, 528393, 528396, 528397, 786472, 786473, 786476, 786477], [16, 17, 20, 21, 524304, 524305, 524308, 524309, 528400, 528401, 528404, 528405], [0, 1, 4, 5], [524288, 524289, 524292, 524293, 528384, 528385, 528388, 528389]]
def Xs46 : List (List ℕ) := [[524288, 524289, 524292, 524293, 786464, 786465, 786468, 786469], [528384, 528385, 528388, 528389, 790528, 790529, 790532, 790533, 792608, 792609, 792612, 792613], [32, 33, 36, 37, 48, 49, 52, 53], [524288, 524289, 524292, 524293, 524304, 524305, 524308, 524309], [528384, 528385, 528388, 528389, 528400, 528401, 528404, 528405], [790528, 790529, 790532, 790533, 792608, 792609, 792612, 792613, 921616, 921617, 921620, 921621], [16, 17, 20, 21, 24, 25], [524304, 524305, 524308, 524309, 524312, 524313, 528400, 528401, 528404, 528405, 528408, 528409], [32, 33, 36, 37, 40, 41], [524288, 524289, 524292, 524293, 524296, 524297], [528384, 528385, 528388, 528389, 528392, 528393], [790528, 790529, 790532, 790533, 790536, 790537, 792608, 792609, 792612, 792613, 792616, 792617], [786464, 786465, 786468, 786469, 786472, 786473, 917552, 917553, 917556, 917557], [790528, 790529, 790532, 790533, 790536, 790537, 921616, 921617, 921620, 921621], [792608, 792609, 792612, 792613, 792616, 792617, 923680, 923681, 923684, 923685, 924720, 924721, 924724, 924725], [6, 38, 524294, 528390], [6, 22, 524294, 524310, 528390, 528406], [6, 22, 38], [524294, 524310, 528390, 528406, 786470], [10, 42, 524298, 528394], [2, 524290, 528386], [2, 34], [524290, 528386, 786466], [2, 18]]
def Xs47 : List (List ℕ) := [[524290, 524306, 528386, 528402], [524290, 524306, 786466], [528386, 528402, 790530, 792610], [18, 26, 524306, 524314, 528402, 528410], [2, 10], [524290, 524298, 528386, 528394], [524290, 524298, 786466, 786474], [528386, 528394, 790530, 790538, 792610, 792618], [34, 42, 50], [524290, 524298, 524306], [528386, 528394, 528402], [790530, 790538, 792610, 792618, 921618], [12, 14, 44, 46, 524300, 524302, 528396, 528398], [4, 6, 524292, 524294, 528388, 528390], [4, 6, 36, 38], [524292, 524294, 528388, 528390, 786468, 786470], [4, 6, 20, 22], [524292, 524294, 524308, 524310, 528388, 528390, 528404, 528406], [524292, 524294, 524308, 524310, 786468, 786470], [528388, 528390, 528404, 528406, 790532, 790534, 792612, 792614], [8, 10, 524296, 524298, 528392, 528394], [8, 10, 40, 42], [524296, 524298, 528392, 528394, 786472, 786474], [16, 18, 524304, 524306, 528400, 528402]]
def Xs48 : List (List ℕ) := [[0, 2], [524288, 524290, 528384, 528386], [524288, 524290, 786464, 786466], [528384, 528386, 790528, 790530, 792608, 792610], [32, 34, 48, 50], [524288, 524290, 524304, 524306], [528384, 528386, 528400, 528402], [790528, 790530, 792608, 792610, 921616, 921618], [16, 18, 24, 26], [524304, 524306, 524312, 524314, 528400, 528402, 528408, 528410], [32, 34, 40, 42], [524288, 524290, 524296, 524298], [528384, 528386, 528392, 528394], [790528, 790530, 790536, 790538, 792608, 792610, 792616, 792618], [786464, 786466, 786472, 786474, 917552, 917554], [790528, 790530, 790536, 790538, 921616, 921618], [792608, 792610, 792616, 792618, 923680, 923682, 924720, 924722], [24, 26, 28, 524312, 524314, 524316, 528408, 528410, 528412], [8, 10, 12], [524296, 524298, 524300, 528392, 528394, 528396], [524296, 524298, 524300, 786472, 786474, 786476], [528392, 528394, 528396, 790536, 790538, 790540, 792616, 792618, 792620], [16, 18, 20], [524304, 524306, 524308, 528400, 528402, 528404]]
def Xs49 : List (List ℕ) := [[32, 34, 36], [524288, 524290, 524292], [528384, 528386, 528388], [790528, 790530, 790532, 792608, 792610, 792612], [786464, 786466, 786468, 917552, 917554, 917556], [790528, 790530, 790532, 921616, 921618, 921620], [792608, 792610, 792612, 923680, 923682, 923684, 924720, 924722, 924724], [48, 50, 52, 56, 58], [524304, 524306, 524308, 524312, 524314], [528400, 528402, 528404, 528408, 528410], [786464, 786466, 786468, 786472, 786474], [790528, 790530, 790532, 790536, 790538], [792608, 792610, 792612, 792616, 792618], [923680, 923682, 923684, 924720, 924722, 924724, 989224, 989226], [917552, 917556, 983096], [921616, 921620, 987160], [923680, 923684, 989224], [924720, 924724, 990256, 990776], [7, 39, 524295, 528391], [7, 23, 524295, 524311, 528391, 528407], [11, 43, 524299, 528395], [3, 524291, 528387], [3, 35], [524291, 528387, 786467]]
def Xs50 : List (List ℕ) := [[3, 19], [524291, 524307, 528387, 528403], [524291, 524307, 786467], [528387, 528403, 790531, 792611], [3, 11], [524291, 524299, 528387, 528395], [524291, 524299, 786467, 786475], [528387, 528395, 790531, 790539, 792611, 792619], [13, 45, 524301, 528397], [5, 524293, 528389], [5, 37], [524293, 528389, 786469], [5, 21], [524293, 524309, 528389, 528405], [524293, 524309, 786469], [528389, 528405, 790533, 792613], [9, 524297, 528393], [9, 41], [524297, 528393, 786473], [17, 524305, 528401], [1], [524289, 528385], [524289, 786465], [528385, 790529, 792609]]
def Xs51 : List (List ℕ) := [[33, 49], [524289, 524305], [528385, 528401], [790529, 792609, 921617], [17, 25], [524305, 524313, 528401, 528409], [33, 41], [524289, 524297], [528385, 528393], [790529, 790537, 792609, 792617], [786465, 786473, 917553], [790529, 790537, 921617], [792609, 792617, 923681, 924721], [17, 21], [524305, 524309, 528401, 528405], [33, 37], [524289, 524293], [528385, 528389], [790529, 790533, 792609, 792613], [786465, 786469, 917553, 917557], [790529, 790533, 921617, 921621], [792609, 792613, 923681, 923685, 924721, 924725], [12, 524300, 528396], [12, 44]]
def Xs52 : List (List ℕ) := [[524300, 528396, 786476], [20, 524308, 528404], [4], [524292, 528388], [524292, 786468], [528388, 790532, 792612], [36, 52], [524292, 524308], [528388, 528404], [790532, 792612, 921620], [24, 524312, 528408], [8], [524296, 528392], [524296, 786472], [528392, 790536, 792616], [16], [524304, 528400], [32], [524288], [528384], [790528, 792608], [786464, 917552], [790528, 921616], [792608, 923680, 924720]]
def Xs53 : List (List ℕ) := [[48, 56], [524304, 524312], [528400, 528408], [786464, 786472], [790528, 790536], [792608, 792616], [923680, 924720, 989224], [24, 28], [524312, 524316, 528408, 528412], [40, 44], [524296, 524300], [528392, 528396], [790536, 790540, 792616, 792620], [48, 52], [524304, 524308], [528400, 528404], [786464, 786468], [790528, 790532], [792608, 792612], [923680, 923684, 924720, 924724], [1, 2, 3, 11, 17, 18, 19, 33, 34, 35, 43, 524289, 524290, 524291, 524299, 524305, 524306, 524307, 528385, 528386, 528387, 528395, 528401, 528402, 528403], [1, 2, 3, 17, 18, 19, 33, 34, 35], [524289, 524290, 524291, 524305, 524306, 524307, 528385, 528386, 528387, 528401, 528402, 528403, 786465, 786466, 786467], [528385, 528386, 528387, 790529, 790530, 790531, 792609, 792610, 792611]]
def Xs54 : List (List ℕ) := [[3, 11, 19, 524291, 524299, 524307, 528387, 528395, 528403], [3, 11, 19, 35, 43], [524291, 524299, 524307, 528387, 528395, 528403, 786467, 786475], [1, 2, 3, 9, 10, 11, 33, 34, 35, 41, 42, 43, 524289, 524290, 524291, 524297, 524298, 524299, 528385, 528386, 528387, 528393, 528394, 528395], [1, 2, 3, 9, 10, 11, 17, 18, 19, 524289, 524290, 524291, 524297, 524298, 524299, 524305, 524306, 524307, 528385, 528386, 528387, 528393, 528394, 528395, 528401, 528402, 528403], [1, 2, 3, 9, 10, 11, 17, 18, 19, 33, 34, 35, 41, 42, 43], [524289, 524290, 524291, 524297, 524298, 524299, 524305, 524306, 524307, 528385, 528386, 528387, 528393, 528394, 528395, 528401, 528402, 528403, 786465, 786466, 786467, 786473, 786474, 786475], [4, 5, 20, 21, 36, 37, 524292, 524293, 524308, 524309, 528388, 528389, 528404, 528405], [0, 1, 5, 32, 33, 37, 524288, 524289, 524293, 528384, 528385, 528389], [0, 1, 5, 16, 17, 21, 524288, 524289, 524293, 524304, 524305, 524309, 528384, 528385, 528389, 528400, 528401, 528405], [0, 1, 5, 16, 17, 21, 32, 33, 37], [524288, 524289, 524293, 524304, 524305, 524309, 528384, 528385, 528389, 528400, 528401, 528405, 786464, 786465, 786469], [0, 1, 5, 8, 9, 524288, 524289, 524293, 524296, 524297, 528384, 528385, 528389, 528392, 528393], [0, 1, 5, 8, 9, 32, 33, 37, 40, 41], [524288, 524289, 524293, 524296, 524297, 528384, 528385, 528389, 528392, 528393, 786464, 786465, 786469, 786472, 786473], [0, 1, 5, 8, 9, 16, 17, 21], [524288, 524289, 524293, 524296, 524297, 524304, 524305, 524309, 528384, 528385, 528389, 528392, 528393, 528400, 528401, 528405], [524288, 524289, 524293, 524296, 524297, 524304, 524305, 524309, 786464, 786465, 786469, 786472, 786473], [528384, 528385, 528389, 528392, 528393, 528400, 528401, 528405, 790528, 790529, 790533, 790536, 790537, 792608, 792609, 792613, 792616, 792617], [16, 17, 24, 25], [524304, 524305, 524312, 524313, 528400, 528401, 528408, 528409], [32, 33, 40, 41, 48, 49], [524288, 524289, 524296, 524297, 524304, 524305], [528384, 528385, 528392, 528393, 528400, 528401]]
def Xs55 : List (List ℕ) := [[790528, 790529, 790536, 790537, 792608, 792609, 792616, 792617, 921616, 921617], [792608, 792609, 923680, 923681, 924720, 924721], [9, 13, 524297, 524301, 528393, 528397], [9, 13, 41, 45], [524297, 524301, 528393, 528397, 786473, 786477], [17, 21, 25, 524305, 524309, 524313, 528401, 528405, 528409], [1, 5, 9], [524289, 524293, 524297, 528385, 528389, 528393], [524289, 524293, 524297, 786465, 786469, 786473], [528385, 528389, 528393, 790529, 790533, 790537, 792609, 792613, 792617], [33, 37, 41, 49, 53], [524289, 524293, 524297, 524305, 524309], [528385, 528389, 528393, 528401, 528405], [790529, 790533, 790537, 792609, 792613, 792617, 921617, 921621], [8, 9, 12, 13, 40, 41, 44, 45, 524296, 524297, 524300, 524301, 528392, 528393, 528396, 528397], [0, 1, 4, 5, 524288, 524289, 524292, 524293, 528384, 528385, 528388, 528389], [0, 1, 4, 5, 32, 33, 36, 37], [524288, 524289, 524292, 524293, 528384, 528385, 528388, 528389, 786464, 786465, 786468, 786469], [0, 1, 4, 5, 16, 17, 20, 21], [524288, 524289, 524292, 524293, 524304, 524305, 524308, 524309, 528384, 528385, 528388, 528389, 528400, 528401, 528404, 528405], [524288, 524289, 524292, 524293, 524304, 524305, 524308, 524309, 786464, 786465, 786468, 786469], [528384, 528385, 528388, 528389, 528400, 528401, 528404, 528405, 790528, 790529, 790532, 790533, 792608, 792609, 792612, 792613], [16, 17, 20, 21, 24, 25, 524304, 524305, 524308, 524309, 524312, 524313, 528400, 528401, 528404, 528405, 528408, 528409], [0, 1, 4, 5, 8, 9]]
def Xs56 : List (List ℕ) := [[524288, 524289, 524292, 524293, 524296, 524297, 528384, 528385, 528388, 528389, 528392, 528393], [524288, 524289, 524292, 524293, 524296, 524297, 786464, 786465, 786468, 786469, 786472, 786473], [528384, 528385, 528388, 528389, 528392, 528393, 790528, 790529, 790532, 790533, 790536, 790537, 792608, 792609, 792612, 792613, 792616, 792617], [32, 33, 36, 37, 40, 41, 48, 49, 52, 53], [524288, 524289, 524292, 524293, 524296, 524297, 524304, 524305, 524308, 524309], [528384, 528385, 528388, 528389, 528392, 528393, 528400, 528401, 528404, 528405], [790528, 790529, 790532, 790533, 790536, 790537, 792608, 792609, 792612, 792613, 792616, 792617, 921616, 921617, 921620, 921621], [6, 22, 38, 524294, 524310, 528390, 528406], [2, 34, 524290, 528386], [2, 18, 524290, 524306, 528386, 528402], [2, 18, 34], [524290, 524306, 528386, 528402, 786466], [2, 10, 524290, 524298, 528386, 528394], [2, 10, 34, 42], [524290, 524298, 528386, 528394, 786466, 786474], [2, 10, 18], [524290, 524298, 524306, 528386, 528394, 528402], [524290, 524298, 524306, 786466, 786474], [528386, 528394, 528402, 790530, 790538, 792610, 792618], [4, 6, 36, 38, 524292, 524294, 528388, 528390], [4, 6, 20, 22, 524292, 524294, 524308, 524310, 528388, 528390, 528404, 528406], [4, 6, 20, 22, 36, 38], [524292, 524294, 524308, 524310, 528388, 528390, 528404, 528406, 786468, 786470], [8, 10, 40, 42, 524296, 524298, 528392, 528394]]
def Xs57 : List (List ℕ) := [[0, 2, 524288, 524290, 528384, 528386], [0, 2, 32, 34], [524288, 524290, 528384, 528386, 786464, 786466], [0, 2, 16, 18], [524288, 524290, 524304, 524306, 528384, 528386, 528400, 528402], [524288, 524290, 524304, 524306, 786464, 786466], [528384, 528386, 528400, 528402, 790528, 790530, 792608, 792610], [16, 18, 24, 26, 524304, 524306, 524312, 524314, 528400, 528402, 528408, 528410], [0, 2, 8, 10], [524288, 524290, 524296, 524298, 528384, 528386, 528392, 528394], [524288, 524290, 524296, 524298, 786464, 786466, 786472, 786474], [528384, 528386, 528392, 528394, 790528, 790530, 790536, 790538, 792608, 792610, 792616, 792618], [32, 34, 40, 42, 48, 50], [524288, 524290, 524296, 524298, 524304, 524306], [528384, 528386, 528392, 528394, 528400, 528402], [790528, 790530, 790536, 790538, 792608, 792610, 792616, 792618, 921616, 921618], [8, 10, 12, 524296, 524298, 524300, 528392, 528394, 528396], [8, 10, 12, 40, 42, 44], [524296, 524298, 524300, 528392, 528394, 528396, 786472, 786474, 786476], [16, 18, 20, 524304, 524306, 524308, 528400, 528402, 528404], [0, 2, 4], [524288, 524290, 524292, 528384, 528386, 528388], [524288, 524290, 524292, 786464, 786466, 786468], [528384, 528386, 528388, 790528, 790530, 790532, 792608, 792610, 792612]]
def Xs58 : List (List ℕ) := [[32, 34, 36, 48, 50, 52], [524288, 524290, 524292, 524304, 524306, 524308], [528384, 528386, 528388, 528400, 528402, 528404], [790528, 790530, 790532, 792608, 792610, 792612, 921616, 921618, 921620], [16, 18, 20, 24, 26], [524304, 524306, 524308, 524312, 524314, 528400, 528402, 528404, 528408, 528410], [32, 34, 36, 40, 42], [524288, 524290, 524292, 524296, 524298], [528384, 528386, 528388, 528392, 528394], [790528, 790530, 790532, 790536, 790538, 792608, 792610, 792612, 792616, 792618], [786464, 786466, 786468, 786472, 786474, 917552, 917554, 917556], [790528, 790530, 790532, 790536, 790538, 921616, 921618, 921620], [792608, 792610, 792612, 792616, 792618, 923680, 923682, 923684, 924720, 924722, 924724], [48, 52, 56], [524304, 524308, 524312], [528400, 528404, 528408], [786464, 786468, 786472], [790528, 790532, 790536], [792608, 792612, 792616], [923680, 923684, 924720, 924724, 989224], [3, 35, 524291, 528387], [3, 19, 524291, 524307, 528387, 528403], [3, 19, 35], [524291, 524307, 528387, 528403, 786467]]
def Xs59 : List (List ℕ) := [[3, 11, 524291, 524299, 528387, 528395], [3, 11, 35, 43], [524291, 524299, 528387, 528395, 786467, 786475], [5, 37, 524293, 528389], [5, 21, 524293, 524309, 528389, 528405], [5, 21, 37], [524293, 524309, 528389, 528405, 786469], [9, 41, 524297, 528393], [1, 524289, 528385], [1, 33], [524289, 528385, 786465], [1, 17], [524289, 524305, 528385, 528401], [524289, 524305, 786465], [528385, 528401, 790529, 792609], [17, 25, 524305, 524313, 528401, 528409], [1, 9], [524289, 524297, 528385, 528393], [524289, 524297, 786465, 786473], [528385, 528393, 790529, 790537, 792609, 792617], [33, 41, 49], [524289, 524297, 524305], [528385, 528393, 528401], [790529, 790537, 792609, 792617, 921617]]
def Xs60 : List (List ℕ) := [[17, 21, 524305, 524309, 528401, 528405], [1, 5], [524289, 524293, 528385, 528389], [524289, 524293, 786465, 786469], [528385, 528389, 790529, 790533, 792609, 792613], [33, 37, 49, 53], [524289, 524293, 524305, 524309], [528385, 528389, 528401, 528405], [790529, 790533, 792609, 792613, 921617, 921621], [12, 44, 524300, 528396], [4, 524292, 528388], [4, 36], [524292, 528388, 786468], [4, 20], [524292, 524308, 528388, 528404], [524292, 524308, 786468], [528388, 528404, 790532, 792612], [8, 524296, 528392], [8, 40], [524296, 528392, 786472], [16, 524304, 528400], [0], [524288, 528384], [524288, 786464]]
def Xs61 : List (List ℕ) := [[528384, 790528, 792608], [32, 48], [524288, 524304], [528384, 528400], [790528, 792608, 921616], [16, 24], [524304, 524312, 528400, 528408], [32, 40], [524288, 524296], [528384, 528392], [790528, 790536, 792608, 792616], [786464, 786472, 917552], [790528, 790536, 921616], [792608, 792616, 923680, 924720], [24, 28, 524312, 524316, 528408, 528412], [8, 12], [524296, 524300, 528392, 528396], [524296, 524300, 786472, 786476], [528392, 528396, 790536, 790540, 792616, 792620], [16, 20], [524304, 524308, 528400, 528404], [32, 36], [524288, 524292], [528384, 528388]]
def Xs62 : List (List ℕ) := [[790528, 790532, 792608, 792612], [786464, 786468, 917552, 917556], [790528, 790532, 921616, 921620], [792608, 792612, 923680, 923684, 924720, 924724], [1, 2, 3, 17, 18, 19, 33, 34, 35, 524289, 524290, 524291, 524305, 524306, 524307, 528385, 528386, 528387, 528401, 528402, 528403], [524289, 524290, 524291, 528385, 528386, 528387, 786465, 786466, 786467], [3, 11, 19, 35, 43, 524291, 524299, 524307, 528387, 528395, 528403], [1, 2, 3, 9, 10, 11, 17, 18, 19, 33, 34, 35, 41, 42, 43, 524289, 524290, 524291, 524297, 524298, 524299, 524305, 524306, 524307, 528385, 528386, 528387, 528393, 528394, 528395, 528401, 528402, 528403], [0, 1, 5, 16, 17, 21, 32, 33, 37, 524288, 524289, 524293, 524304, 524305, 524309, 528384, 528385, 528389, 528400, 528401, 528405], [0, 1, 5, 8, 9, 32, 33, 37, 40, 41, 524288, 524289, 524293, 524296, 524297, 528384, 528385, 528389, 528392, 528393], [0, 1, 5, 8, 9, 16, 17, 21, 524288, 524289, 524293, 524296, 524297, 524304, 524305, 524309, 528384, 528385, 528389, 528392, 528393, 528400, 528401, 528405], [0, 1, 5, 8, 9, 16, 17, 21, 32, 33, 37, 40, 41], [524288, 524289, 524293, 524296, 524297, 524304, 524305, 524309, 528384, 528385, 528389, 528392, 528393, 528400, 528401, 528405, 786464, 786465, 786469, 786472, 786473], [16, 17, 24, 25, 524304, 524305, 524312, 524313, 528400, 528401, 528408, 528409], [0, 1, 8, 9, 16, 17], [524288, 524289, 524296, 524297, 524304, 524305, 528384, 528385, 528392, 528393, 528400, 528401], [524288, 524289, 524296, 524297, 524304, 524305, 786464, 786465, 786472, 786473], [528384, 528385, 528392, 528393, 528400, 528401, 790528, 790529, 790536, 790537, 792608, 792609, 792616, 792617], [786464, 786465, 917552, 917553], [790528, 790529, 792608, 792609, 921616, 921617], [9, 13, 41, 45, 524297, 524301, 528393, 528397], [1, 5, 9, 524289, 524293, 524297, 528385, 528389, 528393], [1, 5, 9, 33, 37, 41], [524289, 524293, 524297, 528385, 528389, 528393, 786465, 786469, 786473]]
def Xs63 : List (List ℕ) := [[1, 5, 9, 17, 21], [524289, 524293, 524297, 524305, 524309, 528385, 528389, 528393, 528401, 528405], [524289, 524293, 524297, 524305, 524309, 786465, 786469, 786473], [528385, 528389, 528393, 528401, 528405, 790529, 790533, 790537, 792609, 792613, 792617], [0, 1, 4, 5, 32, 33, 36, 37, 524288, 524289, 524292, 524293, 528384, 528385, 528388, 528389], [0, 1, 4, 5, 16, 17, 20, 21, 524288, 524289, 524292, 524293, 524304, 524305, 524308, 524309, 528384, 528385, 528388, 528389, 528400, 528401, 528404, 528405], [0, 1, 4, 5, 16, 17, 20, 21, 32, 33, 36, 37], [524288, 524289, 524292, 524293, 524304, 524305, 524308, 524309, 528384, 528385, 528388, 528389, 528400, 528401, 528404, 528405, 786464, 786465, 786468, 786469], [0, 1, 4, 5, 8, 9, 524288, 524289, 524292, 524293, 524296, 524297, 528384, 528385, 528388, 528389, 528392, 528393], [0, 1, 4, 5, 8, 9, 32, 33, 36, 37, 40, 41], [524288, 524289, 524292, 524293, 524296, 524297, 528384, 528385, 528388, 528389, 528392, 528393, 786464, 786465, 786468, 786469, 786472, 786473], [0, 1, 4, 5, 8, 9, 16, 17, 20, 21], [524288, 524289, 524292, 524293, 524296, 524297, 524304, 524305, 524308, 524309, 528384, 528385, 528388, 528389, 528392, 528393, 528400, 528401, 528404, 528405], [524288, 524289, 524292, 524293, 524296, 524297, 524304, 524305, 524308, 524309, 786464, 786465, 786468, 786469, 786472, 786473], [528384, 528385, 528388, 528389, 528392, 528393, 528400, 528401, 528404, 528405, 790528, 790529, 790532, 790533, 790536, 790537, 792608, 792609, 792612, 792613, 792616, 792617], [2, 18, 34, 524290, 524306, 528386, 528402], [2, 10, 34, 42, 524290, 524298, 528386, 528394], [2, 10, 18, 524290, 524298, 524306, 528386, 528394, 528402], [2, 10, 18, 34, 42], [524290, 524298, 524306, 528386, 528394, 528402, 786466, 786474], [4, 6, 20, 22, 36, 38, 524292, 524294, 524308, 524310, 528388, 528390, 528404, 528406], [0, 2, 32, 34, 524288, 524290, 528384, 528386], [0, 2, 16, 18, 524288, 524290, 524304, 524306, 528384, 528386, 528400, 528402], [0, 2, 16, 18, 32, 34]]
def Xs64 : List (List ℕ) := [[524288, 524290, 524304, 524306, 528384, 528386, 528400, 528402, 786464, 786466], [0, 2, 8, 10, 524288, 524290, 524296, 524298, 528384, 528386, 528392, 528394], [0, 2, 8, 10, 32, 34, 40, 42], [524288, 524290, 524296, 524298, 528384, 528386, 528392, 528394, 786464, 786466, 786472, 786474], [0, 2, 8, 10, 16, 18], [524288, 524290, 524296, 524298, 524304, 524306, 528384, 528386, 528392, 528394, 528400, 528402], [524288, 524290, 524296, 524298, 524304, 524306, 786464, 786466, 786472, 786474], [528384, 528386, 528392, 528394, 528400, 528402, 790528, 790530, 790536, 790538, 792608, 792610, 792616, 792618], [8, 10, 12, 40, 42, 44, 524296, 524298, 524300, 528392, 528394, 528396], [0, 2, 4, 524288, 524290, 524292, 528384, 528386, 528388], [0, 2, 4, 32, 34, 36], [524288, 524290, 524292, 528384, 528386, 528388, 786464, 786466, 786468], [0, 2, 4, 16, 18, 20], [524288, 524290, 524292, 524304, 524306, 524308, 528384, 528386, 528388, 528400, 528402, 528404], [524288, 524290, 524292, 524304, 524306, 524308, 786464, 786466, 786468], [528384, 528386, 528388, 528400, 528402, 528404, 790528, 790530, 790532, 792608, 792610, 792612], [16, 18, 20, 24, 26, 524304, 524306, 524308, 524312, 524314, 528400, 528402, 528404, 528408, 528410], [0, 2, 4, 8, 10], [524288, 524290, 524292, 524296, 524298, 528384, 528386, 528388, 528392, 528394], [524288, 524290, 524292, 524296, 524298, 786464, 786466, 786468, 786472, 786474], [528384, 528386, 528388, 528392, 528394, 790528, 790530, 790532, 790536, 790538, 792608, 792610, 792612, 792616, 792618], [32, 34, 36, 40, 42, 48, 50, 52], [524288, 524290, 524292, 524296, 524298, 524304, 524306, 524308], [528384, 528386, 528388, 528392, 528394, 528400, 528402, 528404]]
def Xs65 : List (List ℕ) := [[790528, 790530, 790532, 790536, 790538, 792608, 792610, 792612, 792616, 792618, 921616, 921618, 921620], [16, 20, 24], [524304, 524308, 524312, 528400, 528404, 528408], [32, 36, 40], [524288, 524292, 524296], [528384, 528388, 528392], [790528, 790532, 790536, 792608, 792612, 792616], [786464, 786468, 786472, 917552, 917556], [790528, 790532, 790536, 921616, 921620], [792608, 792612, 792616, 923680, 923684, 924720, 924724], [3, 19, 35, 524291, 524307, 528387, 528403], [3, 11, 35, 43, 524291, 524299, 528387, 528395], [5, 21, 37, 524293, 524309, 528389, 528405], [1, 33, 524289, 528385], [1, 17, 524289, 524305, 528385, 528401], [1, 17, 33], [524289, 524305, 528385, 528401, 786465], [1, 9, 524289, 524297, 528385, 528393], [1, 9, 33, 41], [524289, 524297, 528385, 528393, 786465, 786473], [1, 9, 17], [524289, 524297, 524305, 528385, 528393, 528401], [524289, 524297, 524305, 786465, 786473], [528385, 528393, 528401, 790529, 790537, 792609, 792617]]
def Xs66 : List (List ℕ) := [[1, 5, 524289, 524293, 528385, 528389], [1, 5, 33, 37], [524289, 524293, 528385, 528389, 786465, 786469], [1, 5, 17, 21], [524289, 524293, 524305, 524309, 528385, 528389, 528401, 528405], [524289, 524293, 524305, 524309, 786465, 786469], [528385, 528389, 528401, 528405, 790529, 790533, 792609, 792613], [4, 36, 524292, 528388], [4, 20, 524292, 524308, 528388, 528404], [4, 20, 36], [524292, 524308, 528388, 528404, 786468], [8, 40, 524296, 528392], [0, 524288, 528384], [0, 32], [524288, 528384, 786464], [0, 16], [524288, 524304, 528384, 528400], [524288, 524304, 786464], [528384, 528400, 790528, 792608], [16, 24, 524304, 524312, 528400, 528408], [0, 8], [524288, 524296, 528384, 528392], [524288, 524296, 786464, 786472], [528384, 528392, 790528, 790536, 792608, 792616]]
def Xs67 : List (List ℕ) := [[32, 40, 48], [524288, 524296, 524304], [528384, 528392, 528400], [790528, 790536, 792608, 792616, 921616], [8, 12, 524296, 524300, 528392, 528396], [8, 12, 40, 44], [524296, 524300, 528392, 528396, 786472, 786476], [16, 20, 524304, 524308, 528400, 528404], [0, 4], [524288, 524292, 528384, 528388], [524288, 524292, 786464, 786468], [528384, 528388, 790528, 790532, 792608, 792612], [32, 36, 48, 52], [524288, 524292, 524304, 524308], [528384, 528388, 528400, 528404], [790528, 790532, 792608, 792612, 921616, 921620], [1, 2, 3, 33, 34, 35, 524289, 524290, 524291, 528385, 528386, 528387], [0, 1, 5, 8, 9, 16, 17, 21, 32, 33, 37, 40, 41, 524288, 524289, 524293, 524296, 524297, 524304, 524305, 524309, 528384, 528385, 528389, 528392, 528393, 528400, 528401, 528405], [0, 1, 8, 9, 16, 17, 524288, 524289, 524296, 524297, 524304, 524305, 528384, 528385, 528392, 528393, 528400, 528401], [0, 1, 8, 9, 16, 17, 32, 33, 40, 41], [524288, 524289, 524296, 524297, 524304, 524305, 528384, 528385, 528392, 528393, 528400, 528401, 786464, 786465, 786472, 786473], [528384, 528385, 528392, 528393, 790528, 790529, 790536, 790537, 792608, 792609, 792616, 792617], [32, 33, 48, 49], [524288, 524289, 524304, 524305, 786464, 786465]]
def Xs68 : List (List ℕ) := [[528384, 528385, 528400, 528401, 790528, 790529, 792608, 792609], [1, 5, 9, 33, 37, 41, 524289, 524293, 524297, 528385, 528389, 528393], [1, 5, 9, 17, 21, 524289, 524293, 524297, 524305, 524309, 528385, 528389, 528393, 528401, 528405], [1, 5, 9, 17, 21, 33, 37, 41], [524289, 524293, 524297, 524305, 524309, 528385, 528389, 528393, 528401, 528405, 786465, 786469, 786473], [0, 1, 4, 5, 16, 17, 20, 21, 32, 33, 36, 37, 524288, 524289, 524292, 524293, 524304, 524305, 524308, 524309, 528384, 528385, 528388, 528389, 528400, 528401, 528404, 528405], [0, 1, 4, 5, 8, 9, 32, 33, 36, 37, 40, 41, 524288, 524289, 524292, 524293, 524296, 524297, 528384, 528385, 528388, 528389, 528392, 528393], [0, 1, 4, 5, 8, 9, 16, 17, 20, 21, 524288, 524289, 524292, 524293, 524296, 524297, 524304, 524305, 524308, 524309, 528384, 528385, 528388, 528389, 528392, 528393, 528400, 528401, 528404, 528405], [0, 1, 4, 5, 8, 9, 16, 17, 20, 21, 32, 33, 36, 37, 40, 41], [524288, 524289, 524292, 524293, 524296, 524297, 524304, 524305, 524308, 524309, 528384, 528385, 528388, 528389, 528392, 528393, 528400, 528401, 528404, 528405, 786464, 786465, 786468, 786469, 786472, 786473], [2, 10, 18, 34, 42, 524290, 524298, 524306, 528386, 528394, 528402], [0, 2, 16, 18, 32, 34, 524288, 524290, 524304, 524306, 528384, 528386, 528400, 528402], [0, 2, 8, 10, 32, 34, 40, 42, 524288, 524290, 524296, 524298, 528384, 528386, 528392, 528394], [0, 2, 8, 10, 16, 18, 524288, 524290, 524296, 524298, 524304, 524306, 528384, 528386, 528392, 528394, 528400, 528402], [0, 2, 8, 10, 16, 18, 32, 34, 40, 42], [524288, 524290, 524296, 524298, 524304, 524306, 528384, 528386, 528392, 528394, 528400, 528402, 786464, 786466, 786472, 786474], [0, 2, 4, 32, 34, 36, 524288, 524290, 524292, 528384, 528386, 528388], [0, 2, 4, 16, 18, 20, 524288, 524290, 524292, 524304, 524306, 524308, 528384, 528386, 528388, 528400, 528402, 528404], [0, 2, 4, 16, 18, 20, 32, 34, 36], [524288, 524290, 524292, 524304, 524306, 524308, 528384, 528386, 528388, 528400, 528402, 528404, 786464, 786466, 786468], [0, 2, 4, 8, 10, 524288, 524290, 524292, 524296, 524298, 528384, 528386, 528388, 528392, 528394], [0, 2, 4, 8, 10, 32, 34, 36, 40, 42], [524288, 524290, 524292, 524296, 524298, 528384, 528386, 528388, 528392, 528394, 786464, 786466, 786468, 786472, 786474], [0, 2, 4, 8, 10, 16, 18, 20]]
def Xs69 : List (List ℕ) := [[524288, 524290, 524292, 524296, 524298, 524304, 524306, 524308, 528384, 528386, 528388, 528392, 528394, 528400, 528402, 528404], [524288, 524290, 524292, 524296, 524298, 524304, 524306, 524308, 786464, 786466, 786468, 786472, 786474], [528384, 528386, 528388, 528392, 528394, 528400, 528402, 528404, 790528, 790530, 790532, 790536, 790538, 792608, 792610, 792612, 792616, 792618], [16, 20, 24, 524304, 524308, 524312, 528400, 528404, 528408], [0, 4, 8], [524288, 524292, 524296, 528384, 528388, 528392], [524288, 524292, 524296, 786464, 786468, 786472], [528384, 528388, 528392, 790528, 790532, 790536, 792608, 792612, 792616], [32, 36, 40, 48, 52], [524288, 524292, 524296, 524304, 524308], [528384, 528388, 528392, 528400, 528404], [790528, 790532, 790536, 792608, 792612, 792616, 921616, 921620], [1, 17, 33, 524289, 524305, 528385, 528401], [1, 9, 33, 41, 524289, 524297, 528385, 528393], [1, 9, 17, 524289, 524297, 524305, 528385, 528393, 528401], [1, 9, 17, 33, 41], [524289, 524297, 524305, 528385, 528393, 528401, 786465, 786473], [1, 5, 33, 37, 524289, 524293, 528385, 528389], [1, 5, 17, 21, 524289, 524293, 524305, 524309, 528385, 528389, 528401, 528405], [1, 5, 17, 21, 33, 37], [524289, 524293, 524305, 524309, 528385, 528389, 528401, 528405, 786465, 786469], [4, 20, 36, 524292, 524308, 528388, 528404], [0, 32, 524288, 528384], [0, 16, 524288, 524304, 528384, 528400]]
def Xs70 : List (List ℕ) := [[0, 16, 32], [524288, 524304, 528384, 528400, 786464], [0, 8, 524288, 524296, 528384, 528392], [0, 8, 32, 40], [524288, 524296, 528384, 528392, 786464, 786472], [0, 8, 16], [524288, 524296, 524304, 528384, 528392, 528400], [524288, 524296, 524304, 786464, 786472], [528384, 528392, 528400, 790528, 790536, 792608, 792616], [8, 12, 40, 44, 524296, 524300, 528392, 528396], [0, 4, 524288, 524292, 528384, 528388], [0, 4, 32, 36], [524288, 524292, 528384, 528388, 786464, 786468], [0, 4, 16, 20], [524288, 524292, 524304, 524308, 528384, 528388, 528400, 528404], [524288, 524292, 524304, 524308, 786464, 786468], [528384, 528388, 528400, 528404, 790528, 790532, 792608, 792612], [0, 1, 8, 9, 16, 17, 32, 33, 40, 41, 524288, 524289, 524296, 524297, 524304, 524305, 528384, 528385, 528392, 528393, 528400, 528401], [524288, 524289, 524296, 524297, 528384, 528385, 528392, 528393, 786464, 786465, 786472, 786473], [0, 1, 16, 17, 32, 33], [524288, 524289, 524304, 524305, 528384, 528385, 528400, 528401, 786464, 786465], [528384, 528385, 790528, 790529, 792608, 792609], [1, 5, 9, 17, 21, 33, 37, 41, 524289, 524293, 524297, 524305, 524309, 528385, 528389, 528393, 528401, 528405], [0, 1, 4, 5, 8, 9, 16, 17, 20, 21, 32, 33, 36, 37, 40, 41, 524288, 524289, 524292, 524293, 524296, 524297, 524304, 524305, 524308, 524309, 528384, 528385, 528388, 528389, 528392, 528393, 528400, 528401, 528404, 528405]]
def Xs71 : List (List ℕ) := [[0, 2, 8, 10, 16, 18, 32, 34, 40, 42, 524288, 524290, 524296, 524298, 524304, 524306, 528384, 528386, 528392, 528394, 528400, 528402], [0, 2, 4, 16, 18, 20, 32, 34, 36, 524288, 524290, 524292, 524304, 524306, 524308, 528384, 528386, 528388, 528400, 528402, 528404], [0, 2, 4, 8, 10, 32, 34, 36, 40, 42, 524288, 524290, 524292, 524296, 524298, 528384, 528386, 528388, 528392, 528394], [0, 2, 4, 8, 10, 16, 18, 20, 524288, 524290, 524292, 524296, 524298, 524304, 524306, 524308, 528384, 528386, 528388, 528392, 528394, 528400, 528402, 528404], [0, 2, 4, 8, 10, 16, 18, 20, 32, 34, 36, 40, 42], [524288, 524290, 524292, 524296, 524298, 524304, 524306, 524308, 528384, 528386, 528388, 528392, 528394, 528400, 528402, 528404, 786464, 786466, 786468, 786472, 786474], [0, 4, 8, 524288, 524292, 524296, 528384, 528388, 528392], [0, 4, 8, 32, 36, 40], [524288, 524292, 524296, 528384, 528388, 528392, 786464, 786468, 786472], [0, 4, 8, 16, 20], [524288, 524292, 524296, 524304, 524308, 528384, 528388, 528392, 528400, 528404], [524288, 524292, 524296, 524304, 524308, 786464, 786468, 786472], [528384, 528388, 528392, 528400, 528404, 790528, 790532, 790536, 792608, 792612, 792616], [1, 9, 17, 33, 41, 524289, 524297, 524305, 528385, 528393, 528401], [1, 5, 17, 21, 33, 37, 524289, 524293, 524305, 524309, 528385, 528389, 528401, 528405], [0, 16, 32, 524288, 524304, 528384, 528400], [0, 8, 32, 40, 524288, 524296, 528384, 528392], [0, 8, 16, 524288, 524296, 524304, 528384, 528392, 528400], [0, 8, 16, 32, 40], [524288, 524296, 524304, 528384, 528392, 528400, 786464, 786472], [0, 4, 32, 36, 524288, 524292, 528384, 528388], [0, 4, 16, 20, 524288, 524292, 524304, 524308, 528384, 528388, 528400, 528404], [0, 4, 16, 20, 32, 36], [524288, 524292, 524304, 524308, 528384, 528388, 528400, 528404, 786464, 786468]]
def Xs72 : List (List ℕ) := [[0, 1, 8, 9, 32, 33, 40, 41, 524288, 524289, 524296, 524297, 528384, 528385, 528392, 528393], [0, 1, 16, 17, 32, 33, 524288, 524289, 524304, 524305, 528384, 528385, 528400, 528401], [524288, 524289, 528384, 528385, 786464, 786465], [0, 2, 4, 8, 10, 16, 18, 20, 32, 34, 36, 40, 42, 524288, 524290, 524292, 524296, 524298, 524304, 524306, 524308, 528384, 528386, 528388, 528392, 528394, 528400, 528402, 528404], [0, 4, 8, 32, 36, 40, 524288, 524292, 524296, 528384, 528388, 528392], [0, 4, 8, 16, 20, 524288, 524292, 524296, 524304, 524308, 528384, 528388, 528392, 528400, 528404], [0, 4, 8, 16, 20, 32, 36, 40], [524288, 524292, 524296, 524304, 524308, 528384, 528388, 528392, 528400, 528404, 786464, 786468, 786472], [0, 8, 16, 32, 40, 524288, 524296, 524304, 528384, 528392, 528400], [0, 4, 16, 20, 32, 36, 524288, 524292, 524304, 524308, 528384, 528388, 528400, 528404], [0, 1, 32, 33, 524288, 524289, 528384, 528385], [0, 4, 8, 16, 20, 32, 36, 40, 524288, 524292, 524296, 524304, 524308, 528384, 528388, 528392, 528400, 528404], []]
def XsChunks : List (List (List ℕ)) := [Xs0, Xs1, Xs2, Xs3, Xs4, Xs5, Xs6, Xs7, Xs8, Xs9, Xs10, Xs11, Xs12, Xs13, Xs14, Xs15, Xs16, Xs17, Xs18, Xs19, Xs20, Xs21, Xs22, Xs23, Xs24, Xs25, Xs26, Xs27, Xs28, Xs29, Xs30, Xs31, Xs32, Xs33, Xs34, Xs35, Xs36, Xs37, Xs38, Xs39, Xs40, Xs41, Xs42, Xs43, Xs44, Xs45, Xs46, Xs47, Xs48, Xs49, Xs50, Xs51, Xs52, Xs53, Xs54, Xs55, Xs56, Xs57, Xs58, Xs59, Xs60, Xs61, Xs62, Xs63, Xs64, Xs65, Xs66, Xs67, Xs68, Xs69, Xs70, Xs71, Xs72]
def Xs : List (List ℕ) := XsChunks.flatten
def Ms : List ℕ := Xs.map bitsOfList
def sparseRows0 : List (List (ℕ × ℕ)) := [[(0, 1), (64, 2), (96, 3), (112, 4), (120, 5), (124, 6), (126, 7), (127, 8)], [(0, 9)], [(0, 10), (64, 11)], [(0, 12), (64, 13), (96, 14)], [(0, 15), (64, 16), (96, 17), (112, 18)], [(0, 19), (64, 20), (96, 21), (112, 22), (120, 23)], [(0, 24), (64, 25), (96, 26), (112, 27), (120, 28), (124, 29)], [(0, 30), (64, 31), (96, 32), (112, 33), (120, 34), (124, 35), (126, 36)], [(0, 37), (64, 38), (96, 39), (112, 40), (120, 41), (124, 42), (126, 43), (127, 8)], [(0, 9)], [(0, 44)], [(0, 45)], [(0, 46)], [(0, 47), (64, 48)], [(0, 12), (64, 49)], [(0, 50)], [(0, 51), (64, 52)], [(0, 53), (64, 54), (96, 55)], [(0, 15), (64, 16), (96, 56)], [(0, 57)], [(0, 58), (64, 59)], [(0, 60), (64, 61), (96, 62)], [(0, 63), (64, 64), (96, 65), (112, 66)], [(0, 19), (64, 20), (96, 21), (112, 67)]]
def sparseRows1 : List (List (ℕ × ℕ)) := [[(0, 68)], [(0, 69), (64, 70)], [(0, 71), (64, 72), (96, 73)], [(0, 74), (64, 75), (96, 76), (112, 77)], [(0, 78), (64, 79), (96, 80), (112, 81), (120, 82)], [(0, 24), (64, 25), (96, 26), (112, 27), (120, 83)], [(0, 84)], [(0, 85), (64, 86)], [(0, 87), (64, 88), (96, 89)], [(0, 90), (64, 91), (96, 92), (112, 93)], [(0, 94), (64, 95), (96, 96), (112, 97), (120, 98)], [(0, 99), (64, 100), (96, 101), (112, 102), (120, 103), (124, 104)], [(0, 30), (64, 31), (96, 32), (112, 33), (120, 34), (124, 35)], [(0, 105)], [(0, 106), (64, 107)], [(0, 108), (64, 109), (96, 110)], [(0, 111), (64, 112), (96, 113), (112, 114)], [(0, 115), (64, 116), (96, 117), (112, 118), (120, 119)], [(0, 120), (64, 121), (96, 122), (112, 123), (120, 124), (124, 125)], [(0, 30), (64, 31), (96, 32), (112, 33), (120, 34), (124, 126), (126, 36)], [(0, 44)], [(0, 127)], [(0, 46)], [(0, 128)]]
def sparseRows2 : List (List (ℕ × ℕ)) := [[(0, 129), (64, 130)], [(0, 131), (64, 132)], [(0, 50)], [(0, 133)], [(0, 134)], [(0, 135)], [(0, 136), (64, 137)], [(0, 53), (64, 138), (96, 139)], [(0, 140), (64, 141), (96, 142)], [(0, 57)], [(0, 143)], [(0, 144)], [(0, 145)], [(0, 146), (64, 147)], [(0, 60), (64, 148)], [(0, 149)], [(0, 150), (64, 151)], [(0, 152), (64, 153), (96, 154)], [(0, 63), (64, 64), (96, 155), (112, 156)], [(0, 157), (64, 158), (96, 159), (112, 160)], [(0, 68)], [(0, 161)], [(0, 162)], [(0, 163)]]
def sparseRows3 : List (List (ℕ × ℕ)) := [[(0, 164), (64, 165)], [(0, 71), (64, 166)], [(0, 167)], [(0, 168), (64, 169)], [(0, 170), (64, 171), (96, 172)], [(0, 74), (64, 75), (96, 173)], [(0, 174)], [(0, 175), (64, 176)], [(0, 177), (64, 178), (96, 179)], [(0, 180), (64, 181), (96, 182), (112, 183)], [(0, 78), (64, 79), (96, 80), (112, 184), (120, 185)], [(0, 186), (64, 187), (96, 188), (112, 189), (120, 190)], [(0, 84)], [(0, 191)], [(0, 192)], [(0, 193)], [(0, 194), (64, 195)], [(0, 87), (64, 196)], [(0, 197)], [(0, 198), (64, 199)], [(0, 200), (64, 201), (96, 202)], [(0, 90), (64, 91), (96, 203)], [(0, 204)], [(0, 205), (64, 206)]]
def sparseRows4 : List (List (ℕ × ℕ)) := [[(0, 207), (64, 208), (96, 209)], [(0, 210), (64, 211), (96, 212), (112, 213)], [(0, 94), (64, 95), (96, 96), (112, 214)], [(0, 215)], [(0, 216), (64, 217)], [(0, 218), (64, 219), (96, 220)], [(0, 221), (64, 222), (96, 223), (112, 224)], [(0, 225), (64, 226), (96, 227), (112, 228), (120, 229)], [(0, 99), (64, 100), (96, 101), (112, 102), (120, 230), (124, 104)], [(0, 105)], [(0, 231)], [(0, 232)], [(0, 233)], [(0, 234), (64, 235)], [(0, 108), (64, 236)], [(0, 237)], [(0, 238), (64, 239)], [(0, 240), (64, 241), (96, 242)], [(0, 111), (64, 112), (96, 243)], [(0, 244)], [(0, 245), (64, 246)], [(0, 247), (64, 248), (96, 249)], [(0, 250), (64, 251), (96, 252), (112, 253)], [(0, 115), (64, 116), (96, 117), (112, 254)]]
def sparseRows5 : List (List (ℕ × ℕ)) := [[(0, 255)], [(0, 256), (64, 257)], [(0, 258), (64, 259), (96, 260)], [(0, 261), (64, 262), (96, 263), (112, 264)], [(0, 265), (64, 266), (96, 267), (112, 268), (120, 269)], [(0, 120), (64, 121), (96, 122), (112, 123), (120, 270)], [(0, 271), (64, 272), (96, 273), (112, 274), (120, 275), (124, 276)], [(0, 127)], [(0, 128)], [(0, 277)], [(0, 278), (64, 130)], [(0, 279)], [(0, 280), (64, 132)], [(0, 133)], [(0, 281)], [(0, 135)], [(0, 282)], [(0, 283)], [(0, 284), (64, 285)], [(0, 286), (64, 287), (96, 139)], [(0, 288)], [(0, 289), (64, 290)], [(0, 140), (64, 291), (96, 142)], [(0, 143)]]
def sparseRows6 : List (List (ℕ × ℕ)) := [[(0, 292)], [(0, 145)], [(0, 293)], [(0, 294)], [(0, 295), (64, 296)], [(0, 149)], [(0, 297)], [(0, 298)], [(0, 299)], [(0, 300), (64, 301)], [(0, 152), (64, 302)], [(0, 303), (64, 304), (96, 305)], [(0, 306), (64, 307), (96, 308), (112, 156)], [(0, 309)], [(0, 310), (64, 311)], [(0, 312), (64, 313), (96, 314)], [(0, 157), (64, 158), (96, 315), (112, 160)], [(0, 161)], [(0, 316)], [(0, 163)], [(0, 317)], [(0, 318)], [(0, 319), (64, 320)], [(0, 167)]]
def sparseRows7 : List (List (ℕ × ℕ)) := [[(0, 321)], [(0, 322)], [(0, 323)], [(0, 324), (64, 325)], [(0, 170), (64, 326)], [(0, 327), (64, 328), (96, 329)], [(0, 174)], [(0, 330)], [(0, 331)], [(0, 332)], [(0, 333), (64, 334)], [(0, 177), (64, 335)], [(0, 336)], [(0, 337), (64, 338)], [(0, 339), (64, 340), (96, 341)], [(0, 180), (64, 181), (96, 342)], [(0, 343), (64, 344), (96, 345), (112, 346)], [(0, 347), (64, 348), (96, 349), (112, 350), (120, 185)], [(0, 351)], [(0, 352), (64, 353)], [(0, 354), (64, 355), (96, 356)], [(0, 357), (64, 358), (96, 359), (112, 360)], [(0, 186), (64, 187), (96, 188), (112, 361), (120, 190)], [(0, 191)]]
def sparseRows8 : List (List (ℕ × ℕ)) := [[(0, 362)], [(0, 193)], [(0, 363)], [(0, 364)], [(0, 365), (64, 366)], [(0, 197)], [(0, 367)], [(0, 368)], [(0, 369)], [(0, 370), (64, 371)], [(0, 200), (64, 372)], [(0, 373), (64, 374), (96, 375)], [(0, 204)], [(0, 376)], [(0, 377)], [(0, 378)], [(0, 379), (64, 380)], [(0, 207), (64, 381)], [(0, 382)], [(0, 383), (64, 384)], [(0, 385), (64, 386), (96, 387)], [(0, 210), (64, 211), (96, 388)], [(0, 389), (64, 390), (96, 391), (112, 392)], [(0, 215)]]
def sparseRows9 : List (List (ℕ × ℕ)) := [[(0, 393)], [(0, 394)], [(0, 395)], [(0, 396), (64, 397)], [(0, 218), (64, 398)], [(0, 399)], [(0, 400), (64, 401)], [(0, 402), (64, 403), (96, 404)], [(0, 221), (64, 222), (96, 405)], [(0, 406)], [(0, 407), (64, 408)], [(0, 409), (64, 410), (96, 411)], [(0, 412), (64, 413), (96, 414), (112, 415)], [(0, 225), (64, 226), (96, 227), (112, 416)], [(0, 417), (64, 418), (96, 419), (112, 420), (120, 421)], [(0, 231)], [(0, 422)], [(0, 233)], [(0, 423)], [(0, 424)], [(0, 425), (64, 130)], [(0, 237)], [(0, 426)], [(0, 427)]]
def sparseRows10 : List (List (ℕ × ℕ)) := [[(0, 428)], [(0, 429), (64, 430)], [(0, 240), (64, 431)], [(0, 286), (64, 432), (96, 139)], [(0, 244)], [(0, 433)], [(0, 434)], [(0, 435)], [(0, 436), (64, 437)], [(0, 247), (64, 438)], [(0, 439)], [(0, 440), (64, 441)], [(0, 442), (64, 443), (96, 444)], [(0, 250), (64, 251), (96, 445)], [(0, 306), (64, 307), (96, 446), (112, 156)], [(0, 255)], [(0, 447)], [(0, 448)], [(0, 449)], [(0, 450), (64, 451)], [(0, 258), (64, 452)], [(0, 453)], [(0, 454), (64, 455)], [(0, 456), (64, 457), (96, 458)]]
def sparseRows11 : List (List (ℕ × ℕ)) := [[(0, 261), (64, 262), (96, 459)], [(0, 460)], [(0, 461), (64, 462)], [(0, 463), (64, 464), (96, 465)], [(0, 466), (64, 467), (96, 468), (112, 469)], [(0, 265), (64, 266), (96, 267), (112, 470)], [(0, 347), (64, 348), (96, 349), (112, 471), (120, 185)], [(0, 472)], [(0, 473), (64, 474)], [(0, 475), (64, 476), (96, 477)], [(0, 478), (64, 479), (96, 480), (112, 481)], [(0, 482), (64, 483), (96, 484), (112, 485), (120, 486)], [(0, 271), (64, 272), (96, 273), (112, 274), (120, 487)], [(0, 277)], [(0, 488)], [(0, 279)], [(0, 489)], [(0, 281)], [(0, 282)], [(0, 490)], [(0, 491)], [(0, 492), (64, 493)], [(0, 494)], [(0, 495), (64, 496)]]
def sparseRows12 : List (List (ℕ × ℕ)) := [[(0, 288)], [(0, 497)], [(0, 498)], [(0, 499), (64, 500)], [(0, 292)], [(0, 293)], [(0, 501)], [(0, 502)], [(0, 503), (64, 296)], [(0, 297)], [(0, 504)], [(0, 299)], [(0, 505)], [(0, 506)], [(0, 507), (64, 508)], [(0, 509)], [(0, 510), (64, 511)], [(0, 303), (64, 512), (96, 513)], [(0, 514)], [(0, 515), (64, 516)], [(0, 517), (64, 518), (96, 519)], [(0, 309)], [(0, 520)], [(0, 521)]]
def sparseRows13 : List (List (ℕ × ℕ)) := [[(0, 522)], [(0, 523), (64, 524)], [(0, 312), (64, 525)], [(0, 526), (64, 527), (96, 528)], [(0, 316)], [(0, 317)], [(0, 529)], [(0, 530)], [(0, 531), (64, 320)], [(0, 321)], [(0, 532)], [(0, 323)], [(0, 533)], [(0, 534)], [(0, 535), (64, 536)], [(0, 537)], [(0, 538), (64, 539)], [(0, 327), (64, 540), (96, 329)], [(0, 330)], [(0, 541)], [(0, 332)], [(0, 542)], [(0, 543)], [(0, 544), (64, 545)]]
def sparseRows14 : List (List (ℕ × ℕ)) := [[(0, 336)], [(0, 546)], [(0, 547)], [(0, 548)], [(0, 549), (64, 550)], [(0, 339), (64, 551)], [(0, 552), (64, 553), (96, 554)], [(0, 555)], [(0, 556), (64, 557)], [(0, 558), (64, 559), (96, 560)], [(0, 343), (64, 344), (96, 561), (112, 562)], [(0, 563)], [(0, 564), (64, 565)], [(0, 566), (64, 567), (96, 568)], [(0, 569), (64, 570), (96, 571), (112, 572)], [(0, 351)], [(0, 573)], [(0, 574)], [(0, 575)], [(0, 576), (64, 577)], [(0, 354), (64, 578)], [(0, 579)], [(0, 580), (64, 581)], [(0, 582), (64, 583), (96, 584)]]
def sparseRows15 : List (List (ℕ × ℕ)) := [[(0, 357), (64, 358), (96, 585)], [(0, 586), (64, 587), (96, 588), (112, 589)], [(0, 362)], [(0, 363)], [(0, 590)], [(0, 591)], [(0, 592), (64, 366)], [(0, 367)], [(0, 593)], [(0, 369)], [(0, 594)], [(0, 595)], [(0, 596), (64, 597)], [(0, 598)], [(0, 599), (64, 600)], [(0, 373), (64, 601), (96, 375)], [(0, 376)], [(0, 602)], [(0, 378)], [(0, 603)], [(0, 604)], [(0, 605), (64, 606)], [(0, 382)], [(0, 607)]]
def sparseRows16 : List (List (ℕ × ℕ)) := [[(0, 608)], [(0, 609)], [(0, 610), (64, 611)], [(0, 385), (64, 612)], [(0, 613), (64, 614), (96, 615)], [(0, 616)], [(0, 617), (64, 618)], [(0, 619), (64, 620), (96, 621)], [(0, 389), (64, 390), (96, 622), (112, 392)], [(0, 393)], [(0, 623)], [(0, 395)], [(0, 624)], [(0, 625)], [(0, 626), (64, 627)], [(0, 399)], [(0, 628)], [(0, 629)], [(0, 630)], [(0, 631), (64, 632)], [(0, 402), (64, 633)], [(0, 634), (64, 635), (96, 636)], [(0, 406)], [(0, 637)]]
def sparseRows17 : List (List (ℕ × ℕ)) := [[(0, 638)], [(0, 639)], [(0, 640), (64, 641)], [(0, 409), (64, 642)], [(0, 643)], [(0, 644), (64, 645)], [(0, 646), (64, 647), (96, 648)], [(0, 412), (64, 413), (96, 649)], [(0, 650), (64, 651), (96, 652), (112, 653)], [(0, 654)], [(0, 655), (64, 656)], [(0, 657), (64, 658), (96, 659)], [(0, 660), (64, 661), (96, 662), (112, 663)], [(0, 417), (64, 418), (96, 419), (112, 664), (120, 665)], [(0, 422)], [(0, 423)], [(0, 666)], [(0, 667)], [(0, 426)], [(0, 668)], [(0, 428)], [(0, 669)], [(0, 670)], [(0, 671), (64, 672)]]
def sparseRows18 : List (List (ℕ × ℕ)) := [[(0, 673), (64, 674)], [(0, 433)], [(0, 675)], [(0, 435)], [(0, 676)], [(0, 677)], [(0, 678), (64, 679)], [(0, 439)], [(0, 680)], [(0, 681)], [(0, 682)], [(0, 683), (64, 684)], [(0, 442), (64, 685)], [(0, 686), (64, 687), (96, 688)], [(0, 689), (64, 690), (96, 691)], [(0, 447)], [(0, 692)], [(0, 449)], [(0, 693)], [(0, 694)], [(0, 695), (64, 696)], [(0, 453)], [(0, 697)], [(0, 698)]]
def sparseRows19 : List (List (ℕ × ℕ)) := [[(0, 699)], [(0, 700), (64, 701)], [(0, 456), (64, 702)], [(0, 703), (64, 704), (96, 705)], [(0, 460)], [(0, 706)], [(0, 707)], [(0, 708)], [(0, 709), (64, 710)], [(0, 463), (64, 711)], [(0, 712)], [(0, 713), (64, 714)], [(0, 715), (64, 716), (96, 717)], [(0, 466), (64, 467), (96, 718)], [(0, 719), (64, 720), (96, 721), (112, 722)], [(0, 723), (64, 724), (96, 725), (112, 726)], [(0, 472)], [(0, 727)], [(0, 728)], [(0, 729)], [(0, 730), (64, 731)], [(0, 475), (64, 732)], [(0, 733)], [(0, 734), (64, 735)]]
def sparseRows20 : List (List (ℕ × ℕ)) := [[(0, 736), (64, 737), (96, 738)], [(0, 478), (64, 479), (96, 739)], [(0, 740)], [(0, 741), (64, 742)], [(0, 743), (64, 744), (96, 745)], [(0, 746), (64, 747), (96, 748), (112, 749)], [(0, 482), (64, 483), (96, 484), (112, 750)], [(0, 751), (64, 752), (96, 753), (112, 754), (120, 665)], [(0, 488)], [(0, 489)], [(0, 490)], [(0, 491)], [(0, 755)], [(0, 756), (64, 493)], [(0, 494)], [(0, 757)], [(0, 758), (64, 672)], [(0, 497)], [(0, 759)], [(0, 760)], [(0, 761), (64, 493)], [(0, 501)], [(0, 502)], [(0, 762)]]
def sparseRows21 : List (List (ℕ × ℕ)) := [[(0, 504)], [(0, 505)], [(0, 763)], [(0, 764)], [(0, 765), (64, 508)], [(0, 509)], [(0, 766)], [(0, 767)], [(0, 768), (64, 769)], [(0, 770), (64, 771), (96, 513)], [(0, 514)], [(0, 772)], [(0, 773)], [(0, 774)], [(0, 775), (64, 776)], [(0, 517), (64, 777), (96, 688)], [(0, 520)], [(0, 778)], [(0, 522)], [(0, 779)], [(0, 780)], [(0, 781), (64, 782)], [(0, 783)], [(0, 784), (64, 785)]]
def sparseRows22 : List (List (ℕ × ℕ)) := [[(0, 526), (64, 786), (96, 513)], [(0, 529)], [(0, 530)], [(0, 787)], [(0, 532)], [(0, 533)], [(0, 788)], [(0, 789)], [(0, 790), (64, 536)], [(0, 537)], [(0, 791)], [(0, 792)], [(0, 793), (64, 794)], [(0, 541)], [(0, 542)], [(0, 795)], [(0, 796)], [(0, 797), (64, 545)], [(0, 546)], [(0, 798)], [(0, 548)], [(0, 799)], [(0, 800)], [(0, 801), (64, 802)]]
def sparseRows23 : List (List (ℕ × ℕ)) := [[(0, 803)], [(0, 804), (64, 805)], [(0, 552), (64, 806), (96, 554)], [(0, 555)], [(0, 807)], [(0, 808)], [(0, 809)], [(0, 810), (64, 811)], [(0, 558), (64, 812)], [(0, 813), (64, 814), (96, 815)], [(0, 816), (64, 817), (96, 818), (112, 562)], [(0, 563)], [(0, 819)], [(0, 820)], [(0, 821)], [(0, 822), (64, 823)], [(0, 566), (64, 824)], [(0, 825)], [(0, 826), (64, 827)], [(0, 828), (64, 829), (96, 830)], [(0, 569), (64, 570), (96, 831), (112, 722)], [(0, 573)], [(0, 832)], [(0, 575)]]
def sparseRows24 : List (List (ℕ × ℕ)) := [[(0, 833)], [(0, 834)], [(0, 835), (64, 836)], [(0, 579)], [(0, 837)], [(0, 838)], [(0, 839)], [(0, 840), (64, 841)], [(0, 582), (64, 842)], [(0, 843), (64, 844), (96, 845)], [(0, 846)], [(0, 847), (64, 848)], [(0, 849), (64, 850), (96, 851)], [(0, 586), (64, 587), (96, 852), (112, 562)], [(0, 590)], [(0, 591)], [(0, 853)], [(0, 593)], [(0, 594)], [(0, 854)], [(0, 855)], [(0, 856), (64, 597)], [(0, 598)], [(0, 857)]]
def sparseRows25 : List (List (ℕ × ℕ)) := [[(0, 858)], [(0, 859), (64, 860)], [(0, 602)], [(0, 603)], [(0, 861)], [(0, 862)], [(0, 863), (64, 606)], [(0, 607)], [(0, 864)], [(0, 609)], [(0, 865)], [(0, 866)], [(0, 867), (64, 868)], [(0, 869)], [(0, 870), (64, 871)], [(0, 613), (64, 872), (96, 615)], [(0, 616)], [(0, 873)], [(0, 874)], [(0, 875)], [(0, 876), (64, 877)], [(0, 619), (64, 878)], [(0, 879), (64, 880), (96, 881)], [(0, 623)]]
def sparseRows26 : List (List (ℕ × ℕ)) := [[(0, 624)], [(0, 882)], [(0, 883)], [(0, 884), (64, 627)], [(0, 628)], [(0, 885)], [(0, 630)], [(0, 886)], [(0, 887)], [(0, 888), (64, 889)], [(0, 890)], [(0, 891), (64, 892)], [(0, 634), (64, 893), (96, 636)], [(0, 637)], [(0, 894)], [(0, 639)], [(0, 895)], [(0, 896)], [(0, 897), (64, 898)], [(0, 643)], [(0, 899)], [(0, 900)], [(0, 901)], [(0, 902), (64, 903)]]
def sparseRows27 : List (List (ℕ × ℕ)) := [[(0, 646), (64, 904)], [(0, 905), (64, 906), (96, 907)], [(0, 908)], [(0, 909), (64, 910)], [(0, 911), (64, 912), (96, 913)], [(0, 650), (64, 651), (96, 914), (112, 653)], [(0, 654)], [(0, 915)], [(0, 916)], [(0, 917)], [(0, 918), (64, 919)], [(0, 657), (64, 920)], [(0, 921)], [(0, 922), (64, 923)], [(0, 924), (64, 925), (96, 926)], [(0, 660), (64, 661), (96, 927)], [(0, 928), (64, 929), (96, 930), (112, 931)], [(0, 751), (64, 752), (96, 753), (112, 932), (120, 665)], [(0, 666)], [(0, 667)], [(0, 668)], [(0, 669)], [(0, 933)], [(0, 934)]]
def sparseRows28 : List (List (ℕ × ℕ)) := [[(0, 935), (64, 672)], [(0, 936)], [(0, 937)], [(0, 675)], [(0, 676)], [(0, 938)], [(0, 939)], [(0, 940), (64, 679)], [(0, 680)], [(0, 941)], [(0, 682)], [(0, 942)], [(0, 943)], [(0, 944), (64, 945)], [(0, 946)], [(0, 947), (64, 948)], [(0, 686), (64, 949), (96, 688)], [(0, 950)], [(0, 951), (64, 952)], [(0, 689), (64, 953)], [(0, 692)], [(0, 693)], [(0, 954)], [(0, 955)]]
def sparseRows29 : List (List (ℕ × ℕ)) := [[(0, 956), (64, 696)], [(0, 697)], [(0, 957)], [(0, 699)], [(0, 958)], [(0, 959)], [(0, 960), (64, 961)], [(0, 962)], [(0, 963), (64, 964)], [(0, 703), (64, 965), (96, 705)], [(0, 706)], [(0, 966)], [(0, 708)], [(0, 967)], [(0, 968)], [(0, 969), (64, 970)], [(0, 712)], [(0, 971)], [(0, 972)], [(0, 973)], [(0, 974), (64, 975)], [(0, 715), (64, 976)], [(0, 977), (64, 978), (96, 979)], [(0, 980)]]
def sparseRows30 : List (List (ℕ × ℕ)) := [[(0, 981), (64, 982)], [(0, 983), (64, 984), (96, 985)], [(0, 719), (64, 720), (96, 986), (112, 722)], [(0, 987)], [(0, 988), (64, 989)], [(0, 990), (64, 991), (96, 992)], [(0, 723), (64, 724), (96, 993)], [(0, 727)], [(0, 994)], [(0, 729)], [(0, 995)], [(0, 996)], [(0, 997), (64, 998)], [(0, 733)], [(0, 999)], [(0, 1000)], [(0, 1001)], [(0, 1002), (64, 1003)], [(0, 736), (64, 1004)], [(0, 1005), (64, 1006), (96, 1007)], [(0, 740)], [(0, 1008)], [(0, 1009)], [(0, 1010)]]
def sparseRows31 : List (List (ℕ × ℕ)) := [[(0, 1011), (64, 1012)], [(0, 743), (64, 1013)], [(0, 1014)], [(0, 1015), (64, 1016)], [(0, 1017), (64, 1018), (96, 1019)], [(0, 746), (64, 747), (96, 1020)], [(0, 1021), (64, 1022), (96, 1023), (112, 1024)], [(0, 1025)], [(0, 1026), (64, 1027)], [(0, 1028), (64, 1029), (96, 1030)], [(0, 1031), (64, 1032), (96, 1033), (112, 1034)], [(0, 755)], [(0, 1035)], [(0, 757)], [(0, 1036)], [(0, 759)], [(0, 760)], [(0, 1037)], [(0, 762)], [(0, 763)], [(0, 764)], [(0, 1038)], [(0, 766)], [(0, 1039)]]
def sparseRows32 : List (List (ℕ × ℕ)) := [[(0, 1040)], [(0, 1041), (64, 508)], [(0, 1042)], [(0, 1043), (64, 1044)], [(0, 772)], [(0, 1045)], [(0, 774)], [(0, 1046)], [(0, 1047)], [(0, 1048), (64, 1049)], [(0, 778)], [(0, 779)], [(0, 1050)], [(0, 1051)], [(0, 1052), (64, 782)], [(0, 783)], [(0, 1053)], [(0, 1054)], [(0, 1055), (64, 1056)], [(0, 787)], [(0, 788)], [(0, 789)], [(0, 1057)], [(0, 791)]]
def sparseRows33 : List (List (ℕ × ℕ)) := [[(0, 1058)], [(0, 1059)], [(0, 1060), (64, 536)], [(0, 795)], [(0, 796)], [(0, 1061)], [(0, 798)], [(0, 799)], [(0, 1062)], [(0, 1063)], [(0, 1064), (64, 802)], [(0, 803)], [(0, 1065)], [(0, 1066)], [(0, 1067), (64, 1068)], [(0, 807)], [(0, 1069)], [(0, 809)], [(0, 1070)], [(0, 1071)], [(0, 1072), (64, 1073)], [(0, 1074)], [(0, 1075), (64, 1076)], [(0, 813), (64, 1077), (96, 554)]]
def sparseRows34 : List (List (ℕ × ℕ)) := [[(0, 1078)], [(0, 1079), (64, 1080)], [(0, 1081), (64, 1082), (96, 1083)], [(0, 819)], [(0, 1084)], [(0, 821)], [(0, 1085)], [(0, 1086)], [(0, 1087), (64, 1088)], [(0, 825)], [(0, 1089)], [(0, 1090)], [(0, 1091)], [(0, 1092), (64, 1093)], [(0, 828), (64, 1094)], [(0, 1095), (64, 1096), (96, 1097)], [(0, 832)], [(0, 833)], [(0, 1098)], [(0, 1099)], [(0, 1100), (64, 836)], [(0, 837)], [(0, 1101)], [(0, 839)]]
def sparseRows35 : List (List (ℕ × ℕ)) := [[(0, 1102)], [(0, 1103)], [(0, 1104), (64, 1105)], [(0, 1106)], [(0, 1107), (64, 1108)], [(0, 843), (64, 1109), (96, 845)], [(0, 846)], [(0, 1110)], [(0, 1111)], [(0, 1112)], [(0, 1113), (64, 1114)], [(0, 849), (64, 1115)], [(0, 1116), (64, 1117), (96, 1118)], [(0, 853)], [(0, 854)], [(0, 855)], [(0, 1119)], [(0, 857)], [(0, 1120)], [(0, 1121)], [(0, 1122), (64, 597)], [(0, 861)], [(0, 862)], [(0, 1123)]]
def sparseRows36 : List (List (ℕ × ℕ)) := [[(0, 864)], [(0, 865)], [(0, 1124)], [(0, 1125)], [(0, 1126), (64, 868)], [(0, 869)], [(0, 1127)], [(0, 1128)], [(0, 1129), (64, 1130)], [(0, 873)], [(0, 1131)], [(0, 875)], [(0, 1132)], [(0, 1133)], [(0, 1134), (64, 1135)], [(0, 1136)], [(0, 1137), (64, 1138)], [(0, 879), (64, 1139), (96, 615)], [(0, 882)], [(0, 883)], [(0, 1140)], [(0, 885)], [(0, 886)], [(0, 1141)]]
def sparseRows37 : List (List (ℕ × ℕ)) := [[(0, 1142)], [(0, 1143), (64, 889)], [(0, 890)], [(0, 1144)], [(0, 1145)], [(0, 1146), (64, 1147)], [(0, 894)], [(0, 895)], [(0, 1148)], [(0, 1149)], [(0, 1150), (64, 898)], [(0, 899)], [(0, 1151)], [(0, 901)], [(0, 1152)], [(0, 1153)], [(0, 1154), (64, 1155)], [(0, 1156)], [(0, 1157), (64, 1158)], [(0, 905), (64, 1159), (96, 907)], [(0, 908)], [(0, 1160)], [(0, 1161)], [(0, 1162)]]
def sparseRows38 : List (List (ℕ × ℕ)) := [[(0, 1163), (64, 1164)], [(0, 911), (64, 1165)], [(0, 1166), (64, 1167), (96, 1168)], [(0, 915)], [(0, 1169)], [(0, 917)], [(0, 1170)], [(0, 1171)], [(0, 1172), (64, 1173)], [(0, 921)], [(0, 1174)], [(0, 1175)], [(0, 1176)], [(0, 1177), (64, 1178)], [(0, 924), (64, 1179)], [(0, 1180), (64, 1181), (96, 1182)], [(0, 1183)], [(0, 1184), (64, 1185)], [(0, 1186), (64, 1187), (96, 1188)], [(0, 928), (64, 929), (96, 1189), (112, 653)], [(0, 1190), (64, 1191), (96, 1192), (112, 1193)], [(0, 933)], [(0, 934)], [(0, 1194)]]
def sparseRows39 : List (List (ℕ × ℕ)) := [[(0, 936)], [(0, 1195)], [(0, 938)], [(0, 939)], [(0, 1196)], [(0, 941)], [(0, 942)], [(0, 1197)], [(0, 1198)], [(0, 1199), (64, 945)], [(0, 946)], [(0, 1200)], [(0, 1201)], [(0, 1202), (64, 1203)], [(0, 950)], [(0, 1204)], [(0, 1205)], [(0, 1206), (64, 1207)], [(0, 954)], [(0, 955)], [(0, 1208)], [(0, 957)], [(0, 958)], [(0, 1209)]]
def sparseRows40 : List (List (ℕ × ℕ)) := [[(0, 1210)], [(0, 1211), (64, 961)], [(0, 962)], [(0, 1212)], [(0, 1213)], [(0, 1214), (64, 1215)], [(0, 966)], [(0, 967)], [(0, 1216)], [(0, 1217)], [(0, 1218), (64, 970)], [(0, 971)], [(0, 1219)], [(0, 973)], [(0, 1220)], [(0, 1221)], [(0, 1222), (64, 1223)], [(0, 1224)], [(0, 1225), (64, 1226)], [(0, 977), (64, 1227), (96, 979)], [(0, 980)], [(0, 1228)], [(0, 1229)], [(0, 1230)]]
def sparseRows41 : List (List (ℕ × ℕ)) := [[(0, 1231), (64, 1232)], [(0, 983), (64, 1233)], [(0, 1234), (64, 1235), (96, 1236)], [(0, 987)], [(0, 1237)], [(0, 1238)], [(0, 1239)], [(0, 1240), (64, 1241)], [(0, 990), (64, 1242)], [(0, 1243), (64, 1244), (96, 1245)], [(0, 994)], [(0, 995)], [(0, 1246)], [(0, 1247)], [(0, 1248), (64, 998)], [(0, 999)], [(0, 1249)], [(0, 1001)], [(0, 1250)], [(0, 1251)], [(0, 1252), (64, 1253)], [(0, 1254)], [(0, 1255), (64, 1256)], [(0, 1005), (64, 1257), (96, 1007)]]
def sparseRows42 : List (List (ℕ × ℕ)) := [[(0, 1008)], [(0, 1258)], [(0, 1010)], [(0, 1259)], [(0, 1260)], [(0, 1261), (64, 1262)], [(0, 1014)], [(0, 1263)], [(0, 1264)], [(0, 1265)], [(0, 1266), (64, 1267)], [(0, 1017), (64, 1268)], [(0, 1269), (64, 1270), (96, 1271)], [(0, 1272)], [(0, 1273), (64, 1274)], [(0, 1275), (64, 1276), (96, 1277)], [(0, 1021), (64, 1022), (96, 1278), (112, 1024)], [(0, 1025)], [(0, 1279)], [(0, 1280)], [(0, 1281)], [(0, 1282), (64, 1283)], [(0, 1028), (64, 1284)], [(0, 1285)]]
def sparseRows43 : List (List (ℕ × ℕ)) := [[(0, 1286), (64, 1287)], [(0, 1288), (64, 1289), (96, 1290)], [(0, 1031), (64, 1032), (96, 1291)], [(0, 1035)], [(0, 1036)], [(0, 1037)], [(0, 1038)], [(0, 1039)], [(0, 1040)], [(0, 1292)], [(0, 1042)], [(0, 1293)], [(0, 1294), (64, 1295)], [(0, 1045)], [(0, 1046)], [(0, 1296)], [(0, 1297)], [(0, 1298), (64, 1207)], [(0, 1050)], [(0, 1051)], [(0, 1299)], [(0, 1053)], [(0, 1300)], [(0, 1301)]]
def sparseRows44 : List (List (ℕ × ℕ)) := [[(0, 1302), (64, 782)], [(0, 1057)], [(0, 1058)], [(0, 1059)], [(0, 1303)], [(0, 1061)], [(0, 1062)], [(0, 1063)], [(0, 1304)], [(0, 1065)], [(0, 1305)], [(0, 1306)], [(0, 1307), (64, 802)], [(0, 1069)], [(0, 1070)], [(0, 1308)], [(0, 1309)], [(0, 1310), (64, 1073)], [(0, 1074)], [(0, 1311)], [(0, 1312)], [(0, 1313), (64, 1314)], [(0, 1078)], [(0, 1315)]]
def sparseRows45 : List (List (ℕ × ℕ)) := [[(0, 1316)], [(0, 1317)], [(0, 1318), (64, 1319)], [(0, 1081), (64, 1320), (96, 1321)], [(0, 1084)], [(0, 1085)], [(0, 1322)], [(0, 1323)], [(0, 1324), (64, 1088)], [(0, 1089)], [(0, 1325)], [(0, 1091)], [(0, 1326)], [(0, 1327)], [(0, 1328), (64, 1329)], [(0, 1330)], [(0, 1331), (64, 1332)], [(0, 1095), (64, 1333), (96, 1245)], [(0, 1098)], [(0, 1099)], [(0, 1334)], [(0, 1101)], [(0, 1102)], [(0, 1335)]]
def sparseRows46 : List (List (ℕ × ℕ)) := [[(0, 1336)], [(0, 1337), (64, 1105)], [(0, 1106)], [(0, 1338)], [(0, 1339)], [(0, 1340), (64, 1341)], [(0, 1110)], [(0, 1342)], [(0, 1112)], [(0, 1343)], [(0, 1344)], [(0, 1345), (64, 1346)], [(0, 1347)], [(0, 1348), (64, 1349)], [(0, 1116), (64, 1350), (96, 845)], [(0, 1119)], [(0, 1120)], [(0, 1121)], [(0, 1351)], [(0, 1123)], [(0, 1124)], [(0, 1125)], [(0, 1352)], [(0, 1127)]]
def sparseRows47 : List (List (ℕ × ℕ)) := [[(0, 1353)], [(0, 1354)], [(0, 1355), (64, 868)], [(0, 1131)], [(0, 1132)], [(0, 1356)], [(0, 1357)], [(0, 1358), (64, 1135)], [(0, 1136)], [(0, 1359)], [(0, 1360)], [(0, 1361), (64, 1362)], [(0, 1140)], [(0, 1141)], [(0, 1142)], [(0, 1363)], [(0, 1144)], [(0, 1364)], [(0, 1365)], [(0, 1366), (64, 889)], [(0, 1148)], [(0, 1149)], [(0, 1367)], [(0, 1151)]]
def sparseRows48 : List (List (ℕ × ℕ)) := [[(0, 1152)], [(0, 1368)], [(0, 1369)], [(0, 1370), (64, 1155)], [(0, 1156)], [(0, 1371)], [(0, 1372)], [(0, 1373), (64, 1374)], [(0, 1160)], [(0, 1375)], [(0, 1162)], [(0, 1376)], [(0, 1377)], [(0, 1378), (64, 1379)], [(0, 1380)], [(0, 1381), (64, 1382)], [(0, 1166), (64, 1383), (96, 907)], [(0, 1169)], [(0, 1170)], [(0, 1384)], [(0, 1385)], [(0, 1386), (64, 1173)], [(0, 1174)], [(0, 1387)]]
def sparseRows49 : List (List (ℕ × ℕ)) := [[(0, 1176)], [(0, 1388)], [(0, 1389)], [(0, 1390), (64, 1391)], [(0, 1392)], [(0, 1393), (64, 1394)], [(0, 1180), (64, 1395), (96, 1182)], [(0, 1183)], [(0, 1396)], [(0, 1397)], [(0, 1398)], [(0, 1399), (64, 1400)], [(0, 1186), (64, 1401)], [(0, 1402), (64, 1403), (96, 1404)], [(0, 1405)], [(0, 1406), (64, 1407)], [(0, 1408), (64, 1409), (96, 1410)], [(0, 1190), (64, 1191), (96, 1411), (112, 1024)], [(0, 1194)], [(0, 1195)], [(0, 1196)], [(0, 1197)], [(0, 1198)], [(0, 1412)]]
def sparseRows50 : List (List (ℕ × ℕ)) := [[(0, 1200)], [(0, 1413)], [(0, 1414)], [(0, 1415), (64, 945)], [(0, 1204)], [(0, 1416)], [(0, 1417)], [(0, 1418), (64, 1207)], [(0, 1208)], [(0, 1209)], [(0, 1210)], [(0, 1419)], [(0, 1212)], [(0, 1420)], [(0, 1421)], [(0, 1422), (64, 961)], [(0, 1216)], [(0, 1217)], [(0, 1423)], [(0, 1219)], [(0, 1220)], [(0, 1424)], [(0, 1425)], [(0, 1426), (64, 1223)]]
def sparseRows51 : List (List (ℕ × ℕ)) := [[(0, 1224)], [(0, 1427)], [(0, 1428)], [(0, 1429), (64, 1430)], [(0, 1228)], [(0, 1431)], [(0, 1230)], [(0, 1432)], [(0, 1433)], [(0, 1434), (64, 1435)], [(0, 1436)], [(0, 1437), (64, 1438)], [(0, 1234), (64, 1439), (96, 979)], [(0, 1237)], [(0, 1440)], [(0, 1239)], [(0, 1441)], [(0, 1442)], [(0, 1443), (64, 1444)], [(0, 1445)], [(0, 1446), (64, 1447)], [(0, 1243), (64, 1448), (96, 1245)], [(0, 1246)], [(0, 1247)]]
def sparseRows52 : List (List (ℕ × ℕ)) := [[(0, 1449)], [(0, 1249)], [(0, 1250)], [(0, 1450)], [(0, 1451)], [(0, 1452), (64, 1253)], [(0, 1254)], [(0, 1453)], [(0, 1454)], [(0, 1455), (64, 1456)], [(0, 1258)], [(0, 1259)], [(0, 1457)], [(0, 1458)], [(0, 1459), (64, 1262)], [(0, 1263)], [(0, 1460)], [(0, 1265)], [(0, 1461)], [(0, 1462)], [(0, 1463), (64, 1464)], [(0, 1465)], [(0, 1466), (64, 1467)], [(0, 1269), (64, 1468), (96, 1271)]]
def sparseRows53 : List (List (ℕ × ℕ)) := [[(0, 1272)], [(0, 1469)], [(0, 1470)], [(0, 1471)], [(0, 1472), (64, 1473)], [(0, 1275), (64, 1474)], [(0, 1475), (64, 1476), (96, 1477)], [(0, 1279)], [(0, 1478)], [(0, 1281)], [(0, 1479)], [(0, 1480)], [(0, 1481), (64, 1482)], [(0, 1285)], [(0, 1483)], [(0, 1484)], [(0, 1485)], [(0, 1486), (64, 1487)], [(0, 1288), (64, 1488)], [(0, 1489), (64, 1490), (96, 1491)], [(0, 1292)], [(0, 1293)], [(0, 1492)], [(0, 1493), (64, 1295)]]
def sparseRows54 : List (List (ℕ × ℕ)) := [[(0, 1296)], [(0, 1297)], [(0, 1494)], [(0, 1299)], [(0, 1300)], [(0, 1301)], [(0, 1495)], [(0, 1303)], [(0, 1304)], [(0, 1305)], [(0, 1306)], [(0, 1496)], [(0, 1308)], [(0, 1309)], [(0, 1497)], [(0, 1311)], [(0, 1498)], [(0, 1499)], [(0, 1500), (64, 1073)], [(0, 1315)], [(0, 1501)], [(0, 1317)], [(0, 1502)], [(0, 1503)]]
def sparseRows55 : List (List (ℕ × ℕ)) := [[(0, 1504), (64, 1505)], [(0, 1506), (64, 1507), (96, 1321)], [(0, 1322)], [(0, 1323)], [(0, 1508)], [(0, 1325)], [(0, 1326)], [(0, 1509)], [(0, 1510)], [(0, 1511), (64, 1329)], [(0, 1330)], [(0, 1512)], [(0, 1513)], [(0, 1514), (64, 1515)], [(0, 1334)], [(0, 1335)], [(0, 1336)], [(0, 1516)], [(0, 1338)], [(0, 1517)], [(0, 1518)], [(0, 1519), (64, 1105)], [(0, 1342)], [(0, 1343)]]
def sparseRows56 : List (List (ℕ × ℕ)) := [[(0, 1520)], [(0, 1521)], [(0, 1522), (64, 1346)], [(0, 1347)], [(0, 1523)], [(0, 1524)], [(0, 1525), (64, 1526)], [(0, 1351)], [(0, 1352)], [(0, 1353)], [(0, 1354)], [(0, 1527)], [(0, 1356)], [(0, 1357)], [(0, 1528)], [(0, 1359)], [(0, 1529)], [(0, 1530)], [(0, 1531), (64, 1135)], [(0, 1363)], [(0, 1364)], [(0, 1365)], [(0, 1532)], [(0, 1367)]]
def sparseRows57 : List (List (ℕ × ℕ)) := [[(0, 1368)], [(0, 1369)], [(0, 1533)], [(0, 1371)], [(0, 1534)], [(0, 1535)], [(0, 1536), (64, 1155)], [(0, 1375)], [(0, 1376)], [(0, 1537)], [(0, 1538)], [(0, 1539), (64, 1379)], [(0, 1380)], [(0, 1540)], [(0, 1541)], [(0, 1542), (64, 1543)], [(0, 1384)], [(0, 1385)], [(0, 1544)], [(0, 1387)], [(0, 1388)], [(0, 1545)], [(0, 1546)], [(0, 1547), (64, 1391)]]
def sparseRows58 : List (List (ℕ × ℕ)) := [[(0, 1392)], [(0, 1548)], [(0, 1549)], [(0, 1550), (64, 1551)], [(0, 1396)], [(0, 1552)], [(0, 1398)], [(0, 1553)], [(0, 1554)], [(0, 1555), (64, 1556)], [(0, 1557)], [(0, 1558), (64, 1559)], [(0, 1402), (64, 1560), (96, 1182)], [(0, 1405)], [(0, 1561)], [(0, 1562)], [(0, 1563)], [(0, 1564), (64, 1565)], [(0, 1408), (64, 1566)], [(0, 1567), (64, 1568), (96, 1569)], [(0, 1412)], [(0, 1413)], [(0, 1414)], [(0, 1570)]]
def sparseRows59 : List (List (ℕ × ℕ)) := [[(0, 1416)], [(0, 1417)], [(0, 1571)], [(0, 1419)], [(0, 1420)], [(0, 1421)], [(0, 1572)], [(0, 1423)], [(0, 1424)], [(0, 1425)], [(0, 1573)], [(0, 1427)], [(0, 1574)], [(0, 1575)], [(0, 1576), (64, 1223)], [(0, 1431)], [(0, 1432)], [(0, 1577)], [(0, 1578)], [(0, 1579), (64, 1435)], [(0, 1436)], [(0, 1580)], [(0, 1581)], [(0, 1582), (64, 1583)]]
def sparseRows60 : List (List (ℕ × ℕ)) := [[(0, 1440)], [(0, 1441)], [(0, 1584)], [(0, 1585)], [(0, 1586), (64, 1444)], [(0, 1445)], [(0, 1587)], [(0, 1588)], [(0, 1589), (64, 1590)], [(0, 1449)], [(0, 1450)], [(0, 1451)], [(0, 1591)], [(0, 1453)], [(0, 1592)], [(0, 1593)], [(0, 1594), (64, 1253)], [(0, 1457)], [(0, 1458)], [(0, 1595)], [(0, 1460)], [(0, 1461)], [(0, 1596)], [(0, 1597)]]
def sparseRows61 : List (List (ℕ × ℕ)) := [[(0, 1598), (64, 1464)], [(0, 1465)], [(0, 1599)], [(0, 1600)], [(0, 1601), (64, 1602)], [(0, 1469)], [(0, 1603)], [(0, 1471)], [(0, 1604)], [(0, 1605)], [(0, 1606), (64, 1607)], [(0, 1608)], [(0, 1609), (64, 1610)], [(0, 1475), (64, 1611), (96, 1271)], [(0, 1478)], [(0, 1479)], [(0, 1612)], [(0, 1613)], [(0, 1614), (64, 1482)], [(0, 1483)], [(0, 1615)], [(0, 1485)], [(0, 1616)], [(0, 1617)]]
def sparseRows62 : List (List (ℕ × ℕ)) := [[(0, 1618), (64, 1619)], [(0, 1620)], [(0, 1621), (64, 1622)], [(0, 1489), (64, 1623), (96, 1491)], [(0, 1492)], [(0, 1624)], [(0, 1494)], [(0, 1495)], [(0, 1496)], [(0, 1497)], [(0, 1498)], [(0, 1499)], [(0, 1625)], [(0, 1501)], [(0, 1502)], [(0, 1626)], [(0, 1627)], [(0, 1628), (64, 1629)], [(0, 1630)], [(0, 1631), (64, 1632)], [(0, 1508)], [(0, 1509)], [(0, 1510)], [(0, 1633)]]
def sparseRows63 : List (List (ℕ × ℕ)) := [[(0, 1512)], [(0, 1634)], [(0, 1635)], [(0, 1636), (64, 1329)], [(0, 1516)], [(0, 1517)], [(0, 1518)], [(0, 1637)], [(0, 1520)], [(0, 1521)], [(0, 1638)], [(0, 1523)], [(0, 1639)], [(0, 1640)], [(0, 1641), (64, 1346)], [(0, 1527)], [(0, 1528)], [(0, 1529)], [(0, 1530)], [(0, 1642)], [(0, 1532)], [(0, 1533)], [(0, 1534)], [(0, 1535)]]
def sparseRows64 : List (List (ℕ × ℕ)) := [[(0, 1643)], [(0, 1537)], [(0, 1538)], [(0, 1644)], [(0, 1540)], [(0, 1645)], [(0, 1646)], [(0, 1647), (64, 1379)], [(0, 1544)], [(0, 1545)], [(0, 1546)], [(0, 1648)], [(0, 1548)], [(0, 1649)], [(0, 1650)], [(0, 1651), (64, 1391)], [(0, 1552)], [(0, 1553)], [(0, 1652)], [(0, 1653)], [(0, 1654), (64, 1556)], [(0, 1557)], [(0, 1655)], [(0, 1656)]]
def sparseRows65 : List (List (ℕ × ℕ)) := [[(0, 1657), (64, 1658)], [(0, 1561)], [(0, 1659)], [(0, 1563)], [(0, 1660)], [(0, 1661)], [(0, 1662), (64, 1663)], [(0, 1664)], [(0, 1665), (64, 1666)], [(0, 1567), (64, 1667), (96, 1491)], [(0, 1570)], [(0, 1571)], [(0, 1572)], [(0, 1573)], [(0, 1574)], [(0, 1575)], [(0, 1668)], [(0, 1577)], [(0, 1578)], [(0, 1669)], [(0, 1580)], [(0, 1670)], [(0, 1671)], [(0, 1672), (64, 1435)]]
def sparseRows66 : List (List (ℕ × ℕ)) := [[(0, 1584)], [(0, 1585)], [(0, 1673)], [(0, 1587)], [(0, 1674)], [(0, 1675)], [(0, 1676), (64, 1444)], [(0, 1591)], [(0, 1592)], [(0, 1593)], [(0, 1677)], [(0, 1595)], [(0, 1596)], [(0, 1597)], [(0, 1678)], [(0, 1599)], [(0, 1679)], [(0, 1680)], [(0, 1681), (64, 1464)], [(0, 1603)], [(0, 1604)], [(0, 1682)], [(0, 1683)], [(0, 1684), (64, 1607)]]
def sparseRows67 : List (List (ℕ × ℕ)) := [[(0, 1608)], [(0, 1685)], [(0, 1686)], [(0, 1687), (64, 1688)], [(0, 1612)], [(0, 1613)], [(0, 1689)], [(0, 1615)], [(0, 1616)], [(0, 1690)], [(0, 1691)], [(0, 1692), (64, 1619)], [(0, 1620)], [(0, 1693)], [(0, 1694)], [(0, 1695), (64, 1696)], [(0, 1624)], [(0, 1625)], [(0, 1626)], [(0, 1627)], [(0, 1697)], [(0, 1698), (64, 1629)], [(0, 1630)], [(0, 1699)]]
def sparseRows68 : List (List (ℕ × ℕ)) := [[(0, 1700), (64, 1701)], [(0, 1633)], [(0, 1634)], [(0, 1635)], [(0, 1702)], [(0, 1637)], [(0, 1638)], [(0, 1639)], [(0, 1640)], [(0, 1703)], [(0, 1642)], [(0, 1643)], [(0, 1644)], [(0, 1645)], [(0, 1646)], [(0, 1704)], [(0, 1648)], [(0, 1649)], [(0, 1650)], [(0, 1705)], [(0, 1652)], [(0, 1653)], [(0, 1706)], [(0, 1655)]]
def sparseRows69 : List (List (ℕ × ℕ)) := [[(0, 1707)], [(0, 1708)], [(0, 1709), (64, 1556)], [(0, 1659)], [(0, 1660)], [(0, 1710)], [(0, 1711)], [(0, 1712), (64, 1663)], [(0, 1664)], [(0, 1713)], [(0, 1714)], [(0, 1715), (64, 1716)], [(0, 1668)], [(0, 1669)], [(0, 1670)], [(0, 1671)], [(0, 1717)], [(0, 1673)], [(0, 1674)], [(0, 1675)], [(0, 1718)], [(0, 1677)], [(0, 1678)], [(0, 1679)]]
def sparseRows70 : List (List (ℕ × ℕ)) := [[(0, 1680)], [(0, 1719)], [(0, 1682)], [(0, 1683)], [(0, 1720)], [(0, 1685)], [(0, 1721)], [(0, 1722)], [(0, 1723), (64, 1607)], [(0, 1689)], [(0, 1690)], [(0, 1691)], [(0, 1724)], [(0, 1693)], [(0, 1725)], [(0, 1726)], [(0, 1727), (64, 1619)], [(0, 1697)], [(0, 1728)], [(0, 1699)], [(0, 1729)], [(0, 1730), (64, 1701)], [(0, 1702)], [(0, 1703)]]
def sparseRows71 : List (List (ℕ × ℕ)) := [[(0, 1704)], [(0, 1705)], [(0, 1706)], [(0, 1707)], [(0, 1708)], [(0, 1731)], [(0, 1710)], [(0, 1711)], [(0, 1732)], [(0, 1713)], [(0, 1733)], [(0, 1734)], [(0, 1735), (64, 1663)], [(0, 1717)], [(0, 1718)], [(0, 1719)], [(0, 1720)], [(0, 1721)], [(0, 1722)], [(0, 1736)], [(0, 1724)], [(0, 1725)], [(0, 1726)], [(0, 1737)]]
def sparseRows72 : List (List (ℕ × ℕ)) := [[(0, 1728)], [(0, 1729)], [(0, 1738)], [(0, 1731)], [(0, 1732)], [(0, 1733)], [(0, 1734)], [(0, 1739)], [(0, 1736)], [(0, 1737)], [(0, 1738)], [(0, 1739)], []]
def sparseRowsChunks : List (List (List (ℕ × ℕ))) := [sparseRows0, sparseRows1, sparseRows2, sparseRows3, sparseRows4, sparseRows5, sparseRows6, sparseRows7, sparseRows8, sparseRows9, sparseRows10, sparseRows11, sparseRows12, sparseRows13, sparseRows14, sparseRows15, sparseRows16, sparseRows17, sparseRows18, sparseRows19, sparseRows20, sparseRows21, sparseRows22, sparseRows23, sparseRows24, sparseRows25, sparseRows26, sparseRows27, sparseRows28, sparseRows29, sparseRows30, sparseRows31, sparseRows32, sparseRows33, sparseRows34, sparseRows35, sparseRows36, sparseRows37, sparseRows38, sparseRows39, sparseRows40, sparseRows41, sparseRows42, sparseRows43, sparseRows44, sparseRows45, sparseRows46, sparseRows47, sparseRows48, sparseRows49, sparseRows50, sparseRows51, sparseRows52, sparseRows53, sparseRows54, sparseRows55, sparseRows56, sparseRows57, sparseRows58, sparseRows59, sparseRows60, sparseRows61, sparseRows62, sparseRows63, sparseRows64, sparseRows65, sparseRows66, sparseRows67, sparseRows68, sparseRows69, sparseRows70, sparseRows71, sparseRows72]
def sparseRows : List (List (ℕ × ℕ)) := sparseRowsChunks.flatten
def NX : List (List ℕ) := denseTable 128 1740 sparseRows
def sparseTargets : List (List ℕ) := sparseRows.map (List.map Prod.snd)
def classTable0 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 1, 1, 1, 1, 9, 10, 1, 11, 12, 13, 1, 11, 14, 15, 16]
def classTable1 : List ℕ := [1, 11, 14, 17, 18, 19, 1, 11, 14, 17, 20, 21, 22, 1, 11, 14, 17, 20, 23, 24, 1, 1, 1, 1]
def classTable2 : List ℕ := [25, 9, 1, 1, 1, 1, 11, 26, 12, 1, 1, 1, 1, 11, 10, 1, 11, 14, 27, 15, 1, 1, 1, 1]
def classTable3 : List ℕ := [11, 10, 1, 11, 14, 13, 1, 11, 14, 17, 28, 18, 1, 1, 1, 1, 11, 10, 1, 11, 14, 13, 1, 11]
def classTable4 : List ℕ := [14, 17, 16, 1, 11, 14, 17, 20, 29, 1, 1, 1, 1, 11, 10, 1, 11, 14, 13, 1, 11, 14, 17, 16]
def classTable5 : List ℕ := [1, 11, 14, 17, 20, 19, 23, 1, 1, 1, 25, 1, 25, 1, 1, 1, 1, 1, 9, 26, 1, 11, 26, 1]
def classTable6 : List ℕ := [1, 1, 1, 1, 9, 1, 1, 1, 1, 11, 10, 12, 27, 1, 11, 14, 27, 1, 1, 1, 1, 1, 9, 1]
def classTable7 : List ℕ := [1, 1, 1, 11, 10, 12, 1, 1, 1, 1, 11, 10, 1, 11, 14, 13, 15, 28, 1, 11, 14, 17, 28, 1]
def classTable8 : List ℕ := [1, 1, 1, 1, 9, 1, 1, 1, 1, 11, 10, 12, 1, 1, 1, 1, 11, 10, 1, 11, 14, 13, 15, 1]
def classTable9 : List ℕ := [1, 1, 1, 11, 10, 1, 11, 14, 13, 1, 11, 14, 17, 16, 18, 1, 1, 1, 1, 1, 9, 1, 1, 1]
def classTable10 : List ℕ := [1, 11, 10, 12, 1, 1, 1, 1, 11, 10, 1, 11, 14, 13, 15, 1, 1, 1, 1, 11, 10, 1, 11, 14]
def classTable11 : List ℕ := [13, 1, 11, 14, 17, 16, 18, 1, 11, 14, 17, 20, 19, 1, 1, 1, 1, 1, 1, 1, 1, 25, 1, 9]
def classTable12 : List ℕ := [1, 1, 1, 9, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 9, 1, 11, 26, 1, 11, 12, 1, 1, 1]
def classTable13 : List ℕ := [1, 11, 10, 12, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 9, 1, 11, 26, 1, 1, 1, 1, 1, 9]
def classTable14 : List ℕ := [1, 1, 1, 1, 11, 10, 12, 1, 11, 14, 27, 1, 11, 14, 15, 1, 1, 1, 1, 11, 10, 1, 11, 14]
def classTable15 : List ℕ := [13, 15, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 9, 1, 11, 26, 1, 1, 1, 1, 1, 9, 1, 1]
def classTable16 : List ℕ := [1, 1, 11, 10, 12, 1, 11, 14, 27, 1, 1, 1, 1, 1, 9, 1, 1, 1, 1, 11, 10, 12, 1, 1]
def classTable17 : List ℕ := [1, 1, 11, 10, 1, 11, 14, 13, 15, 1, 11, 14, 17, 28, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9]
def classTable18 : List ℕ := [11, 1, 1, 1, 1, 1, 9, 1, 1, 1, 1, 11, 10, 12, 14, 1, 1, 1, 1, 1, 9, 1, 1, 1]
def classTable19 : List ℕ := [1, 11, 10, 12, 1, 1, 1, 1, 11, 10, 1, 11, 14, 13, 15, 17, 1, 1, 1, 1, 11, 10, 1, 11]
def classTable20 : List ℕ := [14, 13, 1, 11, 14, 17, 16, 18, 1, 1, 1, 1, 1, 25, 1, 1, 25, 1, 1, 1, 25, 1, 1, 1]
def classTable21 : List ℕ := [1, 1, 1, 1, 25, 1, 1, 1, 9, 26, 1, 1, 1, 1, 11, 26, 1, 1, 1, 1, 1, 9, 1, 11]
def classTable22 : List ℕ := [26, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 9, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 9]
def classTable23 : List ℕ := [1, 11, 26, 1, 1, 1, 1, 11, 10, 12, 27, 1, 1, 1, 1, 11, 10, 1, 11, 14, 27, 1, 1, 1]
def classTable24 : List ℕ := [1, 1, 9, 1, 1, 1, 1, 11, 10, 12, 1, 11, 14, 27, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1]
def classTable25 : List ℕ := [1, 9, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 9, 1, 11, 26, 1, 1, 1, 1, 11, 10, 12, 1]
def classTable26 : List ℕ := [1, 1, 1, 25, 1, 1, 1, 1, 1, 9, 1, 11, 26, 1, 1, 1, 1, 1, 9, 1, 1, 1, 1, 11]
def classTable27 : List ℕ := [10, 12, 1, 11, 14, 27, 1, 1, 1, 1, 11, 10, 1, 11, 14, 13, 15, 28, 1, 1, 1, 1, 1, 1]
def classTable28 : List ℕ := [25, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 9, 1, 11, 26, 1, 11, 10, 1, 1, 1, 1]
def classTable29 : List ℕ := [25, 1, 1, 1, 1, 1, 9, 1, 11, 26, 1, 1, 1, 1, 1, 9, 1, 1, 1, 1, 11, 10, 12, 1]
def classTable30 : List ℕ := [11, 14, 27, 1, 11, 14, 13, 1, 1, 1, 1, 1, 9, 1, 1, 1, 1, 11, 10, 12, 1, 1, 1, 1]
def classTable31 : List ℕ := [11, 10, 1, 11, 14, 13, 15, 1, 11, 14, 17, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def classTable32 : List ℕ := [1, 25, 1, 9, 1, 1, 1, 1, 1, 9, 1, 1, 1, 1, 25, 1, 1, 1, 9, 1, 1, 1, 1, 1]
def classTable33 : List ℕ := [1, 1, 25, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 9, 1, 1, 1, 1, 1, 9, 1, 11, 26]
def classTable34 : List ℕ := [1, 11, 12, 1, 1, 1, 1, 1, 9, 1, 1, 1, 1, 11, 10, 12, 1, 1, 1, 1, 25, 1, 1, 1]
def classTable35 : List ℕ := [1, 1, 9, 1, 11, 26, 1, 1, 1, 1, 11, 10, 12, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1]
def classTable36 : List ℕ := [1, 1, 1, 1, 25, 1, 1, 1, 9, 1, 1, 1, 1, 1, 9, 1, 11, 26, 1, 1, 1, 1, 1, 1]
def classTable37 : List ℕ := [1, 25, 1, 1, 1, 9, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 9, 1, 11, 26, 1, 1, 1, 1]
def classTable38 : List ℕ := [11, 10, 12, 1, 1, 1, 1, 1, 9, 1, 1, 1, 1, 11, 10, 12, 1, 11, 14, 27, 15, 1, 1, 1]
def classTable39 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 9, 1, 1, 1, 9, 1, 1, 1, 1, 1, 1]
def classTable40 : List ℕ := [1, 25, 1, 1, 1, 9, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 9, 1, 11, 26, 1, 1, 1, 1]
def classTable41 : List ℕ := [11, 10, 12, 1, 1, 1, 1, 11, 10, 12, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 9, 1, 11, 26]
def classTable42 : List ℕ := [1, 1, 1, 1, 1, 9, 1, 1, 1, 1, 11, 10, 12, 1, 11, 14, 27, 1, 1, 1, 1, 11, 10, 1]
def classTable43 : List ℕ := [11, 14, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 1]
def classTable44 : List ℕ := [25, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 25, 1, 1, 1, 9, 1, 1]
def classTable45 : List ℕ := [1, 1, 11, 26, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 9, 1, 11, 26, 1, 1, 1, 1, 1, 1]
def classTable46 : List ℕ := [1, 25, 1, 1, 1, 9, 1, 1, 1, 1, 1, 9, 1, 11, 26, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def classTable47 : List ℕ := [1, 1, 25, 1, 1, 1, 1, 25, 1, 1, 1, 9, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1]
def classTable48 : List ℕ := [1, 1, 1, 25, 1, 1, 1, 9, 1, 1, 1, 1, 1, 9, 1, 11, 26, 1, 1, 1, 1, 25, 1, 1]
def classTable49 : List ℕ := [1, 1, 1, 9, 1, 11, 26, 1, 1, 1, 1, 11, 10, 12, 1, 11, 14, 27, 1, 1, 1, 1, 1, 1]
def classTable50 : List ℕ := [1, 1, 1, 25, 1, 1, 1, 25, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 1, 1, 25]
def classTable51 : List ℕ := [1, 1, 1, 9, 1, 1, 1, 1, 1, 9, 1, 11, 26, 1, 1, 1, 1, 1, 9, 1, 11, 26, 1, 1]
def classTable52 : List ℕ := [1, 1, 1, 1, 1, 25, 1, 1, 1, 9, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 9, 1, 11, 26]
def classTable53 : List ℕ := [1, 1, 1, 1, 11, 10, 12, 1, 1, 1, 1, 1, 9, 1, 1, 1, 1, 11, 10, 12, 1, 1, 1, 25]
def classTable54 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1]
def classTable55 : List ℕ := [9, 26, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 9, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1]
def classTable56 : List ℕ := [1, 1, 25, 1, 1, 1, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1]
def classTable57 : List ℕ := [1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 25, 1, 1, 1, 9, 1, 1, 1, 1, 1, 1, 1, 25]
def classTable58 : List ℕ := [1, 1, 1, 9, 1, 1, 1, 1, 1, 9, 1, 11, 26, 1, 1, 1, 1, 11, 10, 12, 1, 1, 1, 1]
def classTable59 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 25, 1, 1, 1, 9]
def classTable60 : List ℕ := [1, 1, 1, 1, 25, 1, 1, 1, 9, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 1, 1]
def classTable61 : List ℕ := [25, 1, 1, 1, 9, 1, 1, 1, 1, 1, 9, 1, 11, 26, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1]
def classTable62 : List ℕ := [9, 1, 11, 26, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 1, 9, 1, 1, 1, 1]
def classTable63 : List ℕ := [1, 1, 1, 25, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def classTable64 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 25, 1, 1, 1]
def classTable65 : List ℕ := [9, 1, 1, 1, 1, 1, 9, 1, 11, 26, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25]
def classTable66 : List ℕ := [1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 25]
def classTable67 : List ℕ := [1, 1, 1, 9, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 9, 1, 1, 1, 1, 1, 25, 1, 1]
def classTable68 : List ℕ := [25, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def classTable69 : List ℕ := [1, 1, 25, 1, 1, 1, 1, 25, 1, 1, 1, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def classTable70 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 25, 1, 1]
def classTable71 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def classTable72 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 30]
def classTableChunks : List (List ℕ) := [classTable0, classTable1, classTable2, classTable3, classTable4, classTable5, classTable6, classTable7, classTable8, classTable9, classTable10, classTable11, classTable12, classTable13, classTable14, classTable15, classTable16, classTable17, classTable18, classTable19, classTable20, classTable21, classTable22, classTable23, classTable24, classTable25, classTable26, classTable27, classTable28, classTable29, classTable30, classTable31, classTable32, classTable33, classTable34, classTable35, classTable36, classTable37, classTable38, classTable39, classTable40, classTable41, classTable42, classTable43, classTable44, classTable45, classTable46, classTable47, classTable48, classTable49, classTable50, classTable51, classTable52, classTable53, classTable54, classTable55, classTable56, classTable57, classTable58, classTable59, classTable60, classTable61, classTable62, classTable63, classTable64, classTable65, classTable66, classTable67, classTable68, classTable69, classTable70, classTable71, classTable72]
def classTable : List ℕ := classTableChunks.flatten
def classOf (k : ℕ) : ℕ := (classTableChunks.getD (k / 24) []).getD (k % 24) 0
def quotient : List (List ℕ) := [[1, 2, 3, 4, 5, 6, 7, 8], [1], [1, 1], [1, 9, 10], [1, 11, 12, 13], [1, 11, 14, 15, 16], [1, 11, 14, 17, 18, 19], [1, 11, 14, 17, 20, 21, 22], [1, 8, 11, 14, 17, 20, 23, 24], [1, 25], [1, 9], [1, 1], [1, 11, 26], [1, 11, 12], [1, 10, 11], [1, 11, 14, 27], [1, 11, 14, 15], [1, 11, 13, 14], [1, 11, 14, 17, 28], [1, 11, 14, 17, 18], [1, 11, 14, 16, 17], [1, 11, 14, 17, 20, 29], [1, 11, 14, 17, 20, 21], [1, 11, 14, 17, 19, 20], [1, 11, 14, 17, 20, 22, 23], [1, 25], [1, 9, 26], [1, 11, 12, 27], [1, 11, 14, 15, 28], [1, 11, 14, 17, 18, 29], []]
def qAccept : List ℕ := [8, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0]

def ac0 : List ℕ := [8, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac1 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac2 : List ℕ := [2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1]
def ac3 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac4 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac5 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1]
def ac6 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1]
def ac7 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1]
def ac8 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac9 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac10 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac11 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1]
def ac12 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1]
def ac13 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1]
def ac14 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac15 : List ℕ := [1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1]
def ac16 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac17 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac18 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac19 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac20 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1]
def ac21 : List ℕ := [1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1]
def ac22 : List ℕ := [2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1]
def ac23 : List ℕ := [1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1]
def ac24 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1]
def ac25 : List ℕ := [1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1]
def ac26 : List ℕ := [1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac27 : List ℕ := [1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1]
def ac28 : List ℕ := [2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1]
def ac29 : List ℕ := [2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac30 : List ℕ := [1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac31 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac32 : List ℕ := [1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac33 : List ℕ := [1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2]
def ac34 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1]
def ac35 : List ℕ := [1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1]
def ac36 : List ℕ := [1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1]
def ac37 : List ℕ := [1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1]
def ac38 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1]
def ac39 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac40 : List ℕ := [1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1]
def ac41 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2]
def ac42 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1]
def ac43 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1]
def ac44 : List ℕ := [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1]
def ac45 : List ℕ := [1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1]
def ac46 : List ℕ := [1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac47 : List ℕ := [1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1]
def ac48 : List ℕ := [1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1]
def ac49 : List ℕ := [1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1]
def ac50 : List ℕ := [1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2]
def ac51 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1]
def ac52 : List ℕ := [1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2]
def ac53 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2]
def ac54 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1]
def ac55 : List ℕ := [1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1]
def ac56 : List ℕ := [1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1]
def ac57 : List ℕ := [1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2]
def ac58 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac59 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1]
def ac60 : List ℕ := [1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1]
def ac61 : List ℕ := [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1]
def ac62 : List ℕ := [1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1]
def ac63 : List ℕ := [1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac64 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1]
def ac65 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2]
def ac66 : List ℕ := [1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2]
def ac67 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1]
def ac68 : List ℕ := [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac69 : List ℕ := [1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac70 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1]
def ac71 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ac72 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0]
def acChunks : List (List ℕ) := [ac0, ac1, ac2, ac3, ac4, ac5, ac6, ac7, ac8, ac9, ac10, ac11, ac12, ac13, ac14, ac15, ac16, ac17, ac18, ac19, ac20, ac21, ac22, ac23, ac24, ac25, ac26, ac27, ac28, ac29, ac30, ac31, ac32, ac33, ac34, ac35, ac36, ac37, ac38, ac39, ac40, ac41, ac42, ac43, ac44, ac45, ac46, ac47, ac48, ac49, ac50, ac51, ac52, ac53, ac54, ac55, ac56, ac57, ac58, ac59, ac60, ac61, ac62, ac63, ac64, ac65, ac66, ac67, ac68, ac69, ac70, ac71, ac72]
def ac : List ℕ := acChunks.flatten

def dg (c i : ℕ) : ℕ := c / 2 ^ i % 2
def lexDigits (a b : ℕ) : List ℕ → Bool
  | [] => true
  | i :: t => if dg a i < dg b i then true else if dg a i = dg b i then lexDigits a b t else false
def crN (a b : ℕ) : Bool := lexDigits b a (List.range 7)
theorem col_val (c : CD 2 6) (i : Fin 7) : (BarkerCounting.col c i).val = dg c.val i.val := by rfl
theorem lexDigits_iff (a b : CD 2 6) (l : List (Fin 7)) :
    lexDigits a.val b.val (l.map Fin.val) = true ↔ LexOK (BarkerCounting.col a) (BarkerCounting.col b) l := by
  induction l with
  | nil => simp [lexDigits, LexOK]
  | cons i l ih =>
    simp only [List.map_cons, lexDigits, LexOK] at *
    simp only [Fin.lt_def, Fin.ext_iff, col_val]
    by_cases h : dg a.val i.val < dg b.val i.val <;>
      by_cases e : dg a.val i.val = dg b.val i.val <;> simp [h,e,ih]
theorem orc_hcr : ∀ c c' : CD 2 6, crN c.val c'.val = true ↔ colrel false c c' := by
  intro c c'
  unfold crN colrel
  simp only [Bool.false_eq_true, if_false]
  rw [List.ofFn_eq_map, List.ofFn_eq_map, lexok_iff]
  simpa [List.finRange, List.range, List.range.loop] using (lexDigits_iff c' c (List.finRange 7))
def bmN (c : ℕ) : ℕ := (List.range 6).foldr (fun i acc => (if dg c (i + 1) < dg c (i) then 2 ^ i else 0) + acc) 0
def emN (c : ℕ) : ℕ := (List.range 6).foldr (fun i acc => (if dg c (i + 1) = dg c (i) then 2 ^ i else 0) + acc) 0
theorem orc_hbm : ∀ c : CD 2 6, bmN c.val = badmask true c := by decide +kernel
theorem orc_hem : ∀ c : CD 2 6, emN c.val = eqmask true c := by decide +kernel
def orc : Orc 2 6 true false offs := ⟨crN, bmN, emN, orc_hcr, orc_hbm, orc_hem⟩

def qValues : List (List ℕ) := [[8, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0], [14, 1, 2, 3, 4, 5, 6, 7, 8, 3, 2, 2, 4, 3, 3, 5, 4, 4, 6, 5, 5, 7, 6, 6, 7, 3, 4, 5, 6, 7, 0], [36, 1, 2, 6, 10, 15, 21, 28, 36, 4, 4, 2, 7, 7, 5, 11, 11, 9, 16, 16, 14, 22, 22, 20, 27, 4, 8, 12, 17, 23, 0], [119, 1, 2, 9, 17, 30, 49, 75, 114, 5, 5, 2, 11, 10, 7, 20, 19, 15, 34, 33, 28, 54, 53, 47, 73, 5, 13, 22, 36, 56, 0], [297, 1, 2, 11, 24, 49, 92, 160, 287, 6, 6, 2, 16, 14, 8, 32, 30, 20, 61, 59, 44, 109, 107, 86, 153, 6, 19, 36, 66, 115, 0], [626, 1, 2, 13, 33, 73, 151, 291, 601, 7, 7, 2, 22, 19, 9, 47, 43, 25, 97, 92, 61, 190, 184, 134, 268, 7, 26, 55, 109, 207, 0], [1165, 1, 2, 15, 44, 102, 226, 472, 1101, 8, 8, 2, 29, 25, 10, 67, 59, 31, 146, 134, 80, 305, 288, 190, 416, 8, 34, 80, 168, 341, 0], [1963, 1, 2, 17, 57, 139, 324, 717, 1831, 9, 9, 2, 37, 32, 11, 93, 80, 38, 212, 190, 103, 465, 429, 258, 602, 9, 43, 112, 248, 531, 0], [3088, 1, 2, 19, 72, 187, 454, 1049, 2846, 10, 10, 2, 46, 40, 12, 126, 107, 46, 300, 264, 132, 686, 620, 345, 842, 10, 53, 152, 355, 795, 0], [4630, 1, 2, 21, 89, 248, 625, 1499, 4226, 11, 11, 2, 56, 49, 13, 167, 141, 55, 416, 361, 168, 988, 879, 457, 1158, 11, 64, 201, 496, 1156, 0], [6711, 1, 2, 23, 108, 324, 848, 2106, 6080, 12, 12, 2, 67, 59, 14, 217, 183, 65, 567, 487, 212, 1395, 1227, 600, 1575, 12, 76, 260, 679, 1643, 0], [9492, 1, 2, 25, 129, 417, 1136, 2916, 8549, 13, 13, 2, 79, 70, 15, 277, 234, 76, 761, 649, 265, 1937, 1689, 781, 2121, 13, 89, 330, 913, 2292, 0], [13175, 1, 2, 27, 152, 529, 1504, 3985, 11810, 14, 14, 2, 92, 82, 16, 348, 295, 88, 1007, 855, 328, 2651, 2296, 1008, 2829, 14, 103, 412, 1208, 3147, 0], [18010, 1, 2, 29, 177, 662, 1969, 5382, 16082, 15, 15, 2, 106, 95, 17, 431, 367, 101, 1315, 1114, 402, 3582, 3086, 1290, 3739, 15, 118, 507, 1575, 4261, 0], [24304, 1, 2, 31, 204, 818, 2550, 7191, 21634, 16, 16, 2, 121, 109, 18, 527, 451, 115, 1696, 1436, 488, 4784, 4105, 1637, 4899, 16, 134, 616, 2026, 5697, 0], [32431, 1, 2, 33, 233, 999, 3268, 9513, 28794, 17, 17, 2, 137, 124, 19, 637, 548, 130, 2162, 1832, 587, 6321, 5408, 2060, 6366, 17, 151, 740, 2574, 7529, 0], [42843, 1, 2, 35, 264, 1207, 4146, 12468, 37959, 18, 18, 2, 154, 140, 20, 762, 659, 146, 2726, 2314, 700, 8268, 7060, 2571, 8207, 18, 169, 880, 3233, 9843, 0]]
def cache0 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(0, 0, [(0, 0)]), (1, 0, [(0, 1)]), (2, 0, [(0, 2)]), (3, 0, [(0, 3)]), (4, 0, [(0, 4)]), (5, 0, [(0, 5)]), (6, 0, [(0, 6)]), (7, 0, [(0, 7)]), (8, 0, [(0, 8)]), (9, 0, [(0, 9)])]
theorem cache0_correct : ∀ x ∈ cache0, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache1 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(10, 0, [(0, 10)]), (11, 0, [(0, 11)]), (12, 0, [(0, 12)]), (13, 0, [(0, 13)]), (14, 0, [(0, 14)]), (15, 0, [(0, 15)]), (16, 0, [(0, 16)]), (17, 0, [(0, 17)]), (18, 0, [(0, 18)]), (19, 0, [(0, 19)])]
theorem cache1_correct : ∀ x ∈ cache1, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache2 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(20, 0, [(0, 20)]), (21, 0, [(0, 21)]), (22, 0, [(0, 22)]), (23, 0, [(0, 23)]), (24, 0, [(0, 24)]), (25, 0, [(0, 25)]), (26, 0, [(0, 26)]), (27, 0, [(0, 27)]), (28, 0, [(0, 28)]), (29, 0, [(0, 29)])]
theorem cache2_correct : ∀ x ∈ cache2, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache3 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(30, 0, [(0, 30)]), (31, 0, [(0, 31)]), (32, 0, [(0, 32)]), (33, 0, [(0, 33)]), (34, 0, [(0, 34)]), (35, 0, [(0, 35)]), (36, 0, [(0, 36)]), (37, 0, [(0, 37)]), (38, 0, [(0, 38)]), (39, 0, [(0, 39)])]
theorem cache3_correct : ∀ x ∈ cache3, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache4 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(40, 0, [(0, 40)]), (41, 0, [(0, 41)]), (42, 0, [(0, 42)]), (43, 0, [(0, 43)]), (44, 0, [(0, 44)]), (45, 0, [(0, 45)]), (46, 0, [(0, 46)]), (47, 0, [(0, 47)]), (48, 0, [(0, 48)]), (49, 0, [(0, 49)])]
theorem cache4_correct : ∀ x ∈ cache4, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache5 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(50, 0, [(0, 50)]), (51, 0, [(0, 51)]), (52, 0, [(0, 52)]), (53, 0, [(0, 53)]), (54, 0, [(0, 54)]), (55, 0, [(0, 55)]), (56, 0, [(0, 56)]), (57, 0, [(0, 57)]), (58, 0, [(0, 58)]), (59, 0, [(0, 59)])]
theorem cache5_correct : ∀ x ∈ cache5, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache6 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(60, 0, [(0, 60)]), (61, 0, [(0, 61)]), (62, 0, [(0, 62)]), (63, 0, [(0, 63)]), (524288, 0, [(0, 0)]), (524289, 0, [(0, 1)]), (524290, 0, [(0, 2)]), (524291, 0, [(0, 3)]), (524292, 0, [(0, 4)]), (524293, 0, [(0, 5)])]
theorem cache6_correct : ∀ x ∈ cache6, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache7 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(524294, 0, [(0, 6)]), (524295, 0, [(0, 7)]), (524296, 0, [(0, 8)]), (524297, 0, [(0, 9)]), (524298, 0, [(0, 10)]), (524299, 0, [(0, 11)]), (524300, 0, [(0, 12)]), (524301, 0, [(0, 13)]), (524302, 0, [(0, 14)]), (524303, 0, [(0, 15)])]
theorem cache7_correct : ∀ x ∈ cache7, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache8 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(524304, 0, [(0, 16)]), (524305, 0, [(0, 17)]), (524306, 0, [(0, 18)]), (524307, 0, [(0, 19)]), (524308, 0, [(0, 20)]), (524309, 0, [(0, 21)]), (524310, 0, [(0, 22)]), (524311, 0, [(0, 23)]), (524312, 0, [(0, 24)]), (524313, 0, [(0, 25)])]
theorem cache8_correct : ∀ x ∈ cache8, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache9 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(524314, 0, [(0, 26)]), (524315, 0, [(0, 27)]), (524316, 0, [(0, 28)]), (524317, 0, [(0, 29)]), (524318, 0, [(0, 30)]), (524319, 0, [(0, 31)]), (528384, 0, [(0, 524288), (0, 528384)]), (528385, 0, [(0, 524289), (0, 528385)]), (528386, 0, [(0, 524290), (0, 528386)]), (528387, 0, [(0, 524291), (0, 528387)])]
theorem cache9_correct : ∀ x ∈ cache9, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache10 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(528388, 0, [(0, 524292), (0, 528388)]), (528389, 0, [(0, 524293), (0, 528389)]), (528390, 0, [(0, 524294), (0, 528390)]), (528391, 0, [(0, 524295), (0, 528391)]), (528392, 0, [(0, 524296), (0, 528392)]), (528393, 0, [(0, 524297), (0, 528393)]), (528394, 0, [(0, 524298), (0, 528394)]), (528395, 0, [(0, 524299), (0, 528395)]), (528396, 0, [(0, 524300), (0, 528396)]), (528397, 0, [(0, 524301), (0, 528397)])]
theorem cache10_correct : ∀ x ∈ cache10, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache11 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(528398, 0, [(0, 524302), (0, 528398)]), (528399, 0, [(0, 524303), (0, 528399)]), (528400, 0, [(0, 524304), (0, 528400)]), (528401, 0, [(0, 524305), (0, 528401)]), (528402, 0, [(0, 524306), (0, 528402)]), (528403, 0, [(0, 524307), (0, 528403)]), (528404, 0, [(0, 524308), (0, 528404)]), (528405, 0, [(0, 524309), (0, 528405)]), (528406, 0, [(0, 524310), (0, 528406)]), (528407, 0, [(0, 524311), (0, 528407)])]
theorem cache11_correct : ∀ x ∈ cache11, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache12 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(528408, 0, [(0, 524312), (0, 528408)]), (528409, 0, [(0, 524313), (0, 528409)]), (528410, 0, [(0, 524314), (0, 528410)]), (528411, 0, [(0, 524315), (0, 528411)]), (528412, 0, [(0, 524316), (0, 528412)]), (528413, 0, [(0, 524317), (0, 528413)]), (528414, 0, [(0, 524318), (0, 528414)]), (528415, 0, [(0, 524319), (0, 528415)]), (786464, 0, [(0, 32)]), (786465, 0, [(0, 33)])]
theorem cache12_correct : ∀ x ∈ cache12, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache13 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(786466, 0, [(0, 34)]), (786467, 0, [(0, 35)]), (786468, 0, [(0, 36)]), (786469, 0, [(0, 37)]), (786470, 0, [(0, 38)]), (786471, 0, [(0, 39)]), (786472, 0, [(0, 40)]), (786473, 0, [(0, 41)]), (786474, 0, [(0, 42)]), (786475, 0, [(0, 43)])]
theorem cache13_correct : ∀ x ∈ cache13, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache14 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(786476, 0, [(0, 44)]), (786477, 0, [(0, 45)]), (786478, 0, [(0, 46)]), (786479, 0, [(0, 47)]), (790528, 64, [(0, 524288), (64, 528384)]), (790529, 64, [(0, 524289), (64, 528385)]), (790530, 64, [(0, 524290), (64, 528386)]), (790531, 64, [(0, 524291), (64, 528387)]), (790532, 64, [(0, 524292), (64, 528388)]), (790533, 64, [(0, 524293), (64, 528389)])]
theorem cache14_correct : ∀ x ∈ cache14, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache15 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(790534, 64, [(0, 524294), (64, 528390)]), (790535, 64, [(0, 524295), (64, 528391)]), (790536, 64, [(0, 524296), (64, 528392)]), (790537, 64, [(0, 524297), (64, 528393)]), (790538, 64, [(0, 524298), (64, 528394)]), (790539, 64, [(0, 524299), (64, 528395)]), (790540, 64, [(0, 524300), (64, 528396)]), (790541, 64, [(0, 524301), (64, 528397)]), (790542, 64, [(0, 524302), (64, 528398)]), (790543, 64, [(0, 524303), (64, 528399)])]
theorem cache15_correct : ∀ x ∈ cache15, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache16 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(792608, 64, [(0, 786464), (64, 790528), (64, 792608)]), (792609, 64, [(0, 786465), (64, 790529), (64, 792609)]), (792610, 64, [(0, 786466), (64, 790530), (64, 792610)]), (792611, 64, [(0, 786467), (64, 790531), (64, 792611)]), (792612, 64, [(0, 786468), (64, 790532), (64, 792612)]), (792613, 64, [(0, 786469), (64, 790533), (64, 792613)]), (792614, 64, [(0, 786470), (64, 790534), (64, 792614)]), (792615, 64, [(0, 786471), (64, 790535), (64, 792615)]), (792616, 64, [(0, 786472), (64, 790536), (64, 792616)]), (792617, 64, [(0, 786473), (64, 790537), (64, 792617)])]
theorem cache16_correct : ∀ x ∈ cache16, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache17 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(792618, 64, [(0, 786474), (64, 790538), (64, 792618)]), (792619, 64, [(0, 786475), (64, 790539), (64, 792619)]), (792620, 64, [(0, 786476), (64, 790540), (64, 792620)]), (792621, 64, [(0, 786477), (64, 790541), (64, 792621)]), (792622, 64, [(0, 786478), (64, 790542), (64, 792622)]), (792623, 64, [(0, 786479), (64, 790543), (64, 792623)]), (917552, 0, [(0, 48)]), (917553, 0, [(0, 49)]), (917554, 0, [(0, 50)]), (917555, 0, [(0, 51)])]
theorem cache17_correct : ∀ x ∈ cache17, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache18 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(917556, 0, [(0, 52)]), (917557, 0, [(0, 53)]), (917558, 0, [(0, 54)]), (917559, 0, [(0, 55)]), (921616, 64, [(0, 524304), (64, 528400)]), (921617, 64, [(0, 524305), (64, 528401)]), (921618, 64, [(0, 524306), (64, 528402)]), (921619, 64, [(0, 524307), (64, 528403)]), (921620, 64, [(0, 524308), (64, 528404)]), (921621, 64, [(0, 524309), (64, 528405)])]
theorem cache18_correct : ∀ x ∈ cache18, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache19 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(921622, 64, [(0, 524310), (64, 528406)]), (921623, 64, [(0, 524311), (64, 528407)]), (923680, 96, [(0, 786464), (64, 790528), (96, 792608)]), (923681, 96, [(0, 786465), (64, 790529), (96, 792609)]), (923682, 96, [(0, 786466), (64, 790530), (96, 792610)]), (923683, 96, [(0, 786467), (64, 790531), (96, 792611)]), (923684, 96, [(0, 786468), (64, 790532), (96, 792612)]), (923685, 96, [(0, 786469), (64, 790533), (96, 792613)]), (923686, 96, [(0, 786470), (64, 790534), (96, 792614)]), (923687, 96, [(0, 786471), (64, 790535), (96, 792615)])]
theorem cache19_correct : ∀ x ∈ cache19, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache20 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(924720, 96, [(0, 917552), (64, 921616), (96, 923680), (96, 924720)]), (924721, 96, [(0, 917553), (64, 921617), (96, 923681), (96, 924721)]), (924722, 96, [(0, 917554), (64, 921618), (96, 923682), (96, 924722)]), (924723, 96, [(0, 917555), (64, 921619), (96, 923683), (96, 924723)]), (924724, 96, [(0, 917556), (64, 921620), (96, 923684), (96, 924724)]), (924725, 96, [(0, 917557), (64, 921621), (96, 923685), (96, 924725)]), (924726, 96, [(0, 917558), (64, 921622), (96, 923686), (96, 924726)]), (924727, 96, [(0, 917559), (64, 921623), (96, 923687), (96, 924727)]), (983096, 0, [(0, 56)]), (983097, 0, [(0, 57)])]
theorem cache20_correct : ∀ x ∈ cache20, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache21 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(983098, 0, [(0, 58)]), (983099, 0, [(0, 59)]), (987160, 64, [(0, 524312), (64, 528408)]), (987161, 64, [(0, 524313), (64, 528409)]), (987162, 64, [(0, 524314), (64, 528410)]), (987163, 64, [(0, 524315), (64, 528411)]), (989224, 96, [(0, 786472), (64, 790536), (96, 792616)]), (989225, 96, [(0, 786473), (64, 790537), (96, 792617)]), (989226, 96, [(0, 786474), (64, 790538), (96, 792618)]), (989227, 96, [(0, 786475), (64, 790539), (96, 792619)])]
theorem cache21_correct : ∀ x ∈ cache21, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache22 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(990256, 112, [(0, 917552), (64, 921616), (96, 923680), (112, 924720)]), (990257, 112, [(0, 917553), (64, 921617), (96, 923681), (112, 924721)]), (990258, 112, [(0, 917554), (64, 921618), (96, 923682), (112, 924722)]), (990259, 112, [(0, 917555), (64, 921619), (96, 923683), (112, 924723)]), (990776, 112, [(0, 983096), (64, 987160), (96, 989224), (112, 990256), (112, 990776)]), (990777, 112, [(0, 983097), (64, 987161), (96, 989225), (112, 990257), (112, 990777)]), (990778, 112, [(0, 983098), (64, 987162), (96, 989226), (112, 990258), (112, 990778)]), (990779, 112, [(0, 983099), (64, 987163), (96, 989227), (112, 990259), (112, 990779)]), (1015868, 0, [(0, 60)]), (1015869, 0, [(0, 61)])]
theorem cache22_correct : ∀ x ∈ cache22, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache23 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(1019932, 64, [(0, 524316), (64, 528412)]), (1019933, 64, [(0, 524317), (64, 528413)]), (1021996, 96, [(0, 786476), (64, 790540), (96, 792620)]), (1021997, 96, [(0, 786477), (64, 790541), (96, 792621)]), (1023028, 112, [(0, 917556), (64, 921620), (96, 923684), (112, 924724)]), (1023029, 112, [(0, 917557), (64, 921621), (96, 923685), (112, 924725)]), (1023544, 120, [(0, 983096), (64, 987160), (96, 989224), (112, 990256), (120, 990776)]), (1023545, 120, [(0, 983097), (64, 987161), (96, 989225), (112, 990257), (120, 990777)]), (1023804, 120, [(0, 1015868), (64, 1019932), (96, 1021996), (112, 1023028), (120, 1023544), (120, 1023804)]), (1023805, 120, [(0, 1015869), (64, 1019933), (96, 1021997), (112, 1023029), (120, 1023545), (120, 1023805)])]
theorem cache23_correct : ∀ x ∈ cache23, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache24 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(1032254, 0, [(0, 62)]), (1036318, 64, [(0, 524318), (64, 528414)]), (1038382, 96, [(0, 786478), (64, 790542), (96, 792622)]), (1039414, 112, [(0, 917558), (64, 921622), (96, 923686), (112, 924726)]), (1039930, 120, [(0, 983098), (64, 987162), (96, 989226), (112, 990258), (120, 990778)]), (1040188, 124, [(0, 1015868), (64, 1019932), (96, 1021996), (112, 1023028), (120, 1023544), (124, 1023804)]), (1040318, 124, [(0, 1032254), (64, 1036318), (96, 1038382), (112, 1039414), (120, 1039930), (124, 1040188), (124, 1040318)]), (1040447, 0, [(0, 63)]), (1044511, 64, [(0, 524319), (64, 528415)]), (1046575, 96, [(0, 786479), (64, 790543), (96, 792623)])]
theorem cache24_correct : ∀ x ∈ cache24, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache25 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(1047607, 112, [(0, 917559), (64, 921623), (96, 923687), (112, 924727)]), (1048123, 120, [(0, 983099), (64, 987163), (96, 989227), (112, 990259), (120, 990779)]), (1048381, 124, [(0, 1015869), (64, 1019933), (96, 1021997), (112, 1023029), (120, 1023545), (124, 1023805)]), (1048510, 126, [(0, 1032254), (64, 1036318), (96, 1038382), (112, 1039414), (120, 1039930), (124, 1040188), (126, 1040318)]), (1048575, 127, [(0, 1040447), (64, 1044511), (96, 1046575), (112, 1047607), (120, 1048123), (124, 1048381), (126, 1048510), (127, 1048575)]), (1048639, 0, [(0, 63)]), (1052703, 64, [(0, 524319), (64, 528415)]), (1054767, 96, [(0, 786479), (64, 790543), (96, 792623)]), (1055799, 112, [(0, 917559), (64, 921623), (96, 923687), (112, 924727)]), (1056315, 120, [(0, 983099), (64, 987163), (96, 989227), (112, 990259), (120, 990779)])]
theorem cache25_correct : ∀ x ∈ cache25, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def cache26 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(1056573, 124, [(0, 1015869), (64, 1019933), (96, 1021997), (112, 1023029), (120, 1023545), (124, 1023805)]), (1056702, 126, [(0, 1032254), (64, 1036318), (96, 1038382), (112, 1039414), (120, 1039930), (124, 1040188), (126, 1040318)]), (1056767, 127, [(0, 1040447), (64, 1044511), (96, 1046575), (112, 1047607), (120, 1048123), (124, 1048381), (126, 1048510), (127, 1048575)])]
theorem cache26_correct : ∀ x ∈ cache26, x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧ x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by decide +kernel

def recordChunks : List (List (ℕ × ℕ × List (ℕ × ℕ))) := [cache0, cache1, cache2, cache3, cache4, cache5, cache6, cache7, cache8, cache9, cache10, cache11, cache12, cache13, cache14, cache15, cache16, cache17, cache18, cache19, cache20, cache21, cache22, cache23, cache24, cache25, cache26]
def allRecords : List (ℕ × ℕ × List (ℕ × ℕ)) := recordChunks.flatten

theorem recordCorrect (x : ℕ × ℕ × List (ℕ × ℕ)) (hx : x ∈ allRecords) :
    x.2.1 = (wm offs (decodeST 2 6 x.1).1 (decodeST 2 6 x.1).2.1 none).val ∧
      x.2.2 = rowOfT orc (decodeST 2 6 x.1) := by

  unfold allRecords at hx
  obtain ⟨chunk,hmem,hx⟩ := List.mem_flatten.mp hx
  simp only [recordChunks, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cache0_correct _ hx
  · exact cache1_correct _ hx
  · exact cache2_correct _ hx
  · exact cache3_correct _ hx
  · exact cache4_correct _ hx
  · exact cache5_correct _ hx
  · exact cache6_correct _ hx
  · exact cache7_correct _ hx
  · exact cache8_correct _ hx
  · exact cache9_correct _ hx
  · exact cache10_correct _ hx
  · exact cache11_correct _ hx
  · exact cache12_correct _ hx
  · exact cache13_correct _ hx
  · exact cache14_correct _ hx
  · exact cache15_correct _ hx
  · exact cache16_correct _ hx
  · exact cache17_correct _ hx
  · exact cache18_correct _ hx
  · exact cache19_correct _ hx
  · exact cache20_correct _ hx
  · exact cache21_correct _ hx
  · exact cache22_correct _ hx
  · exact cache23_correct _ hx
  · exact cache24_correct _ hx
  · exact cache25_correct _ hx
  · exact cache26_correct _ hx

def chooseChunk (k : ℕ) : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  if k < 786466 then
    if k < 60 then
      if k < 30 then
        if k < 10 then
          cache0
        else
          if k < 20 then
            cache1
          else
            cache2
      else
        if k < 40 then
          cache3
        else
          if k < 50 then
            cache4
          else
            cache5
    else
      if k < 524314 then
        if k < 524294 then
          cache6
        else
          if k < 524304 then
            cache7
          else
            cache8
      else
        if k < 528398 then
          if k < 528388 then
            cache9
          else
            cache10
        else
          if k < 528408 then
            cache11
          else
            cache12
  else
    if k < 924720 then
      if k < 792608 then
        if k < 786476 then
          cache13
        else
          if k < 790534 then
            cache14
          else
            cache15
      else
        if k < 917556 then
          if k < 792618 then
            cache16
          else
            cache17
        else
          if k < 921622 then
            cache18
          else
            cache19
    else
      if k < 1019932 then
        if k < 983098 then
          cache20
        else
          if k < 990256 then
            cache21
          else
            cache22
      else
        if k < 1047607 then
          if k < 1032254 then
            cache23
          else
            cache24
        else
          if k < 1056573 then
            cache25
          else
            cache26

theorem chooseChunk_mem (k : ℕ) : chooseChunk k ∈ recordChunks := by
  unfold chooseChunk recordChunks
  split_ifs <;> simp

def fastLookup (k : ℕ) : Option (ℕ × List (ℕ × ℕ)) := (chooseChunk k).lookup k

theorem fastLookup_correct (k : ℕ) (x : ℕ × List (ℕ × ℕ)) (hx : fastLookup k = some x) :
    x.1 = (wm offs (decodeST 2 6 k).1 (decodeST 2 6 k).2.1 none).val ∧
    x.2 = rowOfT orc (decodeST 2 6 k) := by
  have hm : (k, x) ∈ chooseChunk k := by
    obtain ⟨l₁, l₂, he, _⟩ := List.lookup_eq_some_iff.mp hx
    rw [he]
    exact List.mem_append_right _ List.mem_cons_self
  have hall : (k, x) ∈ allRecords := by
    exact List.mem_flatten.mpr ⟨chooseChunk k, chooseChunk_mem k, hm⟩
  exact recordCorrect (k,x) hall

def sourceRecord (k : ℕ) : ℕ × List (ℕ × ℕ) := (fastLookup k).getD (0,[])

theorem sourceRecordCorrect (k : ℕ) (hk : (fastLookup k).isSome = true) :
    (sourceRecord k).1 = (wm offs (decodeST 2 6 k).1 (decodeST 2 6 k).2.1 none).val ∧
      (sourceRecord k).2 = rowOfT orc (decodeST 2 6 k) := by
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hk
  have h := fastLookup_correct k x hx
  unfold sourceRecord
  rw [hx]
  exact h

def cachedTransitions (X : List ℕ) : List (ℕ × ℕ) :=
  ((X.flatMap (fun k => (sourceRecord k).2)).insertionSort
    (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))).eraseDups

theorem cachedTransitions_eq (X : List ℕ) (h : ∀ j ∈ X, (fastLookup j).isSome = true) :
    cachedTransitions X = sortedTransitions orc X := by
  have he : X.flatMap (fun k => (sourceRecord k).2) =
      X.flatMap (fun k => rowOfT orc (decodeST 2 6 k)) := by
    apply List.flatMap_congr
    exact fun k hk => (sourceRecordCorrect k (h k hk)).2
  unfold cachedTransitions sortedTransitions
  rw [he]

def cachedFinals (X : List ℕ) : ℕ := (X.map (fun k => (sourceRecord k).1)).dedup.length

theorem cachedFinals_eq (X : List ℕ) (h : ∀ j ∈ X, (fastLookup j).isSome = true) :
    cachedFinals X = accCnt 2 6 offs X := by
  rw [acc_count_labels]
  unfold cachedFinals finLetters
  congr 2
  exact List.map_congr_left (fun k hk => (sourceRecordCorrect k (h k hk)).1)

theorem chunk_getD_short {α : Type} (d : α) (chunks : List (List α))
    (h : ∀ i, i < chunks.length → (chunks.getD i []).length ≤ 24 ∧
       (i + 1 < chunks.length → (chunks.getD i []).length = 24)) (k : Nat) :
    chunks.flatten.getD k d = ((chunks.getD (k / 24) []).getD (k % 24) d) := by
  induction chunks generalizing k with
  | nil => simp
  | cons a rest ih =>
    have ha : a.length ≤ 24 := (h 0 (by simp)).1
    have hr : ∀ i, i < rest.length → (rest.getD i []).length ≤ 24 ∧
        (i + 1 < rest.length → (rest.getD i []).length = 24) := by
      intro i hi
      simpa using h (i+1) (by simp; omega)
    by_cases hk : k < 24
    · have hd : k / 24 = 0 := Nat.div_eq_of_lt hk
      have hm : k % 24 = k := Nat.mod_eq_of_lt hk
      simp only [List.flatten_cons, hd, hm, List.getD_cons_zero]
      by_cases hr0 : rest = []
      · subst rest; simp
      · have hale : a.length = 24 := (h 0 (by simp)).2 (by simp; cases rest <;> simp_all)
        exact List.getD_append a rest.flatten d k (by omega)
    · have hk' : 24 ≤ k := by omega
      have hd : k / 24 = (k - 24) / 24 + 1 := by omega
      have hm : k % 24 = (k - 24) % 24 := by omega
      simp only [List.flatten_cons, hd, hm, List.getD_cons_succ]
      by_cases hr0 : rest = []
      · subst rest
        simp only [List.flatten_nil, List.append_nil, List.getD_nil]
        exact List.getD_eq_default a d (by omega)
      · have hale : a.length = 24 := (h 0 (by simp)).2 (by simp; cases rest <;> simp_all)
        rw [List.getD_append_right a rest.flatten d k (by omega), hale]
        exact ih hr (k - 24)

def chunkAt {α : Type} (chunks : List (List α)) (k : ℕ) (d : α) : α :=
  (chunks.getD (k / 24) []).getD (k % 24) d

def stateAt (k : ℕ) : List ℕ := chunkAt XsChunks k []
set_option maxHeartbeats 3000000 in
theorem Xs_chunkBound : ∀ i, i < XsChunks.length →
    (XsChunks.getD i []).length ≤ 24 ∧
      (i+1 < XsChunks.length → (XsChunks.getD i []).length = 24) := by decide +kernel
theorem stateAt_eq (k : ℕ) : stateAt k = Xs.getD k [] :=
  (chunk_getD_short [] XsChunks Xs_chunkBound k).symm

def edgeAt (k : ℕ) : List (ℕ × ℕ) := chunkAt sparseRowsChunks k []
set_option maxHeartbeats 3000000 in
theorem sparseRows_chunkBound : ∀ i, i < sparseRowsChunks.length →
    (sparseRowsChunks.getD i []).length ≤ 24 ∧
      (i+1 < sparseRowsChunks.length → (sparseRowsChunks.getD i []).length = 24) := by decide +kernel
theorem edgeAt_eq (k : ℕ) : edgeAt k = sparseRows.getD k [] :=
  (chunk_getD_short [] sparseRowsChunks sparseRows_chunkBound k).symm

def acceptAt (k : ℕ) : ℕ := chunkAt acChunks k 0
set_option maxHeartbeats 3000000 in
theorem ac_chunkBound : ∀ i, i < acChunks.length →
    (acChunks.getD i []).length ≤ 24 ∧
      (i+1 < acChunks.length → (acChunks.getD i []).length = 24) := by decide +kernel
theorem acceptAt_eq (k : ℕ) : acceptAt k = ac.getD k 0 :=
  (chunk_getD_short 0 acChunks ac_chunkBound k).symm

def sparseLabelsAt (r : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  r.flatMap (fun e => (stateAt e.2).map (fun j => (e.1,j)))
theorem sparseLabelsAt_eq (r : List (ℕ × ℕ)) : sparseLabelsAt r = sparseLabels Xs r := by
  simp only [sparseLabelsAt, sparseLabels, stateAt_eq]

def cc : ℕ → ℤ := fun j => ([1, -7, 21, -35, 35, -21, 7, -1] : List ℤ).getD j 0
def cr : ℕ → ℤ := fun j => cc (7 - j)
def pp : ℕ → ℚ := fun j => ([0, 8, -42, 106, -119, 10, 108, -123, 58, 36, -68, 33, -10, -2, 10, -3, -1] : List ℚ).getD j 0
set_option maxRecDepth 12000 in
theorem hsparseCount : sparseRows.length = 1741 := by decide +kernel
set_option maxRecDepth 12000 in
theorem hXsCount : Xs.length = 1741 := by decide +kernel
theorem bucketSound {P : ℕ → Prop} [DecidablePred P] (lo len : ℕ)
    (h : (List.range len).all (fun j => decide (P (lo + j))) = true) :
    ∀ k, lo ≤ k → k < lo + len → P k := by
  intro k hlo hhi
  have hm : k - lo ∈ List.range len := by simp; omega
  have hcheck := (List.all_eq_true.mp h) (k - lo) hm
  simpa [Nat.add_sub_of_le hlo] using hcheck

theorem hNK : NX.length = Xs.length := by
  unfold NX denseTable
  rw [List.length_map, hsparseCount, hXsCount]
def hDestBoundsPred (k : ℕ) : Prop := ∀ e ∈ edgeAt k, e.2 < 1741
instance (k : ℕ) : Decidable (hDestBoundsPred k) := by unfold hDestBoundsPred; infer_instance
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 12000 in
theorem hDestBounds_bounded : ∀ k < 1741, hDestBoundsPred k := by
  have bucket_0 : ∀ k, 0 ≤ k → k < 64 → hDestBoundsPred k :=
    bucketSound 0 64 (by decide +kernel)
  have bucket_64 : ∀ k, 64 ≤ k → k < 128 → hDestBoundsPred k :=
    bucketSound 64 64 (by decide +kernel)
  have bucket_128 : ∀ k, 128 ≤ k → k < 192 → hDestBoundsPred k :=
    bucketSound 128 64 (by decide +kernel)
  have bound_64_192 : ∀ k, 64 ≤ k → k < 192 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 128
    · exact bucket_64 k hlo hk
    · exact bucket_128 k (by omega) hhi
  have bound_0_192 : ∀ k, 0 ≤ k → k < 192 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 64
    · exact bucket_0 k hlo hk
    · exact bound_64_192 k (by omega) hhi
  have bucket_192 : ∀ k, 192 ≤ k → k < 256 → hDestBoundsPred k :=
    bucketSound 192 64 (by decide +kernel)
  have bucket_256 : ∀ k, 256 ≤ k → k < 320 → hDestBoundsPred k :=
    bucketSound 256 64 (by decide +kernel)
  have bucket_320 : ∀ k, 320 ≤ k → k < 384 → hDestBoundsPred k :=
    bucketSound 320 64 (by decide +kernel)
  have bound_256_384 : ∀ k, 256 ≤ k → k < 384 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 320
    · exact bucket_256 k hlo hk
    · exact bucket_320 k (by omega) hhi
  have bound_192_384 : ∀ k, 192 ≤ k → k < 384 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 256
    · exact bucket_192 k hlo hk
    · exact bound_256_384 k (by omega) hhi
  have bound_0_384 : ∀ k, 0 ≤ k → k < 384 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 192
    · exact bound_0_192 k hlo hk
    · exact bound_192_384 k (by omega) hhi
  have bucket_384 : ∀ k, 384 ≤ k → k < 448 → hDestBoundsPred k :=
    bucketSound 384 64 (by decide +kernel)
  have bucket_448 : ∀ k, 448 ≤ k → k < 512 → hDestBoundsPred k :=
    bucketSound 448 64 (by decide +kernel)
  have bucket_512 : ∀ k, 512 ≤ k → k < 576 → hDestBoundsPred k :=
    bucketSound 512 64 (by decide +kernel)
  have bound_448_576 : ∀ k, 448 ≤ k → k < 576 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 512
    · exact bucket_448 k hlo hk
    · exact bucket_512 k (by omega) hhi
  have bound_384_576 : ∀ k, 384 ≤ k → k < 576 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 448
    · exact bucket_384 k hlo hk
    · exact bound_448_576 k (by omega) hhi
  have bucket_576 : ∀ k, 576 ≤ k → k < 640 → hDestBoundsPred k :=
    bucketSound 576 64 (by decide +kernel)
  have bucket_640 : ∀ k, 640 ≤ k → k < 704 → hDestBoundsPred k :=
    bucketSound 640 64 (by decide +kernel)
  have bound_576_704 : ∀ k, 576 ≤ k → k < 704 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 640
    · exact bucket_576 k hlo hk
    · exact bucket_640 k (by omega) hhi
  have bucket_704 : ∀ k, 704 ≤ k → k < 768 → hDestBoundsPred k :=
    bucketSound 704 64 (by decide +kernel)
  have bucket_768 : ∀ k, 768 ≤ k → k < 832 → hDestBoundsPred k :=
    bucketSound 768 64 (by decide +kernel)
  have bound_704_832 : ∀ k, 704 ≤ k → k < 832 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 768
    · exact bucket_704 k hlo hk
    · exact bucket_768 k (by omega) hhi
  have bound_576_832 : ∀ k, 576 ≤ k → k < 832 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 704
    · exact bound_576_704 k hlo hk
    · exact bound_704_832 k (by omega) hhi
  have bound_384_832 : ∀ k, 384 ≤ k → k < 832 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 576
    · exact bound_384_576 k hlo hk
    · exact bound_576_832 k (by omega) hhi
  have bound_0_832 : ∀ k, 0 ≤ k → k < 832 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 384
    · exact bound_0_384 k hlo hk
    · exact bound_384_832 k (by omega) hhi
  have bucket_832 : ∀ k, 832 ≤ k → k < 896 → hDestBoundsPred k :=
    bucketSound 832 64 (by decide +kernel)
  have bucket_896 : ∀ k, 896 ≤ k → k < 960 → hDestBoundsPred k :=
    bucketSound 896 64 (by decide +kernel)
  have bucket_960 : ∀ k, 960 ≤ k → k < 1024 → hDestBoundsPred k :=
    bucketSound 960 64 (by decide +kernel)
  have bound_896_1024 : ∀ k, 896 ≤ k → k < 1024 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 960
    · exact bucket_896 k hlo hk
    · exact bucket_960 k (by omega) hhi
  have bound_832_1024 : ∀ k, 832 ≤ k → k < 1024 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 896
    · exact bucket_832 k hlo hk
    · exact bound_896_1024 k (by omega) hhi
  have bucket_1024 : ∀ k, 1024 ≤ k → k < 1088 → hDestBoundsPred k :=
    bucketSound 1024 64 (by decide +kernel)
  have bucket_1088 : ∀ k, 1088 ≤ k → k < 1152 → hDestBoundsPred k :=
    bucketSound 1088 64 (by decide +kernel)
  have bound_1024_1152 : ∀ k, 1024 ≤ k → k < 1152 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1088
    · exact bucket_1024 k hlo hk
    · exact bucket_1088 k (by omega) hhi
  have bucket_1152 : ∀ k, 1152 ≤ k → k < 1216 → hDestBoundsPred k :=
    bucketSound 1152 64 (by decide +kernel)
  have bucket_1216 : ∀ k, 1216 ≤ k → k < 1280 → hDestBoundsPred k :=
    bucketSound 1216 64 (by decide +kernel)
  have bound_1152_1280 : ∀ k, 1152 ≤ k → k < 1280 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1216
    · exact bucket_1152 k hlo hk
    · exact bucket_1216 k (by omega) hhi
  have bound_1024_1280 : ∀ k, 1024 ≤ k → k < 1280 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1152
    · exact bound_1024_1152 k hlo hk
    · exact bound_1152_1280 k (by omega) hhi
  have bound_832_1280 : ∀ k, 832 ≤ k → k < 1280 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1024
    · exact bound_832_1024 k hlo hk
    · exact bound_1024_1280 k (by omega) hhi
  have bucket_1280 : ∀ k, 1280 ≤ k → k < 1344 → hDestBoundsPred k :=
    bucketSound 1280 64 (by decide +kernel)
  have bucket_1344 : ∀ k, 1344 ≤ k → k < 1408 → hDestBoundsPred k :=
    bucketSound 1344 64 (by decide +kernel)
  have bucket_1408 : ∀ k, 1408 ≤ k → k < 1472 → hDestBoundsPred k :=
    bucketSound 1408 64 (by decide +kernel)
  have bound_1344_1472 : ∀ k, 1344 ≤ k → k < 1472 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1408
    · exact bucket_1344 k hlo hk
    · exact bucket_1408 k (by omega) hhi
  have bound_1280_1472 : ∀ k, 1280 ≤ k → k < 1472 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1344
    · exact bucket_1280 k hlo hk
    · exact bound_1344_1472 k (by omega) hhi
  have bucket_1472 : ∀ k, 1472 ≤ k → k < 1536 → hDestBoundsPred k :=
    bucketSound 1472 64 (by decide +kernel)
  have bucket_1536 : ∀ k, 1536 ≤ k → k < 1600 → hDestBoundsPred k :=
    bucketSound 1536 64 (by decide +kernel)
  have bound_1472_1600 : ∀ k, 1472 ≤ k → k < 1600 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1536
    · exact bucket_1472 k hlo hk
    · exact bucket_1536 k (by omega) hhi
  have bucket_1600 : ∀ k, 1600 ≤ k → k < 1664 → hDestBoundsPred k :=
    bucketSound 1600 64 (by decide +kernel)
  have bucket_1664 : ∀ k, 1664 ≤ k → k < 1728 → hDestBoundsPred k :=
    bucketSound 1664 64 (by decide +kernel)
  have bucket_1728 : ∀ k, 1728 ≤ k → k < 1741 → hDestBoundsPred k :=
    bucketSound 1728 13 (by decide +kernel)
  have bound_1664_1741 : ∀ k, 1664 ≤ k → k < 1741 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1728
    · exact bucket_1664 k hlo hk
    · exact bucket_1728 k (by omega) hhi
  have bound_1600_1741 : ∀ k, 1600 ≤ k → k < 1741 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1664
    · exact bucket_1600 k hlo hk
    · exact bound_1664_1741 k (by omega) hhi
  have bound_1472_1741 : ∀ k, 1472 ≤ k → k < 1741 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1600
    · exact bound_1472_1600 k hlo hk
    · exact bound_1600_1741 k (by omega) hhi
  have bound_1280_1741 : ∀ k, 1280 ≤ k → k < 1741 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1472
    · exact bound_1280_1472 k hlo hk
    · exact bound_1472_1741 k (by omega) hhi
  have bound_832_1741 : ∀ k, 832 ≤ k → k < 1741 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1280
    · exact bound_832_1280 k hlo hk
    · exact bound_1280_1741 k (by omega) hhi
  have bound_0_1741 : ∀ k, 0 ≤ k → k < 1741 → hDestBoundsPred k := by
    intro k hlo hhi
    by_cases hk : k < 832
    · exact bound_0_832 k hlo hk
    · exact bound_832_1741 k (by omega) hhi
  intro k hk
  exact bound_0_1741 k (Nat.zero_le _) hk
theorem hDestBounds : ∀ k < Xs.length, ∀ e ∈ sparseRows.getD k [], e.2 < 1741 := by
  intro k hk
  simpa only [hDestBoundsPred, stateAt_eq, edgeAt_eq, acceptAt_eq, sparseLabelsAt_eq] using hDestBounds_bounded k (by rw [← hXsCount]; exact hk)
theorem hrowK : ∀ k < Xs.length, (NX.getD k []).length = 128 ∧ ∀ j ∈ NX.getD k [], j < Xs.length := by
  intro k hk
  have hs : k < sparseRows.length := by rwa [hsparseCount, ← hXsCount]
  rw [hXsCount]
  exact denseTable_row_bound (m := 128) (dead := 1740) hs (by decide) (hDestBounds k hk)
def hvKPred (k : ℕ) : Prop := ∀ j ∈ stateAt k, j < (2 ^ (6 + 1) + 1) * 2 ^ (6 + 1) * 2 ^ 6
instance (k : ℕ) : Decidable (hvKPred k) := by unfold hvKPred; infer_instance
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 12000 in
theorem hvK_bounded : ∀ k < 1741, hvKPred k := by
  have bucket_0 : ∀ k, 0 ≤ k → k < 48 → hvKPred k :=
    bucketSound 0 48 (by decide +kernel)
  have bucket_48 : ∀ k, 48 ≤ k → k < 96 → hvKPred k :=
    bucketSound 48 48 (by decide +kernel)
  have bound_0_96 : ∀ k, 0 ≤ k → k < 96 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 48
    · exact bucket_0 k hlo hk
    · exact bucket_48 k (by omega) hhi
  have bucket_96 : ∀ k, 96 ≤ k → k < 144 → hvKPred k :=
    bucketSound 96 48 (by decide +kernel)
  have bucket_144 : ∀ k, 144 ≤ k → k < 192 → hvKPred k :=
    bucketSound 144 48 (by decide +kernel)
  have bound_96_192 : ∀ k, 96 ≤ k → k < 192 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 144
    · exact bucket_96 k hlo hk
    · exact bucket_144 k (by omega) hhi
  have bound_0_192 : ∀ k, 0 ≤ k → k < 192 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 96
    · exact bound_0_96 k hlo hk
    · exact bound_96_192 k (by omega) hhi
  have bucket_192 : ∀ k, 192 ≤ k → k < 240 → hvKPred k :=
    bucketSound 192 48 (by decide +kernel)
  have bucket_240 : ∀ k, 240 ≤ k → k < 288 → hvKPred k :=
    bucketSound 240 48 (by decide +kernel)
  have bound_192_288 : ∀ k, 192 ≤ k → k < 288 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 240
    · exact bucket_192 k hlo hk
    · exact bucket_240 k (by omega) hhi
  have bucket_288 : ∀ k, 288 ≤ k → k < 336 → hvKPred k :=
    bucketSound 288 48 (by decide +kernel)
  have bucket_336 : ∀ k, 336 ≤ k → k < 384 → hvKPred k :=
    bucketSound 336 48 (by decide +kernel)
  have bucket_384 : ∀ k, 384 ≤ k → k < 432 → hvKPred k :=
    bucketSound 384 48 (by decide +kernel)
  have bound_336_432 : ∀ k, 336 ≤ k → k < 432 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 384
    · exact bucket_336 k hlo hk
    · exact bucket_384 k (by omega) hhi
  have bound_288_432 : ∀ k, 288 ≤ k → k < 432 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 336
    · exact bucket_288 k hlo hk
    · exact bound_336_432 k (by omega) hhi
  have bound_192_432 : ∀ k, 192 ≤ k → k < 432 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 288
    · exact bound_192_288 k hlo hk
    · exact bound_288_432 k (by omega) hhi
  have bound_0_432 : ∀ k, 0 ≤ k → k < 432 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 192
    · exact bound_0_192 k hlo hk
    · exact bound_192_432 k (by omega) hhi
  have bucket_432 : ∀ k, 432 ≤ k → k < 480 → hvKPred k :=
    bucketSound 432 48 (by decide +kernel)
  have bucket_480 : ∀ k, 480 ≤ k → k < 528 → hvKPred k :=
    bucketSound 480 48 (by decide +kernel)
  have bound_432_528 : ∀ k, 432 ≤ k → k < 528 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 480
    · exact bucket_432 k hlo hk
    · exact bucket_480 k (by omega) hhi
  have bucket_528 : ∀ k, 528 ≤ k → k < 576 → hvKPred k :=
    bucketSound 528 48 (by decide +kernel)
  have bucket_576 : ∀ k, 576 ≤ k → k < 624 → hvKPred k :=
    bucketSound 576 48 (by decide +kernel)
  have bound_528_624 : ∀ k, 528 ≤ k → k < 624 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 576
    · exact bucket_528 k hlo hk
    · exact bucket_576 k (by omega) hhi
  have bound_432_624 : ∀ k, 432 ≤ k → k < 624 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 528
    · exact bound_432_528 k hlo hk
    · exact bound_528_624 k (by omega) hhi
  have bucket_624 : ∀ k, 624 ≤ k → k < 672 → hvKPred k :=
    bucketSound 624 48 (by decide +kernel)
  have bucket_672 : ∀ k, 672 ≤ k → k < 720 → hvKPred k :=
    bucketSound 672 48 (by decide +kernel)
  have bound_624_720 : ∀ k, 624 ≤ k → k < 720 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 672
    · exact bucket_624 k hlo hk
    · exact bucket_672 k (by omega) hhi
  have bucket_720 : ∀ k, 720 ≤ k → k < 768 → hvKPred k :=
    bucketSound 720 48 (by decide +kernel)
  have bucket_768 : ∀ k, 768 ≤ k → k < 816 → hvKPred k :=
    bucketSound 768 48 (by decide +kernel)
  have bucket_816 : ∀ k, 816 ≤ k → k < 864 → hvKPred k :=
    bucketSound 816 48 (by decide +kernel)
  have bound_768_864 : ∀ k, 768 ≤ k → k < 864 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 816
    · exact bucket_768 k hlo hk
    · exact bucket_816 k (by omega) hhi
  have bound_720_864 : ∀ k, 720 ≤ k → k < 864 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 768
    · exact bucket_720 k hlo hk
    · exact bound_768_864 k (by omega) hhi
  have bound_624_864 : ∀ k, 624 ≤ k → k < 864 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 720
    · exact bound_624_720 k hlo hk
    · exact bound_720_864 k (by omega) hhi
  have bound_432_864 : ∀ k, 432 ≤ k → k < 864 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 624
    · exact bound_432_624 k hlo hk
    · exact bound_624_864 k (by omega) hhi
  have bound_0_864 : ∀ k, 0 ≤ k → k < 864 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 432
    · exact bound_0_432 k hlo hk
    · exact bound_432_864 k (by omega) hhi
  have bucket_864 : ∀ k, 864 ≤ k → k < 912 → hvKPred k :=
    bucketSound 864 48 (by decide +kernel)
  have bucket_912 : ∀ k, 912 ≤ k → k < 960 → hvKPred k :=
    bucketSound 912 48 (by decide +kernel)
  have bound_864_960 : ∀ k, 864 ≤ k → k < 960 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 912
    · exact bucket_864 k hlo hk
    · exact bucket_912 k (by omega) hhi
  have bucket_960 : ∀ k, 960 ≤ k → k < 1008 → hvKPred k :=
    bucketSound 960 48 (by decide +kernel)
  have bucket_1008 : ∀ k, 1008 ≤ k → k < 1056 → hvKPred k :=
    bucketSound 1008 48 (by decide +kernel)
  have bound_960_1056 : ∀ k, 960 ≤ k → k < 1056 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 1008
    · exact bucket_960 k hlo hk
    · exact bucket_1008 k (by omega) hhi
  have bound_864_1056 : ∀ k, 864 ≤ k → k < 1056 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 960
    · exact bound_864_960 k hlo hk
    · exact bound_960_1056 k (by omega) hhi
  have bucket_1056 : ∀ k, 1056 ≤ k → k < 1104 → hvKPred k :=
    bucketSound 1056 48 (by decide +kernel)
  have bucket_1104 : ∀ k, 1104 ≤ k → k < 1152 → hvKPred k :=
    bucketSound 1104 48 (by decide +kernel)
  have bound_1056_1152 : ∀ k, 1056 ≤ k → k < 1152 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 1104
    · exact bucket_1056 k hlo hk
    · exact bucket_1104 k (by omega) hhi
  have bucket_1152 : ∀ k, 1152 ≤ k → k < 1200 → hvKPred k :=
    bucketSound 1152 48 (by decide +kernel)
  have bucket_1200 : ∀ k, 1200 ≤ k → k < 1248 → hvKPred k :=
    bucketSound 1200 48 (by decide +kernel)
  have bucket_1248 : ∀ k, 1248 ≤ k → k < 1296 → hvKPred k :=
    bucketSound 1248 48 (by decide +kernel)
  have bound_1200_1296 : ∀ k, 1200 ≤ k → k < 1296 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 1248
    · exact bucket_1200 k hlo hk
    · exact bucket_1248 k (by omega) hhi
  have bound_1152_1296 : ∀ k, 1152 ≤ k → k < 1296 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 1200
    · exact bucket_1152 k hlo hk
    · exact bound_1200_1296 k (by omega) hhi
  have bound_1056_1296 : ∀ k, 1056 ≤ k → k < 1296 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 1152
    · exact bound_1056_1152 k hlo hk
    · exact bound_1152_1296 k (by omega) hhi
  have bound_864_1296 : ∀ k, 864 ≤ k → k < 1296 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 1056
    · exact bound_864_1056 k hlo hk
    · exact bound_1056_1296 k (by omega) hhi
  have bucket_1296 : ∀ k, 1296 ≤ k → k < 1344 → hvKPred k :=
    bucketSound 1296 48 (by decide +kernel)
  have bucket_1344 : ∀ k, 1344 ≤ k → k < 1392 → hvKPred k :=
    bucketSound 1344 48 (by decide +kernel)
  have bound_1296_1392 : ∀ k, 1296 ≤ k → k < 1392 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 1344
    · exact bucket_1296 k hlo hk
    · exact bucket_1344 k (by omega) hhi
  have bucket_1392 : ∀ k, 1392 ≤ k → k < 1440 → hvKPred k :=
    bucketSound 1392 48 (by decide +kernel)
  have bucket_1440 : ∀ k, 1440 ≤ k → k < 1488 → hvKPred k :=
    bucketSound 1440 48 (by decide +kernel)
  have bound_1392_1488 : ∀ k, 1392 ≤ k → k < 1488 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 1440
    · exact bucket_1392 k hlo hk
    · exact bucket_1440 k (by omega) hhi
  have bound_1296_1488 : ∀ k, 1296 ≤ k → k < 1488 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 1392
    · exact bound_1296_1392 k hlo hk
    · exact bound_1392_1488 k (by omega) hhi
  have bucket_1488 : ∀ k, 1488 ≤ k → k < 1536 → hvKPred k :=
    bucketSound 1488 48 (by decide +kernel)
  have bucket_1536 : ∀ k, 1536 ≤ k → k < 1584 → hvKPred k :=
    bucketSound 1536 48 (by decide +kernel)
  have bound_1488_1584 : ∀ k, 1488 ≤ k → k < 1584 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 1536
    · exact bucket_1488 k hlo hk
    · exact bucket_1536 k (by omega) hhi
  have bucket_1584 : ∀ k, 1584 ≤ k → k < 1632 → hvKPred k :=
    bucketSound 1584 48 (by decide +kernel)
  have bucket_1632 : ∀ k, 1632 ≤ k → k < 1680 → hvKPred k :=
    bucketSound 1632 48 (by decide +kernel)
  have bucket_1680 : ∀ k, 1680 ≤ k → k < 1728 → hvKPred k :=
    bucketSound 1680 48 (by decide +kernel)
  have bucket_1728 : ∀ k, 1728 ≤ k → k < 1741 → hvKPred k :=
    bucketSound 1728 13 (by decide +kernel)
  have bound_1680_1741 : ∀ k, 1680 ≤ k → k < 1741 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 1728
    · exact bucket_1680 k hlo hk
    · exact bucket_1728 k (by omega) hhi
  have bound_1632_1741 : ∀ k, 1632 ≤ k → k < 1741 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 1680
    · exact bucket_1632 k hlo hk
    · exact bound_1680_1741 k (by omega) hhi
  have bound_1584_1741 : ∀ k, 1584 ≤ k → k < 1741 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 1632
    · exact bucket_1584 k hlo hk
    · exact bound_1632_1741 k (by omega) hhi
  have bound_1488_1741 : ∀ k, 1488 ≤ k → k < 1741 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 1584
    · exact bound_1488_1584 k hlo hk
    · exact bound_1584_1741 k (by omega) hhi
  have bound_1296_1741 : ∀ k, 1296 ≤ k → k < 1741 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 1488
    · exact bound_1296_1488 k hlo hk
    · exact bound_1488_1741 k (by omega) hhi
  have bound_864_1741 : ∀ k, 864 ≤ k → k < 1741 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 1296
    · exact bound_864_1296 k hlo hk
    · exact bound_1296_1741 k (by omega) hhi
  have bound_0_1741 : ∀ k, 0 ≤ k → k < 1741 → hvKPred k := by
    intro k hlo hhi
    by_cases hk : k < 864
    · exact bound_0_864 k hlo hk
    · exact bound_864_1741 k (by omega) hhi
  intro k hk
  exact bound_0_1741 k (Nat.zero_le _) hk
theorem hvK : ∀ k < Xs.length, ∀ j ∈ Xs.getD k [], j < (2 ^ (6 + 1) + 1) * 2 ^ (6 + 1) * 2 ^ 6 := by
  intro k hk
  simpa only [hvKPred, stateAt_eq, edgeAt_eq, acceptAt_eq, sparseLabelsAt_eq] using hvK_bounded k (by rw [← hXsCount]; exact hk)
def hCachedPred (k : ℕ) : Prop := (∀ j ∈ stateAt k, (fastLookup j).isSome = true) ∧
    cachedTransitions (stateAt k) = sparseLabelsAt (edgeAt k) ∧
    cachedFinals (stateAt k) = acceptAt k
instance (k : ℕ) : Decidable (hCachedPred k) := by unfold hCachedPred; infer_instance
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 12000 in
theorem hCached_bounded : ∀ k < 1741, hCachedPred k := by
  have bucket_0 : ∀ k, 0 ≤ k → k < 16 → hCachedPred k :=
    bucketSound 0 16 (by decide +kernel)
  have bucket_16 : ∀ k, 16 ≤ k → k < 32 → hCachedPred k :=
    bucketSound 16 16 (by decide +kernel)
  have bucket_32 : ∀ k, 32 ≤ k → k < 48 → hCachedPred k :=
    bucketSound 32 16 (by decide +kernel)
  have bound_16_48 : ∀ k, 16 ≤ k → k < 48 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 32
    · exact bucket_16 k hlo hk
    · exact bucket_32 k (by omega) hhi
  have bound_0_48 : ∀ k, 0 ≤ k → k < 48 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 16
    · exact bucket_0 k hlo hk
    · exact bound_16_48 k (by omega) hhi
  have bucket_48 : ∀ k, 48 ≤ k → k < 64 → hCachedPred k :=
    bucketSound 48 16 (by decide +kernel)
  have bucket_64 : ∀ k, 64 ≤ k → k < 80 → hCachedPred k :=
    bucketSound 64 16 (by decide +kernel)
  have bucket_80 : ∀ k, 80 ≤ k → k < 96 → hCachedPred k :=
    bucketSound 80 16 (by decide +kernel)
  have bound_64_96 : ∀ k, 64 ≤ k → k < 96 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 80
    · exact bucket_64 k hlo hk
    · exact bucket_80 k (by omega) hhi
  have bound_48_96 : ∀ k, 48 ≤ k → k < 96 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 64
    · exact bucket_48 k hlo hk
    · exact bound_64_96 k (by omega) hhi
  have bound_0_96 : ∀ k, 0 ≤ k → k < 96 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 48
    · exact bound_0_48 k hlo hk
    · exact bound_48_96 k (by omega) hhi
  have bucket_96 : ∀ k, 96 ≤ k → k < 112 → hCachedPred k :=
    bucketSound 96 16 (by decide +kernel)
  have bucket_112 : ∀ k, 112 ≤ k → k < 128 → hCachedPred k :=
    bucketSound 112 16 (by decide +kernel)
  have bucket_128 : ∀ k, 128 ≤ k → k < 144 → hCachedPred k :=
    bucketSound 128 16 (by decide +kernel)
  have bound_112_144 : ∀ k, 112 ≤ k → k < 144 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 128
    · exact bucket_112 k hlo hk
    · exact bucket_128 k (by omega) hhi
  have bound_96_144 : ∀ k, 96 ≤ k → k < 144 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 112
    · exact bucket_96 k hlo hk
    · exact bound_112_144 k (by omega) hhi
  have bucket_144 : ∀ k, 144 ≤ k → k < 160 → hCachedPred k :=
    bucketSound 144 16 (by decide +kernel)
  have bucket_160 : ∀ k, 160 ≤ k → k < 176 → hCachedPred k :=
    bucketSound 160 16 (by decide +kernel)
  have bound_144_176 : ∀ k, 144 ≤ k → k < 176 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 160
    · exact bucket_144 k hlo hk
    · exact bucket_160 k (by omega) hhi
  have bucket_176 : ∀ k, 176 ≤ k → k < 192 → hCachedPred k :=
    bucketSound 176 16 (by decide +kernel)
  have bucket_192 : ∀ k, 192 ≤ k → k < 208 → hCachedPred k :=
    bucketSound 192 16 (by decide +kernel)
  have bound_176_208 : ∀ k, 176 ≤ k → k < 208 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 192
    · exact bucket_176 k hlo hk
    · exact bucket_192 k (by omega) hhi
  have bound_144_208 : ∀ k, 144 ≤ k → k < 208 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 176
    · exact bound_144_176 k hlo hk
    · exact bound_176_208 k (by omega) hhi
  have bound_96_208 : ∀ k, 96 ≤ k → k < 208 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 144
    · exact bound_96_144 k hlo hk
    · exact bound_144_208 k (by omega) hhi
  have bound_0_208 : ∀ k, 0 ≤ k → k < 208 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 96
    · exact bound_0_96 k hlo hk
    · exact bound_96_208 k (by omega) hhi
  have bucket_208 : ∀ k, 208 ≤ k → k < 224 → hCachedPred k :=
    bucketSound 208 16 (by decide +kernel)
  have bucket_224 : ∀ k, 224 ≤ k → k < 240 → hCachedPred k :=
    bucketSound 224 16 (by decide +kernel)
  have bucket_240 : ∀ k, 240 ≤ k → k < 256 → hCachedPred k :=
    bucketSound 240 16 (by decide +kernel)
  have bound_224_256 : ∀ k, 224 ≤ k → k < 256 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 240
    · exact bucket_224 k hlo hk
    · exact bucket_240 k (by omega) hhi
  have bound_208_256 : ∀ k, 208 ≤ k → k < 256 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 224
    · exact bucket_208 k hlo hk
    · exact bound_224_256 k (by omega) hhi
  have bucket_256 : ∀ k, 256 ≤ k → k < 272 → hCachedPred k :=
    bucketSound 256 16 (by decide +kernel)
  have bucket_272 : ∀ k, 272 ≤ k → k < 288 → hCachedPred k :=
    bucketSound 272 16 (by decide +kernel)
  have bound_256_288 : ∀ k, 256 ≤ k → k < 288 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 272
    · exact bucket_256 k hlo hk
    · exact bucket_272 k (by omega) hhi
  have bucket_288 : ∀ k, 288 ≤ k → k < 304 → hCachedPred k :=
    bucketSound 288 16 (by decide +kernel)
  have bucket_304 : ∀ k, 304 ≤ k → k < 320 → hCachedPred k :=
    bucketSound 304 16 (by decide +kernel)
  have bound_288_320 : ∀ k, 288 ≤ k → k < 320 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 304
    · exact bucket_288 k hlo hk
    · exact bucket_304 k (by omega) hhi
  have bound_256_320 : ∀ k, 256 ≤ k → k < 320 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 288
    · exact bound_256_288 k hlo hk
    · exact bound_288_320 k (by omega) hhi
  have bound_208_320 : ∀ k, 208 ≤ k → k < 320 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 256
    · exact bound_208_256 k hlo hk
    · exact bound_256_320 k (by omega) hhi
  have bucket_320 : ∀ k, 320 ≤ k → k < 336 → hCachedPred k :=
    bucketSound 320 16 (by decide +kernel)
  have bucket_336 : ∀ k, 336 ≤ k → k < 352 → hCachedPred k :=
    bucketSound 336 16 (by decide +kernel)
  have bucket_352 : ∀ k, 352 ≤ k → k < 368 → hCachedPred k :=
    bucketSound 352 16 (by decide +kernel)
  have bound_336_368 : ∀ k, 336 ≤ k → k < 368 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 352
    · exact bucket_336 k hlo hk
    · exact bucket_352 k (by omega) hhi
  have bound_320_368 : ∀ k, 320 ≤ k → k < 368 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 336
    · exact bucket_320 k hlo hk
    · exact bound_336_368 k (by omega) hhi
  have bucket_368 : ∀ k, 368 ≤ k → k < 384 → hCachedPred k :=
    bucketSound 368 16 (by decide +kernel)
  have bucket_384 : ∀ k, 384 ≤ k → k < 400 → hCachedPred k :=
    bucketSound 384 16 (by decide +kernel)
  have bound_368_400 : ∀ k, 368 ≤ k → k < 400 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 384
    · exact bucket_368 k hlo hk
    · exact bucket_384 k (by omega) hhi
  have bucket_400 : ∀ k, 400 ≤ k → k < 416 → hCachedPred k :=
    bucketSound 400 16 (by decide +kernel)
  have bucket_416 : ∀ k, 416 ≤ k → k < 432 → hCachedPred k :=
    bucketSound 416 16 (by decide +kernel)
  have bound_400_432 : ∀ k, 400 ≤ k → k < 432 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 416
    · exact bucket_400 k hlo hk
    · exact bucket_416 k (by omega) hhi
  have bound_368_432 : ∀ k, 368 ≤ k → k < 432 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 400
    · exact bound_368_400 k hlo hk
    · exact bound_400_432 k (by omega) hhi
  have bound_320_432 : ∀ k, 320 ≤ k → k < 432 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 368
    · exact bound_320_368 k hlo hk
    · exact bound_368_432 k (by omega) hhi
  have bound_208_432 : ∀ k, 208 ≤ k → k < 432 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 320
    · exact bound_208_320 k hlo hk
    · exact bound_320_432 k (by omega) hhi
  have bound_0_432 : ∀ k, 0 ≤ k → k < 432 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 208
    · exact bound_0_208 k hlo hk
    · exact bound_208_432 k (by omega) hhi
  have bucket_432 : ∀ k, 432 ≤ k → k < 448 → hCachedPred k :=
    bucketSound 432 16 (by decide +kernel)
  have bucket_448 : ∀ k, 448 ≤ k → k < 464 → hCachedPred k :=
    bucketSound 448 16 (by decide +kernel)
  have bucket_464 : ∀ k, 464 ≤ k → k < 480 → hCachedPred k :=
    bucketSound 464 16 (by decide +kernel)
  have bound_448_480 : ∀ k, 448 ≤ k → k < 480 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 464
    · exact bucket_448 k hlo hk
    · exact bucket_464 k (by omega) hhi
  have bound_432_480 : ∀ k, 432 ≤ k → k < 480 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 448
    · exact bucket_432 k hlo hk
    · exact bound_448_480 k (by omega) hhi
  have bucket_480 : ∀ k, 480 ≤ k → k < 496 → hCachedPred k :=
    bucketSound 480 16 (by decide +kernel)
  have bucket_496 : ∀ k, 496 ≤ k → k < 512 → hCachedPred k :=
    bucketSound 496 16 (by decide +kernel)
  have bucket_512 : ∀ k, 512 ≤ k → k < 528 → hCachedPred k :=
    bucketSound 512 16 (by decide +kernel)
  have bound_496_528 : ∀ k, 496 ≤ k → k < 528 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 512
    · exact bucket_496 k hlo hk
    · exact bucket_512 k (by omega) hhi
  have bound_480_528 : ∀ k, 480 ≤ k → k < 528 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 496
    · exact bucket_480 k hlo hk
    · exact bound_496_528 k (by omega) hhi
  have bound_432_528 : ∀ k, 432 ≤ k → k < 528 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 480
    · exact bound_432_480 k hlo hk
    · exact bound_480_528 k (by omega) hhi
  have bucket_528 : ∀ k, 528 ≤ k → k < 544 → hCachedPred k :=
    bucketSound 528 16 (by decide +kernel)
  have bucket_544 : ∀ k, 544 ≤ k → k < 560 → hCachedPred k :=
    bucketSound 544 16 (by decide +kernel)
  have bucket_560 : ∀ k, 560 ≤ k → k < 576 → hCachedPred k :=
    bucketSound 560 16 (by decide +kernel)
  have bound_544_576 : ∀ k, 544 ≤ k → k < 576 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 560
    · exact bucket_544 k hlo hk
    · exact bucket_560 k (by omega) hhi
  have bound_528_576 : ∀ k, 528 ≤ k → k < 576 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 544
    · exact bucket_528 k hlo hk
    · exact bound_544_576 k (by omega) hhi
  have bucket_576 : ∀ k, 576 ≤ k → k < 592 → hCachedPred k :=
    bucketSound 576 16 (by decide +kernel)
  have bucket_592 : ∀ k, 592 ≤ k → k < 608 → hCachedPred k :=
    bucketSound 592 16 (by decide +kernel)
  have bound_576_608 : ∀ k, 576 ≤ k → k < 608 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 592
    · exact bucket_576 k hlo hk
    · exact bucket_592 k (by omega) hhi
  have bucket_608 : ∀ k, 608 ≤ k → k < 624 → hCachedPred k :=
    bucketSound 608 16 (by decide +kernel)
  have bucket_624 : ∀ k, 624 ≤ k → k < 640 → hCachedPred k :=
    bucketSound 624 16 (by decide +kernel)
  have bound_608_640 : ∀ k, 608 ≤ k → k < 640 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 624
    · exact bucket_608 k hlo hk
    · exact bucket_624 k (by omega) hhi
  have bound_576_640 : ∀ k, 576 ≤ k → k < 640 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 608
    · exact bound_576_608 k hlo hk
    · exact bound_608_640 k (by omega) hhi
  have bound_528_640 : ∀ k, 528 ≤ k → k < 640 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 576
    · exact bound_528_576 k hlo hk
    · exact bound_576_640 k (by omega) hhi
  have bound_432_640 : ∀ k, 432 ≤ k → k < 640 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 528
    · exact bound_432_528 k hlo hk
    · exact bound_528_640 k (by omega) hhi
  have bucket_640 : ∀ k, 640 ≤ k → k < 656 → hCachedPred k :=
    bucketSound 640 16 (by decide +kernel)
  have bucket_656 : ∀ k, 656 ≤ k → k < 672 → hCachedPred k :=
    bucketSound 656 16 (by decide +kernel)
  have bucket_672 : ∀ k, 672 ≤ k → k < 688 → hCachedPred k :=
    bucketSound 672 16 (by decide +kernel)
  have bound_656_688 : ∀ k, 656 ≤ k → k < 688 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 672
    · exact bucket_656 k hlo hk
    · exact bucket_672 k (by omega) hhi
  have bound_640_688 : ∀ k, 640 ≤ k → k < 688 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 656
    · exact bucket_640 k hlo hk
    · exact bound_656_688 k (by omega) hhi
  have bucket_688 : ∀ k, 688 ≤ k → k < 704 → hCachedPred k :=
    bucketSound 688 16 (by decide +kernel)
  have bucket_704 : ∀ k, 704 ≤ k → k < 720 → hCachedPred k :=
    bucketSound 704 16 (by decide +kernel)
  have bound_688_720 : ∀ k, 688 ≤ k → k < 720 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 704
    · exact bucket_688 k hlo hk
    · exact bucket_704 k (by omega) hhi
  have bucket_720 : ∀ k, 720 ≤ k → k < 736 → hCachedPred k :=
    bucketSound 720 16 (by decide +kernel)
  have bucket_736 : ∀ k, 736 ≤ k → k < 752 → hCachedPred k :=
    bucketSound 736 16 (by decide +kernel)
  have bound_720_752 : ∀ k, 720 ≤ k → k < 752 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 736
    · exact bucket_720 k hlo hk
    · exact bucket_736 k (by omega) hhi
  have bound_688_752 : ∀ k, 688 ≤ k → k < 752 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 720
    · exact bound_688_720 k hlo hk
    · exact bound_720_752 k (by omega) hhi
  have bound_640_752 : ∀ k, 640 ≤ k → k < 752 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 688
    · exact bound_640_688 k hlo hk
    · exact bound_688_752 k (by omega) hhi
  have bucket_752 : ∀ k, 752 ≤ k → k < 768 → hCachedPred k :=
    bucketSound 752 16 (by decide +kernel)
  have bucket_768 : ∀ k, 768 ≤ k → k < 784 → hCachedPred k :=
    bucketSound 768 16 (by decide +kernel)
  have bucket_784 : ∀ k, 784 ≤ k → k < 800 → hCachedPred k :=
    bucketSound 784 16 (by decide +kernel)
  have bound_768_800 : ∀ k, 768 ≤ k → k < 800 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 784
    · exact bucket_768 k hlo hk
    · exact bucket_784 k (by omega) hhi
  have bound_752_800 : ∀ k, 752 ≤ k → k < 800 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 768
    · exact bucket_752 k hlo hk
    · exact bound_768_800 k (by omega) hhi
  have bucket_800 : ∀ k, 800 ≤ k → k < 816 → hCachedPred k :=
    bucketSound 800 16 (by decide +kernel)
  have bucket_816 : ∀ k, 816 ≤ k → k < 832 → hCachedPred k :=
    bucketSound 816 16 (by decide +kernel)
  have bound_800_832 : ∀ k, 800 ≤ k → k < 832 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 816
    · exact bucket_800 k hlo hk
    · exact bucket_816 k (by omega) hhi
  have bucket_832 : ∀ k, 832 ≤ k → k < 848 → hCachedPred k :=
    bucketSound 832 16 (by decide +kernel)
  have bucket_848 : ∀ k, 848 ≤ k → k < 864 → hCachedPred k :=
    bucketSound 848 16 (by decide +kernel)
  have bound_832_864 : ∀ k, 832 ≤ k → k < 864 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 848
    · exact bucket_832 k hlo hk
    · exact bucket_848 k (by omega) hhi
  have bound_800_864 : ∀ k, 800 ≤ k → k < 864 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 832
    · exact bound_800_832 k hlo hk
    · exact bound_832_864 k (by omega) hhi
  have bound_752_864 : ∀ k, 752 ≤ k → k < 864 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 800
    · exact bound_752_800 k hlo hk
    · exact bound_800_864 k (by omega) hhi
  have bound_640_864 : ∀ k, 640 ≤ k → k < 864 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 752
    · exact bound_640_752 k hlo hk
    · exact bound_752_864 k (by omega) hhi
  have bound_432_864 : ∀ k, 432 ≤ k → k < 864 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 640
    · exact bound_432_640 k hlo hk
    · exact bound_640_864 k (by omega) hhi
  have bound_0_864 : ∀ k, 0 ≤ k → k < 864 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 432
    · exact bound_0_432 k hlo hk
    · exact bound_432_864 k (by omega) hhi
  have bucket_864 : ∀ k, 864 ≤ k → k < 880 → hCachedPred k :=
    bucketSound 864 16 (by decide +kernel)
  have bucket_880 : ∀ k, 880 ≤ k → k < 896 → hCachedPred k :=
    bucketSound 880 16 (by decide +kernel)
  have bucket_896 : ∀ k, 896 ≤ k → k < 912 → hCachedPred k :=
    bucketSound 896 16 (by decide +kernel)
  have bound_880_912 : ∀ k, 880 ≤ k → k < 912 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 896
    · exact bucket_880 k hlo hk
    · exact bucket_896 k (by omega) hhi
  have bound_864_912 : ∀ k, 864 ≤ k → k < 912 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 880
    · exact bucket_864 k hlo hk
    · exact bound_880_912 k (by omega) hhi
  have bucket_912 : ∀ k, 912 ≤ k → k < 928 → hCachedPred k :=
    bucketSound 912 16 (by decide +kernel)
  have bucket_928 : ∀ k, 928 ≤ k → k < 944 → hCachedPred k :=
    bucketSound 928 16 (by decide +kernel)
  have bucket_944 : ∀ k, 944 ≤ k → k < 960 → hCachedPred k :=
    bucketSound 944 16 (by decide +kernel)
  have bound_928_960 : ∀ k, 928 ≤ k → k < 960 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 944
    · exact bucket_928 k hlo hk
    · exact bucket_944 k (by omega) hhi
  have bound_912_960 : ∀ k, 912 ≤ k → k < 960 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 928
    · exact bucket_912 k hlo hk
    · exact bound_928_960 k (by omega) hhi
  have bound_864_960 : ∀ k, 864 ≤ k → k < 960 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 912
    · exact bound_864_912 k hlo hk
    · exact bound_912_960 k (by omega) hhi
  have bucket_960 : ∀ k, 960 ≤ k → k < 976 → hCachedPred k :=
    bucketSound 960 16 (by decide +kernel)
  have bucket_976 : ∀ k, 976 ≤ k → k < 992 → hCachedPred k :=
    bucketSound 976 16 (by decide +kernel)
  have bucket_992 : ∀ k, 992 ≤ k → k < 1008 → hCachedPred k :=
    bucketSound 992 16 (by decide +kernel)
  have bound_976_1008 : ∀ k, 976 ≤ k → k < 1008 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 992
    · exact bucket_976 k hlo hk
    · exact bucket_992 k (by omega) hhi
  have bound_960_1008 : ∀ k, 960 ≤ k → k < 1008 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 976
    · exact bucket_960 k hlo hk
    · exact bound_976_1008 k (by omega) hhi
  have bucket_1008 : ∀ k, 1008 ≤ k → k < 1024 → hCachedPred k :=
    bucketSound 1008 16 (by decide +kernel)
  have bucket_1024 : ∀ k, 1024 ≤ k → k < 1040 → hCachedPred k :=
    bucketSound 1024 16 (by decide +kernel)
  have bound_1008_1040 : ∀ k, 1008 ≤ k → k < 1040 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1024
    · exact bucket_1008 k hlo hk
    · exact bucket_1024 k (by omega) hhi
  have bucket_1040 : ∀ k, 1040 ≤ k → k < 1056 → hCachedPred k :=
    bucketSound 1040 16 (by decide +kernel)
  have bucket_1056 : ∀ k, 1056 ≤ k → k < 1072 → hCachedPred k :=
    bucketSound 1056 16 (by decide +kernel)
  have bound_1040_1072 : ∀ k, 1040 ≤ k → k < 1072 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1056
    · exact bucket_1040 k hlo hk
    · exact bucket_1056 k (by omega) hhi
  have bound_1008_1072 : ∀ k, 1008 ≤ k → k < 1072 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1040
    · exact bound_1008_1040 k hlo hk
    · exact bound_1040_1072 k (by omega) hhi
  have bound_960_1072 : ∀ k, 960 ≤ k → k < 1072 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1008
    · exact bound_960_1008 k hlo hk
    · exact bound_1008_1072 k (by omega) hhi
  have bound_864_1072 : ∀ k, 864 ≤ k → k < 1072 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 960
    · exact bound_864_960 k hlo hk
    · exact bound_960_1072 k (by omega) hhi
  have bucket_1072 : ∀ k, 1072 ≤ k → k < 1088 → hCachedPred k :=
    bucketSound 1072 16 (by decide +kernel)
  have bucket_1088 : ∀ k, 1088 ≤ k → k < 1104 → hCachedPred k :=
    bucketSound 1088 16 (by decide +kernel)
  have bucket_1104 : ∀ k, 1104 ≤ k → k < 1120 → hCachedPred k :=
    bucketSound 1104 16 (by decide +kernel)
  have bound_1088_1120 : ∀ k, 1088 ≤ k → k < 1120 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1104
    · exact bucket_1088 k hlo hk
    · exact bucket_1104 k (by omega) hhi
  have bound_1072_1120 : ∀ k, 1072 ≤ k → k < 1120 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1088
    · exact bucket_1072 k hlo hk
    · exact bound_1088_1120 k (by omega) hhi
  have bucket_1120 : ∀ k, 1120 ≤ k → k < 1136 → hCachedPred k :=
    bucketSound 1120 16 (by decide +kernel)
  have bucket_1136 : ∀ k, 1136 ≤ k → k < 1152 → hCachedPred k :=
    bucketSound 1136 16 (by decide +kernel)
  have bound_1120_1152 : ∀ k, 1120 ≤ k → k < 1152 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1136
    · exact bucket_1120 k hlo hk
    · exact bucket_1136 k (by omega) hhi
  have bucket_1152 : ∀ k, 1152 ≤ k → k < 1168 → hCachedPred k :=
    bucketSound 1152 16 (by decide +kernel)
  have bucket_1168 : ∀ k, 1168 ≤ k → k < 1184 → hCachedPred k :=
    bucketSound 1168 16 (by decide +kernel)
  have bound_1152_1184 : ∀ k, 1152 ≤ k → k < 1184 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1168
    · exact bucket_1152 k hlo hk
    · exact bucket_1168 k (by omega) hhi
  have bound_1120_1184 : ∀ k, 1120 ≤ k → k < 1184 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1152
    · exact bound_1120_1152 k hlo hk
    · exact bound_1152_1184 k (by omega) hhi
  have bound_1072_1184 : ∀ k, 1072 ≤ k → k < 1184 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1120
    · exact bound_1072_1120 k hlo hk
    · exact bound_1120_1184 k (by omega) hhi
  have bucket_1184 : ∀ k, 1184 ≤ k → k < 1200 → hCachedPred k :=
    bucketSound 1184 16 (by decide +kernel)
  have bucket_1200 : ∀ k, 1200 ≤ k → k < 1216 → hCachedPred k :=
    bucketSound 1200 16 (by decide +kernel)
  have bucket_1216 : ∀ k, 1216 ≤ k → k < 1232 → hCachedPred k :=
    bucketSound 1216 16 (by decide +kernel)
  have bound_1200_1232 : ∀ k, 1200 ≤ k → k < 1232 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1216
    · exact bucket_1200 k hlo hk
    · exact bucket_1216 k (by omega) hhi
  have bound_1184_1232 : ∀ k, 1184 ≤ k → k < 1232 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1200
    · exact bucket_1184 k hlo hk
    · exact bound_1200_1232 k (by omega) hhi
  have bucket_1232 : ∀ k, 1232 ≤ k → k < 1248 → hCachedPred k :=
    bucketSound 1232 16 (by decide +kernel)
  have bucket_1248 : ∀ k, 1248 ≤ k → k < 1264 → hCachedPred k :=
    bucketSound 1248 16 (by decide +kernel)
  have bound_1232_1264 : ∀ k, 1232 ≤ k → k < 1264 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1248
    · exact bucket_1232 k hlo hk
    · exact bucket_1248 k (by omega) hhi
  have bucket_1264 : ∀ k, 1264 ≤ k → k < 1280 → hCachedPred k :=
    bucketSound 1264 16 (by decide +kernel)
  have bucket_1280 : ∀ k, 1280 ≤ k → k < 1296 → hCachedPred k :=
    bucketSound 1280 16 (by decide +kernel)
  have bound_1264_1296 : ∀ k, 1264 ≤ k → k < 1296 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1280
    · exact bucket_1264 k hlo hk
    · exact bucket_1280 k (by omega) hhi
  have bound_1232_1296 : ∀ k, 1232 ≤ k → k < 1296 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1264
    · exact bound_1232_1264 k hlo hk
    · exact bound_1264_1296 k (by omega) hhi
  have bound_1184_1296 : ∀ k, 1184 ≤ k → k < 1296 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1232
    · exact bound_1184_1232 k hlo hk
    · exact bound_1232_1296 k (by omega) hhi
  have bound_1072_1296 : ∀ k, 1072 ≤ k → k < 1296 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1184
    · exact bound_1072_1184 k hlo hk
    · exact bound_1184_1296 k (by omega) hhi
  have bound_864_1296 : ∀ k, 864 ≤ k → k < 1296 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1072
    · exact bound_864_1072 k hlo hk
    · exact bound_1072_1296 k (by omega) hhi
  have bucket_1296 : ∀ k, 1296 ≤ k → k < 1312 → hCachedPred k :=
    bucketSound 1296 16 (by decide +kernel)
  have bucket_1312 : ∀ k, 1312 ≤ k → k < 1328 → hCachedPred k :=
    bucketSound 1312 16 (by decide +kernel)
  have bucket_1328 : ∀ k, 1328 ≤ k → k < 1344 → hCachedPred k :=
    bucketSound 1328 16 (by decide +kernel)
  have bound_1312_1344 : ∀ k, 1312 ≤ k → k < 1344 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1328
    · exact bucket_1312 k hlo hk
    · exact bucket_1328 k (by omega) hhi
  have bound_1296_1344 : ∀ k, 1296 ≤ k → k < 1344 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1312
    · exact bucket_1296 k hlo hk
    · exact bound_1312_1344 k (by omega) hhi
  have bucket_1344 : ∀ k, 1344 ≤ k → k < 1360 → hCachedPred k :=
    bucketSound 1344 16 (by decide +kernel)
  have bucket_1360 : ∀ k, 1360 ≤ k → k < 1376 → hCachedPred k :=
    bucketSound 1360 16 (by decide +kernel)
  have bucket_1376 : ∀ k, 1376 ≤ k → k < 1392 → hCachedPred k :=
    bucketSound 1376 16 (by decide +kernel)
  have bound_1360_1392 : ∀ k, 1360 ≤ k → k < 1392 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1376
    · exact bucket_1360 k hlo hk
    · exact bucket_1376 k (by omega) hhi
  have bound_1344_1392 : ∀ k, 1344 ≤ k → k < 1392 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1360
    · exact bucket_1344 k hlo hk
    · exact bound_1360_1392 k (by omega) hhi
  have bound_1296_1392 : ∀ k, 1296 ≤ k → k < 1392 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1344
    · exact bound_1296_1344 k hlo hk
    · exact bound_1344_1392 k (by omega) hhi
  have bucket_1392 : ∀ k, 1392 ≤ k → k < 1408 → hCachedPred k :=
    bucketSound 1392 16 (by decide +kernel)
  have bucket_1408 : ∀ k, 1408 ≤ k → k < 1424 → hCachedPred k :=
    bucketSound 1408 16 (by decide +kernel)
  have bucket_1424 : ∀ k, 1424 ≤ k → k < 1440 → hCachedPred k :=
    bucketSound 1424 16 (by decide +kernel)
  have bound_1408_1440 : ∀ k, 1408 ≤ k → k < 1440 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1424
    · exact bucket_1408 k hlo hk
    · exact bucket_1424 k (by omega) hhi
  have bound_1392_1440 : ∀ k, 1392 ≤ k → k < 1440 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1408
    · exact bucket_1392 k hlo hk
    · exact bound_1408_1440 k (by omega) hhi
  have bucket_1440 : ∀ k, 1440 ≤ k → k < 1456 → hCachedPred k :=
    bucketSound 1440 16 (by decide +kernel)
  have bucket_1456 : ∀ k, 1456 ≤ k → k < 1472 → hCachedPred k :=
    bucketSound 1456 16 (by decide +kernel)
  have bound_1440_1472 : ∀ k, 1440 ≤ k → k < 1472 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1456
    · exact bucket_1440 k hlo hk
    · exact bucket_1456 k (by omega) hhi
  have bucket_1472 : ∀ k, 1472 ≤ k → k < 1488 → hCachedPred k :=
    bucketSound 1472 16 (by decide +kernel)
  have bucket_1488 : ∀ k, 1488 ≤ k → k < 1504 → hCachedPred k :=
    bucketSound 1488 16 (by decide +kernel)
  have bound_1472_1504 : ∀ k, 1472 ≤ k → k < 1504 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1488
    · exact bucket_1472 k hlo hk
    · exact bucket_1488 k (by omega) hhi
  have bound_1440_1504 : ∀ k, 1440 ≤ k → k < 1504 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1472
    · exact bound_1440_1472 k hlo hk
    · exact bound_1472_1504 k (by omega) hhi
  have bound_1392_1504 : ∀ k, 1392 ≤ k → k < 1504 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1440
    · exact bound_1392_1440 k hlo hk
    · exact bound_1440_1504 k (by omega) hhi
  have bound_1296_1504 : ∀ k, 1296 ≤ k → k < 1504 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1392
    · exact bound_1296_1392 k hlo hk
    · exact bound_1392_1504 k (by omega) hhi
  have bucket_1504 : ∀ k, 1504 ≤ k → k < 1520 → hCachedPred k :=
    bucketSound 1504 16 (by decide +kernel)
  have bucket_1520 : ∀ k, 1520 ≤ k → k < 1536 → hCachedPred k :=
    bucketSound 1520 16 (by decide +kernel)
  have bucket_1536 : ∀ k, 1536 ≤ k → k < 1552 → hCachedPred k :=
    bucketSound 1536 16 (by decide +kernel)
  have bound_1520_1552 : ∀ k, 1520 ≤ k → k < 1552 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1536
    · exact bucket_1520 k hlo hk
    · exact bucket_1536 k (by omega) hhi
  have bound_1504_1552 : ∀ k, 1504 ≤ k → k < 1552 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1520
    · exact bucket_1504 k hlo hk
    · exact bound_1520_1552 k (by omega) hhi
  have bucket_1552 : ∀ k, 1552 ≤ k → k < 1568 → hCachedPred k :=
    bucketSound 1552 16 (by decide +kernel)
  have bucket_1568 : ∀ k, 1568 ≤ k → k < 1584 → hCachedPred k :=
    bucketSound 1568 16 (by decide +kernel)
  have bound_1552_1584 : ∀ k, 1552 ≤ k → k < 1584 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1568
    · exact bucket_1552 k hlo hk
    · exact bucket_1568 k (by omega) hhi
  have bucket_1584 : ∀ k, 1584 ≤ k → k < 1600 → hCachedPred k :=
    bucketSound 1584 16 (by decide +kernel)
  have bucket_1600 : ∀ k, 1600 ≤ k → k < 1616 → hCachedPred k :=
    bucketSound 1600 16 (by decide +kernel)
  have bound_1584_1616 : ∀ k, 1584 ≤ k → k < 1616 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1600
    · exact bucket_1584 k hlo hk
    · exact bucket_1600 k (by omega) hhi
  have bound_1552_1616 : ∀ k, 1552 ≤ k → k < 1616 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1584
    · exact bound_1552_1584 k hlo hk
    · exact bound_1584_1616 k (by omega) hhi
  have bound_1504_1616 : ∀ k, 1504 ≤ k → k < 1616 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1552
    · exact bound_1504_1552 k hlo hk
    · exact bound_1552_1616 k (by omega) hhi
  have bucket_1616 : ∀ k, 1616 ≤ k → k < 1632 → hCachedPred k :=
    bucketSound 1616 16 (by decide +kernel)
  have bucket_1632 : ∀ k, 1632 ≤ k → k < 1648 → hCachedPred k :=
    bucketSound 1632 16 (by decide +kernel)
  have bucket_1648 : ∀ k, 1648 ≤ k → k < 1664 → hCachedPred k :=
    bucketSound 1648 16 (by decide +kernel)
  have bound_1632_1664 : ∀ k, 1632 ≤ k → k < 1664 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1648
    · exact bucket_1632 k hlo hk
    · exact bucket_1648 k (by omega) hhi
  have bound_1616_1664 : ∀ k, 1616 ≤ k → k < 1664 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1632
    · exact bucket_1616 k hlo hk
    · exact bound_1632_1664 k (by omega) hhi
  have bucket_1664 : ∀ k, 1664 ≤ k → k < 1680 → hCachedPred k :=
    bucketSound 1664 16 (by decide +kernel)
  have bucket_1680 : ∀ k, 1680 ≤ k → k < 1696 → hCachedPred k :=
    bucketSound 1680 16 (by decide +kernel)
  have bound_1664_1696 : ∀ k, 1664 ≤ k → k < 1696 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1680
    · exact bucket_1664 k hlo hk
    · exact bucket_1680 k (by omega) hhi
  have bucket_1696 : ∀ k, 1696 ≤ k → k < 1712 → hCachedPred k :=
    bucketSound 1696 16 (by decide +kernel)
  have bucket_1712 : ∀ k, 1712 ≤ k → k < 1728 → hCachedPred k :=
    bucketSound 1712 16 (by decide +kernel)
  have bucket_1728 : ∀ k, 1728 ≤ k → k < 1741 → hCachedPred k :=
    bucketSound 1728 13 (by decide +kernel)
  have bound_1712_1741 : ∀ k, 1712 ≤ k → k < 1741 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1728
    · exact bucket_1712 k hlo hk
    · exact bucket_1728 k (by omega) hhi
  have bound_1696_1741 : ∀ k, 1696 ≤ k → k < 1741 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1712
    · exact bucket_1696 k hlo hk
    · exact bound_1712_1741 k (by omega) hhi
  have bound_1664_1741 : ∀ k, 1664 ≤ k → k < 1741 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1696
    · exact bound_1664_1696 k hlo hk
    · exact bound_1696_1741 k (by omega) hhi
  have bound_1616_1741 : ∀ k, 1616 ≤ k → k < 1741 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1664
    · exact bound_1616_1664 k hlo hk
    · exact bound_1664_1741 k (by omega) hhi
  have bound_1504_1741 : ∀ k, 1504 ≤ k → k < 1741 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1616
    · exact bound_1504_1616 k hlo hk
    · exact bound_1616_1741 k (by omega) hhi
  have bound_1296_1741 : ∀ k, 1296 ≤ k → k < 1741 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1504
    · exact bound_1296_1504 k hlo hk
    · exact bound_1504_1741 k (by omega) hhi
  have bound_864_1741 : ∀ k, 864 ≤ k → k < 1741 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 1296
    · exact bound_864_1296 k hlo hk
    · exact bound_1296_1741 k (by omega) hhi
  have bound_0_1741 : ∀ k, 0 ≤ k → k < 1741 → hCachedPred k := by
    intro k hlo hhi
    by_cases hk : k < 864
    · exact bound_0_864 k hlo hk
    · exact bound_864_1741 k (by omega) hhi
  intro k hk
  exact bound_0_1741 k (Nat.zero_le _) hk
theorem hCached : ∀ k < Xs.length, (∀ j ∈ Xs.getD k [], (fastLookup j).isSome = true) ∧
    cachedTransitions (Xs.getD k []) = sparseLabels Xs (sparseRows.getD k []) ∧
    cachedFinals (Xs.getD k []) = ac.getD k 0 := by
  intro k hk
  simpa only [hCachedPred, stateAt_eq, edgeAt_eq, acceptAt_eq, sparseLabelsAt_eq] using hCached_bounded k (by rw [← hXsCount]; exact hk)
theorem hstepK : ∀ k < Xs.length,
    sortedTransitions orc (Xs.getD k []) = sparseLabels Xs (sparseRows.getD k []) := by
  intro k hk
  have h := hCached k hk
  rw [← cachedTransitions_eq _ h.1]
  exact h.2.1
def huniquePred (k : ℕ) : Prop := ((edgeAt k).map Prod.fst).Nodup
instance (k : ℕ) : Decidable (huniquePred k) := by unfold huniquePred; infer_instance
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 12000 in
theorem hunique_bounded : ∀ k < 1741, huniquePred k := by
  have bucket_0 : ∀ k, 0 ≤ k → k < 64 → huniquePred k :=
    bucketSound 0 64 (by decide +kernel)
  have bucket_64 : ∀ k, 64 ≤ k → k < 128 → huniquePred k :=
    bucketSound 64 64 (by decide +kernel)
  have bucket_128 : ∀ k, 128 ≤ k → k < 192 → huniquePred k :=
    bucketSound 128 64 (by decide +kernel)
  have bound_64_192 : ∀ k, 64 ≤ k → k < 192 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 128
    · exact bucket_64 k hlo hk
    · exact bucket_128 k (by omega) hhi
  have bound_0_192 : ∀ k, 0 ≤ k → k < 192 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 64
    · exact bucket_0 k hlo hk
    · exact bound_64_192 k (by omega) hhi
  have bucket_192 : ∀ k, 192 ≤ k → k < 256 → huniquePred k :=
    bucketSound 192 64 (by decide +kernel)
  have bucket_256 : ∀ k, 256 ≤ k → k < 320 → huniquePred k :=
    bucketSound 256 64 (by decide +kernel)
  have bucket_320 : ∀ k, 320 ≤ k → k < 384 → huniquePred k :=
    bucketSound 320 64 (by decide +kernel)
  have bound_256_384 : ∀ k, 256 ≤ k → k < 384 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 320
    · exact bucket_256 k hlo hk
    · exact bucket_320 k (by omega) hhi
  have bound_192_384 : ∀ k, 192 ≤ k → k < 384 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 256
    · exact bucket_192 k hlo hk
    · exact bound_256_384 k (by omega) hhi
  have bound_0_384 : ∀ k, 0 ≤ k → k < 384 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 192
    · exact bound_0_192 k hlo hk
    · exact bound_192_384 k (by omega) hhi
  have bucket_384 : ∀ k, 384 ≤ k → k < 448 → huniquePred k :=
    bucketSound 384 64 (by decide +kernel)
  have bucket_448 : ∀ k, 448 ≤ k → k < 512 → huniquePred k :=
    bucketSound 448 64 (by decide +kernel)
  have bucket_512 : ∀ k, 512 ≤ k → k < 576 → huniquePred k :=
    bucketSound 512 64 (by decide +kernel)
  have bound_448_576 : ∀ k, 448 ≤ k → k < 576 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 512
    · exact bucket_448 k hlo hk
    · exact bucket_512 k (by omega) hhi
  have bound_384_576 : ∀ k, 384 ≤ k → k < 576 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 448
    · exact bucket_384 k hlo hk
    · exact bound_448_576 k (by omega) hhi
  have bucket_576 : ∀ k, 576 ≤ k → k < 640 → huniquePred k :=
    bucketSound 576 64 (by decide +kernel)
  have bucket_640 : ∀ k, 640 ≤ k → k < 704 → huniquePred k :=
    bucketSound 640 64 (by decide +kernel)
  have bound_576_704 : ∀ k, 576 ≤ k → k < 704 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 640
    · exact bucket_576 k hlo hk
    · exact bucket_640 k (by omega) hhi
  have bucket_704 : ∀ k, 704 ≤ k → k < 768 → huniquePred k :=
    bucketSound 704 64 (by decide +kernel)
  have bucket_768 : ∀ k, 768 ≤ k → k < 832 → huniquePred k :=
    bucketSound 768 64 (by decide +kernel)
  have bound_704_832 : ∀ k, 704 ≤ k → k < 832 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 768
    · exact bucket_704 k hlo hk
    · exact bucket_768 k (by omega) hhi
  have bound_576_832 : ∀ k, 576 ≤ k → k < 832 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 704
    · exact bound_576_704 k hlo hk
    · exact bound_704_832 k (by omega) hhi
  have bound_384_832 : ∀ k, 384 ≤ k → k < 832 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 576
    · exact bound_384_576 k hlo hk
    · exact bound_576_832 k (by omega) hhi
  have bound_0_832 : ∀ k, 0 ≤ k → k < 832 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 384
    · exact bound_0_384 k hlo hk
    · exact bound_384_832 k (by omega) hhi
  have bucket_832 : ∀ k, 832 ≤ k → k < 896 → huniquePred k :=
    bucketSound 832 64 (by decide +kernel)
  have bucket_896 : ∀ k, 896 ≤ k → k < 960 → huniquePred k :=
    bucketSound 896 64 (by decide +kernel)
  have bucket_960 : ∀ k, 960 ≤ k → k < 1024 → huniquePred k :=
    bucketSound 960 64 (by decide +kernel)
  have bound_896_1024 : ∀ k, 896 ≤ k → k < 1024 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 960
    · exact bucket_896 k hlo hk
    · exact bucket_960 k (by omega) hhi
  have bound_832_1024 : ∀ k, 832 ≤ k → k < 1024 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 896
    · exact bucket_832 k hlo hk
    · exact bound_896_1024 k (by omega) hhi
  have bucket_1024 : ∀ k, 1024 ≤ k → k < 1088 → huniquePred k :=
    bucketSound 1024 64 (by decide +kernel)
  have bucket_1088 : ∀ k, 1088 ≤ k → k < 1152 → huniquePred k :=
    bucketSound 1088 64 (by decide +kernel)
  have bound_1024_1152 : ∀ k, 1024 ≤ k → k < 1152 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 1088
    · exact bucket_1024 k hlo hk
    · exact bucket_1088 k (by omega) hhi
  have bucket_1152 : ∀ k, 1152 ≤ k → k < 1216 → huniquePred k :=
    bucketSound 1152 64 (by decide +kernel)
  have bucket_1216 : ∀ k, 1216 ≤ k → k < 1280 → huniquePred k :=
    bucketSound 1216 64 (by decide +kernel)
  have bound_1152_1280 : ∀ k, 1152 ≤ k → k < 1280 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 1216
    · exact bucket_1152 k hlo hk
    · exact bucket_1216 k (by omega) hhi
  have bound_1024_1280 : ∀ k, 1024 ≤ k → k < 1280 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 1152
    · exact bound_1024_1152 k hlo hk
    · exact bound_1152_1280 k (by omega) hhi
  have bound_832_1280 : ∀ k, 832 ≤ k → k < 1280 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 1024
    · exact bound_832_1024 k hlo hk
    · exact bound_1024_1280 k (by omega) hhi
  have bucket_1280 : ∀ k, 1280 ≤ k → k < 1344 → huniquePred k :=
    bucketSound 1280 64 (by decide +kernel)
  have bucket_1344 : ∀ k, 1344 ≤ k → k < 1408 → huniquePred k :=
    bucketSound 1344 64 (by decide +kernel)
  have bucket_1408 : ∀ k, 1408 ≤ k → k < 1472 → huniquePred k :=
    bucketSound 1408 64 (by decide +kernel)
  have bound_1344_1472 : ∀ k, 1344 ≤ k → k < 1472 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 1408
    · exact bucket_1344 k hlo hk
    · exact bucket_1408 k (by omega) hhi
  have bound_1280_1472 : ∀ k, 1280 ≤ k → k < 1472 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 1344
    · exact bucket_1280 k hlo hk
    · exact bound_1344_1472 k (by omega) hhi
  have bucket_1472 : ∀ k, 1472 ≤ k → k < 1536 → huniquePred k :=
    bucketSound 1472 64 (by decide +kernel)
  have bucket_1536 : ∀ k, 1536 ≤ k → k < 1600 → huniquePred k :=
    bucketSound 1536 64 (by decide +kernel)
  have bound_1472_1600 : ∀ k, 1472 ≤ k → k < 1600 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 1536
    · exact bucket_1472 k hlo hk
    · exact bucket_1536 k (by omega) hhi
  have bucket_1600 : ∀ k, 1600 ≤ k → k < 1664 → huniquePred k :=
    bucketSound 1600 64 (by decide +kernel)
  have bucket_1664 : ∀ k, 1664 ≤ k → k < 1728 → huniquePred k :=
    bucketSound 1664 64 (by decide +kernel)
  have bucket_1728 : ∀ k, 1728 ≤ k → k < 1741 → huniquePred k :=
    bucketSound 1728 13 (by decide +kernel)
  have bound_1664_1741 : ∀ k, 1664 ≤ k → k < 1741 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 1728
    · exact bucket_1664 k hlo hk
    · exact bucket_1728 k (by omega) hhi
  have bound_1600_1741 : ∀ k, 1600 ≤ k → k < 1741 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 1664
    · exact bucket_1600 k hlo hk
    · exact bound_1664_1741 k (by omega) hhi
  have bound_1472_1741 : ∀ k, 1472 ≤ k → k < 1741 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 1600
    · exact bound_1472_1600 k hlo hk
    · exact bound_1600_1741 k (by omega) hhi
  have bound_1280_1741 : ∀ k, 1280 ≤ k → k < 1741 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 1472
    · exact bound_1280_1472 k hlo hk
    · exact bound_1472_1741 k (by omega) hhi
  have bound_832_1741 : ∀ k, 832 ≤ k → k < 1741 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 1280
    · exact bound_832_1280 k hlo hk
    · exact bound_1280_1741 k (by omega) hhi
  have bound_0_1741 : ∀ k, 0 ≤ k → k < 1741 → huniquePred k := by
    intro k hlo hhi
    by_cases hk : k < 832
    · exact bound_0_832 k hlo hk
    · exact bound_832_1741 k (by omega) hhi
  intro k hk
  exact bound_0_1741 k (Nat.zero_le _) hk
theorem hunique : ∀ k < Xs.length, ((sparseRows.getD k []).map Prod.fst).Nodup := by
  intro k hk
  simpa only [huniquePred, stateAt_eq, edgeAt_eq, acceptAt_eq, sparseLabelsAt_eq] using hunique_bounded k (by rw [← hXsCount]; exact hk)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem hdead : Xs.getD 1740 [] = [] := by decide +kernel
theorem hsparseLength : sparseRows.length = Xs.length := hsparseCount.trans hXsCount.symm
theorem haccK : ∀ k < Xs.length, ac.getD k 0 = accCnt 2 6 offs (Xs.getD k []) := by
  intro k hk
  have h := hCached k hk
  rw [← cachedFinals_eq _ h.1]
  exact h.2.2.symm
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem hlen0K : 0 < Xs.length := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem hinitK : bitsOfList (Xs.getD 0 []) = initMask 2 6 true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem h0P : ∀ k < quotient.length, ∑ j ∈ Finset.range (7 + 1), cr j * (((qValues.getD (9 + j) []).getD k 0 : ℕ) : ℤ) = 0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem hinitxP : ∀ b < 0, ∑ j ∈ Finset.range (7 + 1), cr j * (((qValues.getD (9 + b + j) []).getD 0 0 : ℕ) : ℤ) = 0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem vvP1 : (qValues.getD 0 []).getD 0 0 = 8 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem vvP2 : (qValues.getD 1 []).getD 0 0 = 14 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem vvP3 : (qValues.getD 2 []).getD 0 0 = 36 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem vvP4 : (qValues.getD 3 []).getD 0 0 = 119 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem vvP5 : (qValues.getD 4 []).getD 0 0 = 297 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem vvP6 : (qValues.getD 5 []).getD 0 0 = 626 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem vvP7 : (qValues.getD 6 []).getD 0 0 = 1165 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem vvP8 : (qValues.getD 7 []).getD 0 0 = 1963 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem vvP9 : (qValues.getD 8 []).getD 0 0 = 3088 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem vvP10 : (qValues.getD 9 []).getD 0 0 = 4630 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem vvP11 : (qValues.getD 10 []).getD 0 0 = 6711 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem vvP12 : (qValues.getD 11 []).getD 0 0 = 9492 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem vvP13 : (qValues.getD 12 []).getD 0 0 = 13175 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem vvP14 : (qValues.getD 13 []).getD 0 0 = 18010 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem vvP15 : (qValues.getD 14 []).getD 0 0 = 24304 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem vvP16 : (qValues.getD 15 []).getD 0 0 = 32431 := by decide +kernel
theorem hMsl : Ms.length = Xs.length := by simp [Ms]
theorem hMs (k : ℕ) (hk : k < Xs.length) : Ms.getD k 0 = bitsOfList (Xs.getD k []) := by
  simp [Ms, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
theorem hN : NX.length = Ms.length := by rw [hMsl]; exact hNK
theorem hrow : ∀ k < Ms.length, (NX.getD k []).length = 2 ^ (6 + 1) ∧ ∀ j ∈ NX.getD k [], j < Ms.length := by rw [hMsl]; exact hrowK
theorem hv : ∀ k < Ms.length, ∀ j ∈ Xs.getD k [], j < (2 ^ (6 + 1) + 1) * 2 ^ (6 + 1) * 2 ^ 6 := by rw [hMsl]; exact hvK
theorem hlink : ∀ k < Ms.length, Ms.getD k 0 = bitsOfList (Xs.getD k []) := fun k hk => hMs k (by rwa [hMsl] at hk)
theorem hstep : ∀ k < Ms.length, ∀ g : CD 2 6, ∀ j,
    (g.val,j) ∈ sortedTransitions orc (Xs.getD k []) ↔
      j ∈ Xs.getD ((NX.getD k []).getD g.val 0) [] := by
  intro k hk g j
  rw [hMsl] at hk
  have hks : k < sparseRows.length := by rwa [hsparseLength]
  rw [hstepK k hk]
  change (g.val,j) ∈ sparseLabels Xs (sparseRows.getD k []) ↔
    j ∈ Xs.getD ((denseTable 128 1740 sparseRows).getD k [] |>.getD g.val 0) []
  rw [denseTable_getD (m := 128) (dead := 1740) hks (show g.val < 128 from g.isLt)]
  exact mem_sparseLabels Xs 1740 _ hdead (hunique k hk) g.val j
theorem hacc : ∀ k < Ms.length, ac.getD k 0 = accCnt 2 6 offs (Xs.getD k []) := by rw [hMsl]; exact haccK
theorem hlen0 : 0 < Ms.length := by rw [hMsl]; exact hlen0K
theorem hinit : Ms.getD 0 0 = initMask 2 6 true := by rw [hMs 0 hlen0K]; exact hinitK
theorem qValuesZero : qValues.getD 0 [] = qAccept := by decide
theorem qValuesStep : ∀ n < 16,
    stepV quotient (qValues.getD n []) = qValues.getD (n+1) [] := by decide +kernel
theorem qValuesAgree : ∀ n ≤ 16, iterV quotient qAccept n = qValues.getD n [] := by
  intro n hn
  induction n with
  | zero => exact qValuesZero.symm
  | succ n ih =>
    rw [iterV, ih (by omega)]
    exact qValuesStep n (by omega)

def hSparseRowsPred (k : ℕ) : Prop := ∀ e ∈ edgeAt k, e.1 < 128
instance (k : ℕ) : Decidable (hSparseRowsPred k) := by unfold hSparseRowsPred; infer_instance
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 12000 in
theorem hSparseRows_bounded : ∀ k < 1741, hSparseRowsPred k := by
  have bucket_0 : ∀ k, 0 ≤ k → k < 64 → hSparseRowsPred k :=
    bucketSound 0 64 (by decide +kernel)
  have bucket_64 : ∀ k, 64 ≤ k → k < 128 → hSparseRowsPred k :=
    bucketSound 64 64 (by decide +kernel)
  have bucket_128 : ∀ k, 128 ≤ k → k < 192 → hSparseRowsPred k :=
    bucketSound 128 64 (by decide +kernel)
  have bound_64_192 : ∀ k, 64 ≤ k → k < 192 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 128
    · exact bucket_64 k hlo hk
    · exact bucket_128 k (by omega) hhi
  have bound_0_192 : ∀ k, 0 ≤ k → k < 192 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 64
    · exact bucket_0 k hlo hk
    · exact bound_64_192 k (by omega) hhi
  have bucket_192 : ∀ k, 192 ≤ k → k < 256 → hSparseRowsPred k :=
    bucketSound 192 64 (by decide +kernel)
  have bucket_256 : ∀ k, 256 ≤ k → k < 320 → hSparseRowsPred k :=
    bucketSound 256 64 (by decide +kernel)
  have bucket_320 : ∀ k, 320 ≤ k → k < 384 → hSparseRowsPred k :=
    bucketSound 320 64 (by decide +kernel)
  have bound_256_384 : ∀ k, 256 ≤ k → k < 384 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 320
    · exact bucket_256 k hlo hk
    · exact bucket_320 k (by omega) hhi
  have bound_192_384 : ∀ k, 192 ≤ k → k < 384 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 256
    · exact bucket_192 k hlo hk
    · exact bound_256_384 k (by omega) hhi
  have bound_0_384 : ∀ k, 0 ≤ k → k < 384 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 192
    · exact bound_0_192 k hlo hk
    · exact bound_192_384 k (by omega) hhi
  have bucket_384 : ∀ k, 384 ≤ k → k < 448 → hSparseRowsPred k :=
    bucketSound 384 64 (by decide +kernel)
  have bucket_448 : ∀ k, 448 ≤ k → k < 512 → hSparseRowsPred k :=
    bucketSound 448 64 (by decide +kernel)
  have bucket_512 : ∀ k, 512 ≤ k → k < 576 → hSparseRowsPred k :=
    bucketSound 512 64 (by decide +kernel)
  have bound_448_576 : ∀ k, 448 ≤ k → k < 576 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 512
    · exact bucket_448 k hlo hk
    · exact bucket_512 k (by omega) hhi
  have bound_384_576 : ∀ k, 384 ≤ k → k < 576 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 448
    · exact bucket_384 k hlo hk
    · exact bound_448_576 k (by omega) hhi
  have bucket_576 : ∀ k, 576 ≤ k → k < 640 → hSparseRowsPred k :=
    bucketSound 576 64 (by decide +kernel)
  have bucket_640 : ∀ k, 640 ≤ k → k < 704 → hSparseRowsPred k :=
    bucketSound 640 64 (by decide +kernel)
  have bound_576_704 : ∀ k, 576 ≤ k → k < 704 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 640
    · exact bucket_576 k hlo hk
    · exact bucket_640 k (by omega) hhi
  have bucket_704 : ∀ k, 704 ≤ k → k < 768 → hSparseRowsPred k :=
    bucketSound 704 64 (by decide +kernel)
  have bucket_768 : ∀ k, 768 ≤ k → k < 832 → hSparseRowsPred k :=
    bucketSound 768 64 (by decide +kernel)
  have bound_704_832 : ∀ k, 704 ≤ k → k < 832 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 768
    · exact bucket_704 k hlo hk
    · exact bucket_768 k (by omega) hhi
  have bound_576_832 : ∀ k, 576 ≤ k → k < 832 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 704
    · exact bound_576_704 k hlo hk
    · exact bound_704_832 k (by omega) hhi
  have bound_384_832 : ∀ k, 384 ≤ k → k < 832 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 576
    · exact bound_384_576 k hlo hk
    · exact bound_576_832 k (by omega) hhi
  have bound_0_832 : ∀ k, 0 ≤ k → k < 832 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 384
    · exact bound_0_384 k hlo hk
    · exact bound_384_832 k (by omega) hhi
  have bucket_832 : ∀ k, 832 ≤ k → k < 896 → hSparseRowsPred k :=
    bucketSound 832 64 (by decide +kernel)
  have bucket_896 : ∀ k, 896 ≤ k → k < 960 → hSparseRowsPred k :=
    bucketSound 896 64 (by decide +kernel)
  have bucket_960 : ∀ k, 960 ≤ k → k < 1024 → hSparseRowsPred k :=
    bucketSound 960 64 (by decide +kernel)
  have bound_896_1024 : ∀ k, 896 ≤ k → k < 1024 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 960
    · exact bucket_896 k hlo hk
    · exact bucket_960 k (by omega) hhi
  have bound_832_1024 : ∀ k, 832 ≤ k → k < 1024 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 896
    · exact bucket_832 k hlo hk
    · exact bound_896_1024 k (by omega) hhi
  have bucket_1024 : ∀ k, 1024 ≤ k → k < 1088 → hSparseRowsPred k :=
    bucketSound 1024 64 (by decide +kernel)
  have bucket_1088 : ∀ k, 1088 ≤ k → k < 1152 → hSparseRowsPred k :=
    bucketSound 1088 64 (by decide +kernel)
  have bound_1024_1152 : ∀ k, 1024 ≤ k → k < 1152 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1088
    · exact bucket_1024 k hlo hk
    · exact bucket_1088 k (by omega) hhi
  have bucket_1152 : ∀ k, 1152 ≤ k → k < 1216 → hSparseRowsPred k :=
    bucketSound 1152 64 (by decide +kernel)
  have bucket_1216 : ∀ k, 1216 ≤ k → k < 1280 → hSparseRowsPred k :=
    bucketSound 1216 64 (by decide +kernel)
  have bound_1152_1280 : ∀ k, 1152 ≤ k → k < 1280 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1216
    · exact bucket_1152 k hlo hk
    · exact bucket_1216 k (by omega) hhi
  have bound_1024_1280 : ∀ k, 1024 ≤ k → k < 1280 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1152
    · exact bound_1024_1152 k hlo hk
    · exact bound_1152_1280 k (by omega) hhi
  have bound_832_1280 : ∀ k, 832 ≤ k → k < 1280 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1024
    · exact bound_832_1024 k hlo hk
    · exact bound_1024_1280 k (by omega) hhi
  have bucket_1280 : ∀ k, 1280 ≤ k → k < 1344 → hSparseRowsPred k :=
    bucketSound 1280 64 (by decide +kernel)
  have bucket_1344 : ∀ k, 1344 ≤ k → k < 1408 → hSparseRowsPred k :=
    bucketSound 1344 64 (by decide +kernel)
  have bucket_1408 : ∀ k, 1408 ≤ k → k < 1472 → hSparseRowsPred k :=
    bucketSound 1408 64 (by decide +kernel)
  have bound_1344_1472 : ∀ k, 1344 ≤ k → k < 1472 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1408
    · exact bucket_1344 k hlo hk
    · exact bucket_1408 k (by omega) hhi
  have bound_1280_1472 : ∀ k, 1280 ≤ k → k < 1472 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1344
    · exact bucket_1280 k hlo hk
    · exact bound_1344_1472 k (by omega) hhi
  have bucket_1472 : ∀ k, 1472 ≤ k → k < 1536 → hSparseRowsPred k :=
    bucketSound 1472 64 (by decide +kernel)
  have bucket_1536 : ∀ k, 1536 ≤ k → k < 1600 → hSparseRowsPred k :=
    bucketSound 1536 64 (by decide +kernel)
  have bound_1472_1600 : ∀ k, 1472 ≤ k → k < 1600 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1536
    · exact bucket_1472 k hlo hk
    · exact bucket_1536 k (by omega) hhi
  have bucket_1600 : ∀ k, 1600 ≤ k → k < 1664 → hSparseRowsPred k :=
    bucketSound 1600 64 (by decide +kernel)
  have bucket_1664 : ∀ k, 1664 ≤ k → k < 1728 → hSparseRowsPred k :=
    bucketSound 1664 64 (by decide +kernel)
  have bucket_1728 : ∀ k, 1728 ≤ k → k < 1741 → hSparseRowsPred k :=
    bucketSound 1728 13 (by decide +kernel)
  have bound_1664_1741 : ∀ k, 1664 ≤ k → k < 1741 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1728
    · exact bucket_1664 k hlo hk
    · exact bucket_1728 k (by omega) hhi
  have bound_1600_1741 : ∀ k, 1600 ≤ k → k < 1741 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1664
    · exact bucket_1600 k hlo hk
    · exact bound_1664_1741 k (by omega) hhi
  have bound_1472_1741 : ∀ k, 1472 ≤ k → k < 1741 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1600
    · exact bound_1472_1600 k hlo hk
    · exact bound_1600_1741 k (by omega) hhi
  have bound_1280_1741 : ∀ k, 1280 ≤ k → k < 1741 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1472
    · exact bound_1280_1472 k hlo hk
    · exact bound_1472_1741 k (by omega) hhi
  have bound_832_1741 : ∀ k, 832 ≤ k → k < 1741 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 1280
    · exact bound_832_1280 k hlo hk
    · exact bound_1280_1741 k (by omega) hhi
  have bound_0_1741 : ∀ k, 0 ≤ k → k < 1741 → hSparseRowsPred k := by
    intro k hlo hhi
    by_cases hk : k < 832
    · exact bound_0_832 k hlo hk
    · exact bound_832_1741 k (by omega) hhi
  intro k hk
  exact bound_0_1741 k (Nat.zero_le _) hk
theorem hSparseRows : ∀ k < sparseRows.length, ∀ e ∈ sparseRows.getD k [], e.1 < 128 := by
  intro k hk
  simpa only [hSparseRowsPred, stateAt_eq, edgeAt_eq, acceptAt_eq, sparseLabelsAt_eq] using hSparseRows_bounded k (by rw [hsparseCount] at hk; exact hk)
set_option maxRecDepth 12000 in
theorem hSparseDead : 1740 < sparseRows.length ∧ sparseRows.getD 1740 [] = [] ∧ ac.getD 1740 0 = 0 :=
  by decide +kernel
def hLumpCertificatePred (k : ℕ) : Prop := classOf k < quotient.length ∧
    acceptAt k = qAccept.getD (classOf k) 0 ∧
    ((((edgeAt k).map Prod.snd).map classOf).insertionSort (· ≤ ·)) =
      quotient.getD (classOf k) []
instance (k : ℕ) : Decidable (hLumpCertificatePred k) := by unfold hLumpCertificatePred; infer_instance
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 12000 in
theorem hLumpCertificate_bounded : ∀ k < 1741, hLumpCertificatePred k := by
  have bucket_0 : ∀ k, 0 ≤ k → k < 48 → hLumpCertificatePred k :=
    bucketSound 0 48 (by decide +kernel)
  have bucket_48 : ∀ k, 48 ≤ k → k < 96 → hLumpCertificatePred k :=
    bucketSound 48 48 (by decide +kernel)
  have bound_0_96 : ∀ k, 0 ≤ k → k < 96 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 48
    · exact bucket_0 k hlo hk
    · exact bucket_48 k (by omega) hhi
  have bucket_96 : ∀ k, 96 ≤ k → k < 144 → hLumpCertificatePred k :=
    bucketSound 96 48 (by decide +kernel)
  have bucket_144 : ∀ k, 144 ≤ k → k < 192 → hLumpCertificatePred k :=
    bucketSound 144 48 (by decide +kernel)
  have bound_96_192 : ∀ k, 96 ≤ k → k < 192 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 144
    · exact bucket_96 k hlo hk
    · exact bucket_144 k (by omega) hhi
  have bound_0_192 : ∀ k, 0 ≤ k → k < 192 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 96
    · exact bound_0_96 k hlo hk
    · exact bound_96_192 k (by omega) hhi
  have bucket_192 : ∀ k, 192 ≤ k → k < 240 → hLumpCertificatePred k :=
    bucketSound 192 48 (by decide +kernel)
  have bucket_240 : ∀ k, 240 ≤ k → k < 288 → hLumpCertificatePred k :=
    bucketSound 240 48 (by decide +kernel)
  have bound_192_288 : ∀ k, 192 ≤ k → k < 288 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 240
    · exact bucket_192 k hlo hk
    · exact bucket_240 k (by omega) hhi
  have bucket_288 : ∀ k, 288 ≤ k → k < 336 → hLumpCertificatePred k :=
    bucketSound 288 48 (by decide +kernel)
  have bucket_336 : ∀ k, 336 ≤ k → k < 384 → hLumpCertificatePred k :=
    bucketSound 336 48 (by decide +kernel)
  have bucket_384 : ∀ k, 384 ≤ k → k < 432 → hLumpCertificatePred k :=
    bucketSound 384 48 (by decide +kernel)
  have bound_336_432 : ∀ k, 336 ≤ k → k < 432 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 384
    · exact bucket_336 k hlo hk
    · exact bucket_384 k (by omega) hhi
  have bound_288_432 : ∀ k, 288 ≤ k → k < 432 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 336
    · exact bucket_288 k hlo hk
    · exact bound_336_432 k (by omega) hhi
  have bound_192_432 : ∀ k, 192 ≤ k → k < 432 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 288
    · exact bound_192_288 k hlo hk
    · exact bound_288_432 k (by omega) hhi
  have bound_0_432 : ∀ k, 0 ≤ k → k < 432 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 192
    · exact bound_0_192 k hlo hk
    · exact bound_192_432 k (by omega) hhi
  have bucket_432 : ∀ k, 432 ≤ k → k < 480 → hLumpCertificatePred k :=
    bucketSound 432 48 (by decide +kernel)
  have bucket_480 : ∀ k, 480 ≤ k → k < 528 → hLumpCertificatePred k :=
    bucketSound 480 48 (by decide +kernel)
  have bound_432_528 : ∀ k, 432 ≤ k → k < 528 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 480
    · exact bucket_432 k hlo hk
    · exact bucket_480 k (by omega) hhi
  have bucket_528 : ∀ k, 528 ≤ k → k < 576 → hLumpCertificatePred k :=
    bucketSound 528 48 (by decide +kernel)
  have bucket_576 : ∀ k, 576 ≤ k → k < 624 → hLumpCertificatePred k :=
    bucketSound 576 48 (by decide +kernel)
  have bound_528_624 : ∀ k, 528 ≤ k → k < 624 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 576
    · exact bucket_528 k hlo hk
    · exact bucket_576 k (by omega) hhi
  have bound_432_624 : ∀ k, 432 ≤ k → k < 624 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 528
    · exact bound_432_528 k hlo hk
    · exact bound_528_624 k (by omega) hhi
  have bucket_624 : ∀ k, 624 ≤ k → k < 672 → hLumpCertificatePred k :=
    bucketSound 624 48 (by decide +kernel)
  have bucket_672 : ∀ k, 672 ≤ k → k < 720 → hLumpCertificatePred k :=
    bucketSound 672 48 (by decide +kernel)
  have bound_624_720 : ∀ k, 624 ≤ k → k < 720 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 672
    · exact bucket_624 k hlo hk
    · exact bucket_672 k (by omega) hhi
  have bucket_720 : ∀ k, 720 ≤ k → k < 768 → hLumpCertificatePred k :=
    bucketSound 720 48 (by decide +kernel)
  have bucket_768 : ∀ k, 768 ≤ k → k < 816 → hLumpCertificatePred k :=
    bucketSound 768 48 (by decide +kernel)
  have bucket_816 : ∀ k, 816 ≤ k → k < 864 → hLumpCertificatePred k :=
    bucketSound 816 48 (by decide +kernel)
  have bound_768_864 : ∀ k, 768 ≤ k → k < 864 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 816
    · exact bucket_768 k hlo hk
    · exact bucket_816 k (by omega) hhi
  have bound_720_864 : ∀ k, 720 ≤ k → k < 864 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 768
    · exact bucket_720 k hlo hk
    · exact bound_768_864 k (by omega) hhi
  have bound_624_864 : ∀ k, 624 ≤ k → k < 864 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 720
    · exact bound_624_720 k hlo hk
    · exact bound_720_864 k (by omega) hhi
  have bound_432_864 : ∀ k, 432 ≤ k → k < 864 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 624
    · exact bound_432_624 k hlo hk
    · exact bound_624_864 k (by omega) hhi
  have bound_0_864 : ∀ k, 0 ≤ k → k < 864 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 432
    · exact bound_0_432 k hlo hk
    · exact bound_432_864 k (by omega) hhi
  have bucket_864 : ∀ k, 864 ≤ k → k < 912 → hLumpCertificatePred k :=
    bucketSound 864 48 (by decide +kernel)
  have bucket_912 : ∀ k, 912 ≤ k → k < 960 → hLumpCertificatePred k :=
    bucketSound 912 48 (by decide +kernel)
  have bound_864_960 : ∀ k, 864 ≤ k → k < 960 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 912
    · exact bucket_864 k hlo hk
    · exact bucket_912 k (by omega) hhi
  have bucket_960 : ∀ k, 960 ≤ k → k < 1008 → hLumpCertificatePred k :=
    bucketSound 960 48 (by decide +kernel)
  have bucket_1008 : ∀ k, 1008 ≤ k → k < 1056 → hLumpCertificatePred k :=
    bucketSound 1008 48 (by decide +kernel)
  have bound_960_1056 : ∀ k, 960 ≤ k → k < 1056 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 1008
    · exact bucket_960 k hlo hk
    · exact bucket_1008 k (by omega) hhi
  have bound_864_1056 : ∀ k, 864 ≤ k → k < 1056 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 960
    · exact bound_864_960 k hlo hk
    · exact bound_960_1056 k (by omega) hhi
  have bucket_1056 : ∀ k, 1056 ≤ k → k < 1104 → hLumpCertificatePred k :=
    bucketSound 1056 48 (by decide +kernel)
  have bucket_1104 : ∀ k, 1104 ≤ k → k < 1152 → hLumpCertificatePred k :=
    bucketSound 1104 48 (by decide +kernel)
  have bound_1056_1152 : ∀ k, 1056 ≤ k → k < 1152 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 1104
    · exact bucket_1056 k hlo hk
    · exact bucket_1104 k (by omega) hhi
  have bucket_1152 : ∀ k, 1152 ≤ k → k < 1200 → hLumpCertificatePred k :=
    bucketSound 1152 48 (by decide +kernel)
  have bucket_1200 : ∀ k, 1200 ≤ k → k < 1248 → hLumpCertificatePred k :=
    bucketSound 1200 48 (by decide +kernel)
  have bucket_1248 : ∀ k, 1248 ≤ k → k < 1296 → hLumpCertificatePred k :=
    bucketSound 1248 48 (by decide +kernel)
  have bound_1200_1296 : ∀ k, 1200 ≤ k → k < 1296 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 1248
    · exact bucket_1200 k hlo hk
    · exact bucket_1248 k (by omega) hhi
  have bound_1152_1296 : ∀ k, 1152 ≤ k → k < 1296 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 1200
    · exact bucket_1152 k hlo hk
    · exact bound_1200_1296 k (by omega) hhi
  have bound_1056_1296 : ∀ k, 1056 ≤ k → k < 1296 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 1152
    · exact bound_1056_1152 k hlo hk
    · exact bound_1152_1296 k (by omega) hhi
  have bound_864_1296 : ∀ k, 864 ≤ k → k < 1296 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 1056
    · exact bound_864_1056 k hlo hk
    · exact bound_1056_1296 k (by omega) hhi
  have bucket_1296 : ∀ k, 1296 ≤ k → k < 1344 → hLumpCertificatePred k :=
    bucketSound 1296 48 (by decide +kernel)
  have bucket_1344 : ∀ k, 1344 ≤ k → k < 1392 → hLumpCertificatePred k :=
    bucketSound 1344 48 (by decide +kernel)
  have bound_1296_1392 : ∀ k, 1296 ≤ k → k < 1392 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 1344
    · exact bucket_1296 k hlo hk
    · exact bucket_1344 k (by omega) hhi
  have bucket_1392 : ∀ k, 1392 ≤ k → k < 1440 → hLumpCertificatePred k :=
    bucketSound 1392 48 (by decide +kernel)
  have bucket_1440 : ∀ k, 1440 ≤ k → k < 1488 → hLumpCertificatePred k :=
    bucketSound 1440 48 (by decide +kernel)
  have bound_1392_1488 : ∀ k, 1392 ≤ k → k < 1488 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 1440
    · exact bucket_1392 k hlo hk
    · exact bucket_1440 k (by omega) hhi
  have bound_1296_1488 : ∀ k, 1296 ≤ k → k < 1488 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 1392
    · exact bound_1296_1392 k hlo hk
    · exact bound_1392_1488 k (by omega) hhi
  have bucket_1488 : ∀ k, 1488 ≤ k → k < 1536 → hLumpCertificatePred k :=
    bucketSound 1488 48 (by decide +kernel)
  have bucket_1536 : ∀ k, 1536 ≤ k → k < 1584 → hLumpCertificatePred k :=
    bucketSound 1536 48 (by decide +kernel)
  have bound_1488_1584 : ∀ k, 1488 ≤ k → k < 1584 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 1536
    · exact bucket_1488 k hlo hk
    · exact bucket_1536 k (by omega) hhi
  have bucket_1584 : ∀ k, 1584 ≤ k → k < 1632 → hLumpCertificatePred k :=
    bucketSound 1584 48 (by decide +kernel)
  have bucket_1632 : ∀ k, 1632 ≤ k → k < 1680 → hLumpCertificatePred k :=
    bucketSound 1632 48 (by decide +kernel)
  have bucket_1680 : ∀ k, 1680 ≤ k → k < 1728 → hLumpCertificatePred k :=
    bucketSound 1680 48 (by decide +kernel)
  have bucket_1728 : ∀ k, 1728 ≤ k → k < 1741 → hLumpCertificatePred k :=
    bucketSound 1728 13 (by decide +kernel)
  have bound_1680_1741 : ∀ k, 1680 ≤ k → k < 1741 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 1728
    · exact bucket_1680 k hlo hk
    · exact bucket_1728 k (by omega) hhi
  have bound_1632_1741 : ∀ k, 1632 ≤ k → k < 1741 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 1680
    · exact bucket_1632 k hlo hk
    · exact bound_1680_1741 k (by omega) hhi
  have bound_1584_1741 : ∀ k, 1584 ≤ k → k < 1741 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 1632
    · exact bucket_1584 k hlo hk
    · exact bound_1632_1741 k (by omega) hhi
  have bound_1488_1741 : ∀ k, 1488 ≤ k → k < 1741 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 1584
    · exact bound_1488_1584 k hlo hk
    · exact bound_1584_1741 k (by omega) hhi
  have bound_1296_1741 : ∀ k, 1296 ≤ k → k < 1741 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 1488
    · exact bound_1296_1488 k hlo hk
    · exact bound_1488_1741 k (by omega) hhi
  have bound_864_1741 : ∀ k, 864 ≤ k → k < 1741 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 1296
    · exact bound_864_1296 k hlo hk
    · exact bound_1296_1741 k (by omega) hhi
  have bound_0_1741 : ∀ k, 0 ≤ k → k < 1741 → hLumpCertificatePred k := by
    intro k hlo hhi
    by_cases hk : k < 864
    · exact bound_0_864 k hlo hk
    · exact bound_864_1741 k (by omega) hhi
  intro k hk
  exact bound_0_1741 k (Nat.zero_le _) hk
theorem hLumpCertificate : ∀ k < Xs.length, classOf k < quotient.length ∧
    ac.getD k 0 = qAccept.getD (classOf k) 0 ∧
    ((((sparseRows.getD k []).map Prod.snd).map classOf).insertionSort (· ≤ ·)) =
      quotient.getD (classOf k) [] := by
  intro k hk
  simpa only [hLumpCertificatePred, stateAt_eq, edgeAt_eq, acceptAt_eq, sparseLabelsAt_eq] using hLumpCertificate_bounded k (by rw [← hXsCount]; exact hk)
theorem hsLen : sparseTargets.length = Xs.length := by
  simpa [sparseTargets] using hsparseLength
theorem hsTargetsGet (k : ℕ) (hk : k < Xs.length) :
    sparseTargets.getD k [] = (sparseRows.getD k []).map Prod.snd := by
  have h := hk
  rw [← hsparseLength] at h
  simp [sparseTargets, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
theorem hiv : ∀ n ≤ 16, ∀ k < Xs.length, (iterV NX ac n).getD k 0 =
    (qValues.getD n []).getD (classOf k) 0 := by
  intro n hn k hk
  have heq : iterV NX ac n = iterV sparseTargets ac n := by
    unfold NX sparseTargets
    apply iter_sparse_eq
    · intro r hr
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
      have hi' : i < Xs.length := by rwa [hsparseLength] at hi
      rw [← List.getD_eq_getElem _ [] hi]
      exact hunique i hi'
    · intro r hr
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
      rw [← List.getD_eq_getElem _ [] hi]
      exact hSparseRows i hi
    · exact hSparseDead.2.1
    · exact hSparseDead.2.2
  rw [heq]
  have hl := iterV_lump sparseTargets ac quotient qAccept classOf
    (fun i hi => (hLumpCertificate i (by rwa [← hsLen])).1)
    (fun i hi j hj => by
      have hi' : i < Xs.length := by rwa [← hsLen]
      rw [hsTargetsGet i hi'] at hj
      obtain ⟨⟨g,j'⟩,he,hj'⟩ := List.mem_map.mp hj
      change j' = j at hj'
      subst j'
      have hg := hSparseRows i (by rwa [hsparseLength]) _ he
      have hiS : i < sparseRows.length := by rwa [hsparseLength]
      have hp : (g,j) ∈ sparseRows.getD i [] := he
      have hEq : (NX.getD i []).getD g 0 = j := by
        unfold NX
        rw [denseTable_getD (m := 128) (dead := 1740) hiS hg]
        unfold sparseDest
        rw [lookup_of_pair_mem (hunique i hi') hp, Option.getD_some]
      have hrow := hrowK i hi'
      have hg' : g < (NX.getD i []).length := by rw [hrow.1]; exact hg
      have hjx : j ∈ NX.getD i [] := by
        rw [← hEq, List.getD_eq_getElem _ _ hg']
        exact List.getElem_mem hg'
      rw [hsLen]
      exact hrow.2 j hjx)
    (fun i hi => (hLumpCertificate i (by rwa [← hsLen])).2.1)
    (fun i hi => by
      have hi' : i < Xs.length := by rwa [← hsLen]
      rw [hsTargetsGet i hi']
      exact (hLumpCertificate i hi').2.2)
  rw [hl n k (by rwa [hsLen]), qValuesAgree n hn]
theorem hClass0 : classOf 0 = 0 := by decide
theorem h0all : ∀ k < Ms.length, ∑ j ∈ Finset.range (7 + 1), cr j * ((iterV NX ac (9 + j)).getD k 0 : ℤ) = 0 := by
  intro k hk
  have hkX : k < Xs.length := by rwa [← hMsl]
  have h := h0P (classOf k) (hLumpCertificate k hkX).1
  rw [← h]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.1 hj
  rw [hiv (9 + j) (by omega) k hkX]
theorem hinitx : ∀ b < 0, ∑ j ∈ Finset.range (7 + 1), cr j * ((iterV NX ac (9 + b + j)).getD 0 0 : ℤ) = 0 := by
  intro b hb
  have h := hinitxP b hb
  rw [← h]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.1 hj
  rw [hiv (9 + b + j) (by omega) 0 hlen0K, hClass0]
theorem vv1 : (iterV NX ac 0).getD 0 0 = 8 := by
  rw [hiv 0 (by omega) 0 hlen0K, hClass0]
  exact vvP1
theorem vv2 : (iterV NX ac 1).getD 0 0 = 14 := by
  rw [hiv 1 (by omega) 0 hlen0K, hClass0]
  exact vvP2
theorem vv3 : (iterV NX ac 2).getD 0 0 = 36 := by
  rw [hiv 2 (by omega) 0 hlen0K, hClass0]
  exact vvP3
theorem vv4 : (iterV NX ac 3).getD 0 0 = 119 := by
  rw [hiv 3 (by omega) 0 hlen0K, hClass0]
  exact vvP4
theorem vv5 : (iterV NX ac 4).getD 0 0 = 297 := by
  rw [hiv 4 (by omega) 0 hlen0K, hClass0]
  exact vvP5
theorem vv6 : (iterV NX ac 5).getD 0 0 = 626 := by
  rw [hiv 5 (by omega) 0 hlen0K, hClass0]
  exact vvP6
theorem vv7 : (iterV NX ac 6).getD 0 0 = 1165 := by
  rw [hiv 6 (by omega) 0 hlen0K, hClass0]
  exact vvP7
theorem vv8 : (iterV NX ac 7).getD 0 0 = 1963 := by
  rw [hiv 7 (by omega) 0 hlen0K, hClass0]
  exact vvP8
theorem vv9 : (iterV NX ac 8).getD 0 0 = 3088 := by
  rw [hiv 8 (by omega) 0 hlen0K, hClass0]
  exact vvP9
theorem vv10 : (iterV NX ac 9).getD 0 0 = 4630 := by
  rw [hiv 9 (by omega) 0 hlen0K, hClass0]
  exact vvP10
theorem vv11 : (iterV NX ac 10).getD 0 0 = 6711 := by
  rw [hiv 10 (by omega) 0 hlen0K, hClass0]
  exact vvP11
theorem vv12 : (iterV NX ac 11).getD 0 0 = 9492 := by
  rw [hiv 11 (by omega) 0 hlen0K, hClass0]
  exact vvP12
theorem vv13 : (iterV NX ac 12).getD 0 0 = 13175 := by
  rw [hiv 12 (by omega) 0 hlen0K, hClass0]
  exact vvP13
theorem vv14 : (iterV NX ac 13).getD 0 0 = 18010 := by
  rw [hiv 13 (by omega) 0 hlen0K, hClass0]
  exact vvP14
theorem vv15 : (iterV NX ac 14).getD 0 0 = 24304 := by
  rw [hiv 14 (by omega) 0 hlen0K, hClass0]
  exact vvP15
theorem vv16 : (iterV NX ac 15).getD 0 0 = 32431 := by
  rw [hiv 15 (by omega) 0 hlen0K, hClass0]
  exact vvP16
def nbN (i j i' j' : ℕ) : Prop :=
  (i' = i ∧ (j' = j ∨ j' + 1 = j ∨ j' = j + 1)) ∨ (i' + 1 = i ∧ j' + 1 = j) ∨ (i' = i + 1 ∧ j' = j + 1)
instance (i j i' j' : ℕ) : Decidable (nbN i j i' j') := by unfold nbN; infer_instance
set_option maxHeartbeats 4000000 in
theorem nb_iff : ∀ i j i' j' : ℕ, nbN i j i' j' ↔ ((i' = i ∧ j' = j) ∨ ∃ d ∈ offs, (i' : ℤ) = i + d.1 ∧ (j' : ℤ) = j + d.2) := by
  intro i j i' j'; unfold nbN; simp only [offs, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  constructor <;> intro h <;> omega
theorem hoffs : ∀ d ∈ offs, d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1 := by
  decide
def toF (b : Bool) : Fin 2 := if b then 1 else 0
def ofF (x : Fin 2) : Bool := decide (x = 1)
theorem toF_lt : ∀ a b : Bool, toF a < toF b ↔ a < b := by decide
theorem toF_inj : ∀ a b : Bool, toF a = toF b ↔ a = b := by decide
def TT (n : ℕ) : Grid n ≃ (Fin 7 → Fin n → Fin 2) where
  toFun A := fun i j => toF (A i j)
  invFun B := fun i j => ofF (B i j)
  left_inv A := by
    funext i j
    have h : ∀ b : Bool, ofF (toF b) = b := by decide
    exact h (A i j)
  right_inv B := by
    funext i j
    have h : ∀ x : Fin 2, toF (ofF x) = x := by decide
    exact h (B i j)
theorem list_le_map : ∀ l l' : List Bool, l.map toF ≤ l'.map toF ↔ l ≤ l' := by
  intro l
  induction l with
  | nil => intro l'; cases l' <;> simp [le_iff_lt_or_eq, List.Lex]
  | cons x t ih =>
    intro l'
    cases l' with
    | nil => simp [le_iff_lt_or_eq, List.Lex]
    | cons y u =>
      simp only [List.map_cons]
      rw [cons_le_cons', cons_le_cons', ih, toF_lt, toF_inj]
theorem sorted_iff37 {n : ℕ} (A : Grid n) : IsSorted A ↔ SortedG true false (TT n A) := by
  unfold IsSorted SortedG row col
  simp only [if_true, Bool.false_eq_true, if_false, Monotone, Antitone]
  have e1 : ∀ i : Fin 7, List.ofFn ((TT n A) i) = (List.ofFn (A i)).map toF := by
    intro i; rw [List.map_ofFn]; rfl
  have e2 : ∀ j : Fin n, List.ofFn (fun i => (TT n A) i j) = (List.ofFn (fun i => A i j)).map toF := by
    intro j; rw [List.map_ofFn]; rfl
  simp only [e1, e2, list_le_map]
theorem near_iff {n : ℕ} (i i' : Fin 7) (j j' : Fin n) : Near i i' j j' ↔ nbN i.val j.val i'.val j'.val := by
  unfold Near nbN
  simp only [Fin.ext_iff]
theorem minArr_eq {n : ℕ} (A : Grid n) : TT n (minArray A) = minNbG nbN (TT n A) := by
  funext i j
  show toF (decide (∀ i' : Fin 7, ∀ j' : Fin n, Near i i' j j' → A i' j' = true)) = (Finset.univ.filter (fun p : Fin 7 × Fin n => nbN i j p.1 p.2)).inf (fun p => toF (A p.1 p.2))
  by_cases h : ∀ i' : Fin 7, ∀ j' : Fin n, Near i i' j j' → A i' j' = true
  · rw [decide_eq_true h]
    apply le_antisymm
    · apply Finset.le_inf
      intro p hp
      have hn := (near_iff i p.1 j p.2).2 (Finset.mem_filter.1 hp).2
      rw [h p.1 p.2 hn]
    · have : ∀ x : Fin 2, x ≤ toF true := by decide
      exact this _
  · rw [decide_eq_false h]
    push_neg at h
    obtain ⟨i', j', hn, hA⟩ := h
    have hA' : A i' j' = false := by simpa using hA
    apply le_antisymm
    · have : ∀ x : Fin 2, toF false ≤ x := by decide
      exact this _
    · have hh := Finset.inf_le (f := fun p : Fin 7 × Fin n => toF (A p.1 p.2)) (Finset.mem_filter.2 ⟨Finset.mem_univ (i', j'), (near_iff i i' j j').1 hn⟩ : (i', j') ∈ Finset.univ.filter (fun p : Fin 7 × Fin n => nbN i j p.1 p.2))
      simpa [hA'] using hh

open Classical in
theorem ha (n : ℕ) : a (n + 1) = (iterV NX ac n).getD 0 0 := by
  unfold a
  rw [card_equiv (TT (n + 1)) (fun A => IsSorted A) (fun B => SortedG true false B) (fun A => sorted_iff37 A) minArray (minNbG nbN) (fun A => minArr_eq A)]
  exact a_eq orc nbN nb_iff hoffs n (fun B => SortedG true false B) (fun B => Iff.rfl) Ms Xs NX ac hN hrow hv hlink hstep hacc 0 hlen0 hinit
theorem hrecI : ∀ b, 9 ≤ b → ∑ j ∈ Finset.range (7 + 1), cr j * ((iterV NX ac (b + j)).getD 0 0 : ℤ) = 0 := by
  intro b hb
  by_cases h : 9 ≤ b
  · obtain ⟨n, rfl⟩ : ∃ n, b = 9 + n := ⟨b - 9, by omega⟩
    exact rec_iterV Ms NX ac (2 ^ (6 + 1)) hN hrow 7 9 cr h0all n 0 hlen0
  · have := hinitx (b - 9) (by omega)
    rwa [show 9 + (b - 9) = b by omega] at this
theorem hrecA (m : ℕ) (hm : 9 ≤ m) : ∑ j ∈ Finset.range (7 + 1), cr j * (a (m + j + 1) : ℤ) = 0 := by
  have h := hrecI m hm
  have e : ∀ j, (iterV NX ac (m + j)).getD 0 0 = a (m + j + 1) := fun j => (ha (m + j)).symm
  simpa only [e] using h
theorem hrecB (n : ℕ) (hn : 16 < n) : ∑ j ∈ Finset.range (7 + 1), cc j * (a (n - j) : ℤ) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 + 1 := ⟨n - 7 - 1, by omega⟩
  have h := hrecA m (by omega)
  rw [← h, ← Finset.sum_range_reflect (fun j => cc j * (a (m + 7 + 1 - j) : ℤ)) (7 + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.1 hj
  have e1 : m + 7 + 1 - (7 + 1 - 1 - j) = m + j + 1 := by omega
  have e2 : cc (7 + 1 - 1 - j) = cr j := by simp [cr]
  rw [e1, e2]
theorem v1 : a 1 = 8 := (ha 0).trans vv1
theorem v2 : a 2 = 14 := (ha 1).trans vv2
theorem v3 : a 3 = 36 := (ha 2).trans vv3
theorem v4 : a 4 = 119 := (ha 3).trans vv4
theorem v5 : a 5 = 297 := (ha 4).trans vv5
theorem v6 : a 6 = 626 := (ha 5).trans vv6
theorem v7 : a 7 = 1165 := (ha 6).trans vv7
theorem v8 : a 8 = 1963 := (ha 7).trans vv8
theorem v9 : a 9 = 3088 := (ha 8).trans vv9
theorem v10 : a 10 = 4630 := (ha 9).trans vv10
theorem v11 : a 11 = 6711 := (ha 10).trans vv11
theorem v12 : a 12 = 9492 := (ha 11).trans vv12
theorem v13 : a 13 = 13175 := (ha 12).trans vv13
theorem v14 : a 14 = 18010 := (ha 13).trans vv14
theorem v15 : a 15 = 24304 := (ha 14).trans vv15
theorem v16 : a 16 = 32431 := (ha 15).trans vv16
noncomputable def bq (n : ℕ) : ℚ := if n = 0 then 0 else (a n : ℚ)
theorem hb_all : ∀ n, ∑ j ∈ Finset.range (7 + 1), (cc j : ℚ) * (if j ≤ n then bq (n - j) else 0) = if n ≤ 16 then pp n else 0 := by
  intro n
  by_cases hn : n ≤ 16
  · interval_cases n <;> simp [Finset.sum_range_succ, bq, cc, pp, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16] <;> norm_num
  · rw [if_neg hn]
    have h := congrArg (Int.cast : ℤ → ℚ) (hrecB n (by omega))
    push_cast at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [if_pos (by omega)]
    unfold bq
    rw [if_neg (by omega)]
open PowerSeries in
theorem gf_gen (b : ℕ → ℚ) (m q : ℕ) (d p : ℕ → ℚ) (D N : PowerSeries ℚ)
    (hD : D = ∑ j ∈ Finset.range (m + 1), C (d j) * X ^ j)
    (hN : N = ∑ j ∈ Finset.range (q + 1), C (p j) * X ^ j) (hD0 : d 0 ≠ 0) (hp : ∀ n, q < n → p n = 0)
    (hb : ∀ n, ∑ j ∈ Finset.range (m + 1), d j * (if j ≤ n then b (n - j) else 0) =
      if n ≤ q then p n else 0) :
    mk b = N * D⁻¹ := by
  have hc : constantCoeff D ≠ 0 := by
    rw [hD]
    simp only [map_sum, map_mul, map_pow, constantCoeff_C, constantCoeff_X]
    rw [Finset.sum_eq_single 0]
    · simpa using hD0
    · intro j _ hj; simp [hj]
    · intro h; exfalso; exact h (by simp)
  rw [eq_mul_inv_iff_mul_eq hc, hD, hN]
  ext n
  simp only [Finset.mul_sum, map_sum]
  have : ∀ j ∈ Finset.range (m + 1), coeff n (mk b * (C (d j) * X ^ j)) =
      d j * (if j ≤ n then b (n - j) else 0) := by
    intro j _
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
    simp
  rw [Finset.sum_congr rfl this, hb n]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single n]
  · by_cases h : n ≤ q
    · simp [h]
    · simp [h, hp n (by omega)]
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; simp at h; simp [hp n (by omega)]

theorem hrecQ : ∀ m : ℕ, 10 ≤ m → ∑ j ∈ Finset.range (7 + 1), (cr j : ℚ) * (a (m + j) : ℚ) = 0 := by
  intro m hm
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h := congrArg (Int.cast : ℤ → ℚ) (hrecA m' (by omega))
  push_cast at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  rw [show m' + 1 + j = m' + j + 1 by omega]
noncomputable def pf (n : ℕ) : ℚ := (1 / 720) * (n : ℚ) ^ 6 - (7 / 240) * (n : ℚ) ^ 5 + (107 / 144) * (n : ℚ) ^ 4 - (209 / 48) * (n : ℚ) ^ 3 + (1609 / 45) * (n : ℚ) ^ 2 + (1913 / 60) * (n : ℚ) - 813
theorem hpolyrec : ∀ m : ℕ, ∑ j ∈ Finset.range (7 + 1), (cr j : ℚ) * pf (m + j) = 0 := by
  intro m
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cr, cc, pf, List.getD]
  norm_num
  push_cast
  ring
theorem hpinit : ∀ k : ℕ, 9 < k → k < 9 + 1 + 7 → (a k : ℚ) = pf k := by
  intro k h1 h2
  interval_cases k <;> simp [pf, v10, v11, v12, v13, v14, v15, v16] <;> norm_num
theorem hpoly : ∀ n : ℕ, 9 < n → (a n : ℚ) = pf n :=
  poly_ind 7 9 10 (fun j => (cr j : ℚ)) (fun n => (a n : ℚ)) pf (by omega) hrecQ hpolyrec (by simp [cr, cc]) hpinit
open PowerSeries Finset in
theorem main_aux : (∀ n : ℕ, 9 < n → (a n : ℚ) = (1 / 720) * (n : ℚ) ^ 6 - (7 / 240) * (n : ℚ) ^ 5 +
      (107 / 144) * (n : ℚ) ^ 4 - (209 / 48) * (n : ℚ) ^ 3 + (1609 / 45) * (n : ℚ) ^ 2 +
      (1913 / 60) * (n : ℚ) - 813) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 7 =
      X * (8 - 42 * X + 106 * X ^ 2 - 119 * X ^ 3 + 10 * X ^ 4 + 108 * X ^ 5 - 123 * X ^ 6 +
        58 * X ^ 7 + 36 * X ^ 8 - 68 * X ^ 9 + 33 * X ^ 10 - 10 * X ^ 11 - 2 * X ^ 12 +
        10 * X ^ 13 - 3 * X ^ 14 - X ^ 15) ∧
    ∀ n : ℕ, 16 < n →
      (a n : ℤ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) +
        21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
  refine ⟨?_, ?_, ?_⟩
  · exact hpoly
  · have h : PowerSeries.mk bq = (X * (8 - 42 * X + 106 * X ^ 2 - 119 * X ^ 3 + 10 * X ^ 4 + 108 * X ^ 5 - 123 * X ^ 6 +
        58 * X ^ 7 + 36 * X ^ 8 - 68 * X ^ 9 + 33 * X ^ 10 - 10 * X ^ 11 - 2 * X ^ 12 +
        10 * X ^ 13 - 3 * X ^ 14 - X ^ 15)) * ((1 - X) ^ 7)⁻¹ := by
      apply gf_gen bq 7 16 (fun j => (cc j : ℚ)) pp
      · simp [Finset.sum_range_succ, cc, map_ofNat PowerSeries.C, map_neg]; ring
      · simp [Finset.sum_range_succ, pp, map_ofNat PowerSeries.C, map_neg]; ring
      · simp [cc]
      · intro n hn; unfold pp; rw [List.getD_eq_default _ _ (by simp; omega)]
      · exact hb_all
    rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)] at h
    exact h
  · intro n hn
    have h := hrecB n (by omega)
    simp [Finset.sum_range_succ, cc] at h
    push_cast
    linarith
end OMA.S_oeis_a220037

theorem OMA.solution : type_of% @OMA.S_oeis_a220037.main := OMA.S_oeis_a220037.main_aux