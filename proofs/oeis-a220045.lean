import OMAStatements.S_oeis_a220045
import Mathlib

namespace OMA.S_oeis_a220045
namespace K54
open Finset

abbrev CD (q Rp : ℕ) := Fin (q ^ (Rp + 1))

variable {q Rp : ℕ}

def q95 (c : CD q Rp) : Fin (Rp + 1) → Fin q := finFunctionFinEquiv.symm c

def q71 {α : Type} (x y : α → Fin q) : List α → Prop
  | [] => True
  | c :: t => x c < y c ∨ (x c = y c ∧ q71 x y t)

theorem q15 {α : Type} [LinearOrder α] (a b : α) (l m : List α) :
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

theorem q16 {α : Type} [LinearOrder α] (a b : α) (l m : List α) :
    a :: l ≤ b :: m ↔ a < b ∨ (a = b ∧ l ≤ m) := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq (a := l), q15]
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

theorem q34 {α : Type} (x y : α → Fin q) (l : List α) :
    (l.map x ≤ l.map y) ↔ q71 x y l := by
  induction l with
  | nil => simp [q71]
  | cons c t ih =>
    simp only [List.map_cons, q71]
    rw [q16, ih]

def lo (rd : Bool) (i : Fin Rp) : Fin (Rp + 1) := if rd then i.castSucc else i.succ
def hi (rd : Bool) (i : Fin Rp) : Fin (Rp + 1) := if rd then i.succ else i.castSucc

theorem q41 (rd : Bool) {L : ℕ} (B : Fin (Rp + 1) → Fin L → Fin q) :
    (if rd then Monotone (fun i => List.ofFn (B i)) else Antitone (fun i => List.ofFn (B i))) ↔
    ∀ i : Fin Rp, List.ofFn (B (lo rd i)) ≤ List.ofFn (B (hi rd i)) := by
  cases rd
  · simp only [Bool.false_eq_true, if_false, lo, hi]
    rw [Fin.antitone_iff_succ_le]
  · simp only [if_true, lo, hi]
    rw [Fin.monotone_iff_le_succ]

theorem q47 {L : ℕ} (s : Fin L → CD q Rp) (B : Fin (Rp + 1) → Fin L → Fin q)
    (hB : ∀ i j, B i j = q95 (s j) i) (x : Fin (Rp + 1)) :
    List.ofFn (B x) = (List.ofFn s).map (fun c => q95 c x) := by
  rw [List.map_ofFn]
  congr 1
  funext j
  exact hB x j

def q61 (cd : Bool) (c c' : CD q Rp) : Prop :=
  if cd then List.ofFn (q95 c) ≤ List.ofFn (q95 c') else List.ofFn (q95 c') ≤ List.ofFn (q95 c)

theorem q42 (cd : Bool) {L : ℕ} (s : Fin L → CD q Rp) (B : Fin (Rp + 1) → Fin L → Fin q)
    (hB : ∀ i j, B i j = q95 (s j) i) :
    (if cd then Monotone (fun j => List.ofFn (fun i => B i j))
      else Antitone (fun j => List.ofFn (fun i => B i j))) ↔
    List.IsChain (q61 cd) (List.ofFn s) := by
  have e : (fun j => List.ofFn (fun i => B i j)) = fun j => List.ofFn (q95 (s j)) := by
    funext j; congr 1; funext i; exact hB i j
  rw [e]
  have e2 : List.ofFn (fun j => List.ofFn (q95 (s j))) = (List.ofFn s).map (fun c => List.ofFn (q95 c)) := by
    rw [List.map_ofFn]; rfl
  cases cd
  · simp only [Bool.false_eq_true, if_false]
    rw [← List.sortedGE_ofFn_iff (f := fun j : Fin L => List.ofFn (q95 (s j))), List.sortedGE_iff_isChain, e2,
      List.isChain_map]
    rfl
  · simp only [if_true]
    rw [← List.sortedLE_ofFn_iff (f := fun j : Fin L => List.ofFn (q95 (s j))), List.sortedLE_iff_isChain, e2,
      List.isChain_map]
    rfl

-- masks
def q23 (l : List ℕ) : ℕ := l.foldr (fun k a => 2 ^ k ||| a) 0

theorem q1 (l : List ℕ) (j : ℕ) : (q23 l).testBit j = true ↔ j ∈ l := by
  induction l with
  | nil => simp [q23]
  | cons k l ih =>
    simp only [q23, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow]
    simp [eq_comm]

def q56 (rd : Bool) (c : CD q Rp) : ℕ :=
  q23 (((List.finRange Rp).filter (fun i => q95 c (lo rd i) = q95 c (hi rd i))).map Fin.val)

def q51 (rd : Bool) (c : CD q Rp) : ℕ :=
  q23 (((List.finRange Rp).filter (fun i => q95 c (hi rd i) < q95 c (lo rd i))).map Fin.val)

theorem q11 (rd : Bool) (c : CD q Rp) (j : ℕ) :
    (q56 rd c).testBit j = true ↔ ∃ i : Fin Rp, i.val = j ∧ q95 c (lo rd i) = q95 c (hi rd i) := by
  unfold q56
  rw [q1]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨a, h1, h2⟩; exact ⟨a, h2, h1⟩
  · rintro ⟨a, h1, h2⟩; exact ⟨a, h2, h1⟩

theorem q4 (rd : Bool) (c : CD q Rp) (j : ℕ) :
    (q51 rd c).testBit j = true ↔ ∃ i : Fin Rp, i.val = j ∧ q95 c (hi rd i) < q95 c (lo rd i) := by
  unfold q51
  rw [q1]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨a, h1, h2⟩; exact ⟨a, h2, h1⟩
  · rintro ⟨a, h1, h2⟩; exact ⟨a, h2, h1⟩

def q91 (rd : Bool) (fl : ℕ) (c : CD q Rp) : Prop := (fl &&& q51 rd c) = 0
instance (rd : Bool) (fl : ℕ) (c : CD q Rp) : Decidable (q91 rd fl c) := by unfold q91; infer_instance

def q62 (rd : Bool) (fl : ℕ) (c : CD q Rp) : ℕ := fl &&& q56 rd c

theorem q45 (rd : Bool) (fl : ℕ) (c : CD q Rp) :
    q91 rd fl c ↔ ∀ i : Fin Rp, fl.testBit i.val = true → ¬ (q95 c (hi rd i) < q95 c (lo rd i)) := by
  unfold q91
  constructor
  · intro h i hf hlt
    have : (fl &&& q51 rd c).testBit i.val = true := by
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hf, (q4 rd c i.val).2 ⟨i, rfl, hlt⟩⟩
    rw [h] at this
    simp at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_contra hne
    simp only [Bool.and_eq_true, ne_eq, Bool.not_eq_false] at hne
    obtain ⟨hj1, hj2⟩ := hne
    obtain ⟨i, rfl, hlt⟩ := (q4 rd c j).1 hj2
    exact h i hj1 hlt

theorem q8 (rd : Bool) (fl : ℕ) (c : CD q Rp) (j : ℕ) :
    (q62 rd fl c).testBit j = true ↔
      (fl.testBit j = true ∧ ∃ i : Fin Rp, i.val = j ∧ q95 c (lo rd i) = q95 c (hi rd i)) := by
  unfold q62
  rw [Nat.testBit_and, Bool.and_eq_true, q11]

def q48 (rd : Bool) (fl : ℕ) (u : List (CD q Rp)) : Prop :=
  ∀ i : Fin Rp, fl.testBit i.val = true → q71 (fun c => q95 c (lo rd i)) (fun c => q95 c (hi rd i)) u

theorem q18 (rd : Bool) (fl : ℕ) (c : CD q Rp) (u : List (CD q Rp)) :
    q48 rd fl (c :: u) ↔ q91 rd fl c ∧ q48 rd (q62 rd fl c) u := by
  rw [q45]
  unfold q48
  constructor
  · intro h
    refine ⟨fun i hf hlt => ?_, fun i hf => ?_⟩
    · have := h i hf
      simp only [q71] at this
      rcases this with h1 | ⟨h1, _⟩
      · exact absurd h1 (not_lt.2 hlt.le)
      · rw [h1] at hlt; exact lt_irrefl _ hlt
    · rw [q8] at hf
      obtain ⟨h1, i', hi', h2⟩ := hf
      have hii : i' = i := Fin.ext hi'
      subst hii
      have := h i' h1
      simp only [q71] at this
      rcases this with h3 | ⟨_, h3⟩
      · exact absurd h3 (by rw [h2]; exact lt_irrefl _)
      · exact h3
  · rintro ⟨h1, h2⟩ i hf
    simp only [q71]
    by_cases hlt : q95 c (lo rd i) < q95 c (hi rd i)
    · exact Or.inl hlt
    · have hle := h1 i hf
      have heq : q95 c (lo rd i) = q95 c (hi rd i) := le_antisymm (not_lt.1 hle) (not_lt.1 hlt)
      refine Or.inr ⟨heq, h2 i ?_⟩
      rw [q8]
      exact ⟨hf, i, rfl, heq⟩

-- windows
def Wn (p c n : Option (CD q Rp)) (k : ℤ) : Option (CD q Rp) :=
  if k = -1 then p else if k = 0 then c else if k = 1 then n else none

def q96 (p c n : Option (CD q Rp)) (i : Fin (Rp + 1)) (d : ℤ × ℤ) : Option (Fin q) :=
  (Wn p c n d.2).bind (fun c' =>
    if h : 0 ≤ (i : ℤ) + d.1 ∧ ((i : ℤ) + d.1).toNat < Rp + 1 then
      some (q95 c' ⟨((i : ℤ) + d.1).toNat, h.2⟩) else none)

variable [NeZero q]

def q69 (q93 : List (ℤ × ℤ)) (p : Option (CD q Rp)) (c : CD q Rp) (n : Option (CD q Rp))
    (i : Fin (Rp + 1)) : Fin q :=
  ((q93.filterMap (q96 p (some c) n i)).foldl min (q95 c i))

instance : NeZero (q ^ (Rp + 1)) := ⟨pow_ne_zero _ (NeZero.ne q)⟩

def wm (q93 : List (ℤ × ℤ)) (p : Option (CD q Rp)) (c : CD q Rp) (n : Option (CD q Rp)) : CD q Rp :=
  finFunctionFinEquiv (fun i : Fin (Rp + 1) => q69 q93 p c n i)

def q68 (q93 : List (ℤ × ℤ)) : Option (CD q Rp) → List (CD q Rp) → List (CD q Rp)
  | _, [] => []
  | p, c :: u => wm q93 p c u.head? :: q68 q93 (some c) u

abbrev ST (q Rp : ℕ) := Option (CD q Rp) × CD q Rp × ℕ

def q98 (rd : Bool) (t : ST q Rp) (c' : CD q Rp) : ST q Rp := (some t.2.1, c', q62 rd t.2.2 c')

def q76 (rd cd : Bool) (q93 : List (ℤ × ℤ)) : ST q Rp → List (CD q Rp) → List (CD q Rp) → Prop
  | t, [], m => m = [wm q93 t.1 t.2.1 none]
  | _, _ :: _, [] => False
  | t, c' :: u, g :: m' =>
      (q61 cd t.2.1 c' ∧ q91 rd t.2.2 c' ∧ wm q93 t.1 t.2.1 (some c') = g) ∧
        q76 rd cd q93 (q98 rd t c') u m'

theorem q32 (rd cd : Bool) (q93 : List (ℤ × ℤ)) (u : List (CD q Rp)) :
    ∀ (t : ST q Rp) (m : List (CD q Rp)), q76 rd cd q93 t u m ↔
      (List.IsChain (q61 cd) (t.2.1 :: u) ∧ q48 rd t.2.2 u ∧ q68 q93 t.1 (t.2.1 :: u) = m) := by
  induction u with
  | nil =>
    intro t m
    have h0 : q48 rd t.2.2 ([] : List (CD q Rp)) := fun i _ => trivial
    simp only [q76, q68, List.head?_nil, List.isChain_singleton, true_and, h0]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  | cons c' u ih =>
    intro t m
    cases m with
    | nil => simp [q76, q68]
    | cons g m' =>
      simp only [q76, ih, q98, List.isChain_cons_cons, q18, q68, List.cons.injEq, List.head?_cons]
      tauto

def E {n : ℕ} : (Fin (Rp + 1) → Fin n → Fin q) ≃ (Fin n → CD q Rp) :=
  (Equiv.piComm (fun _ _ => Fin q)).trans (Equiv.piCongrRight (fun _ => finFunctionFinEquiv))

theorem q77 {n : ℕ} (B : Fin (Rp + 1) → Fin n → Fin q) (i : Fin (Rp + 1)) (j : Fin n) :
    q95 (E B j) i = B i j := by
  simp [E, q95, Equiv.piCongrRight, Equiv.piComm]

def q53 (rd cd : Bool) {n : ℕ} (B : Fin (Rp + 1) → Fin n → Fin q) : Prop :=
  (if rd then Monotone (fun i => List.ofFn (B i)) else Antitone (fun i => List.ofFn (B i))) ∧
  (if cd then Monotone (fun j => List.ofFn (fun i => B i j))
      else Antitone (fun j => List.ofFn (fun i => B i j)))

def q70 (rd cd : Bool) (l : List (CD q Rp)) : Prop :=
  (∀ i : Fin Rp, q71 (fun c => q95 c (lo rd i)) (fun c => q95 c (hi rd i)) l) ∧
    List.IsChain (q61 cd) l

theorem q24 (rd cd : Bool) {n : ℕ} (B : Fin (Rp + 1) → Fin n → Fin q) :
    q53 rd cd B ↔ q70 rd cd (List.ofFn (E B)) := by
  have hB : ∀ i j, B i j = q95 (E B j) i := fun i j => (q77 B i j).symm
  unfold q53 q70
  rw [q41, q42 cd (E B) B hB]
  apply and_congr_left'
  apply forall_congr'
  intro i
  rw [q47 (E B) B hB, q47 (E B) B hB, q34]

def q79 {n : ℕ} (s : Fin n → CD q Rp) (k : ℤ) : Option (CD q Rp) :=
  if h : 0 ≤ k ∧ k.toNat < n then some (s ⟨k.toNat, h.2⟩) else none

theorem q12 {n : ℕ} (s : Fin n → CD q Rp) (k : ℤ) (c' : CD q Rp) :
    q79 s k = some c' ↔ ∃ j' : Fin n, (j' : ℤ) = k ∧ s j' = c' := by
  unfold q79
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

theorem q40 (p c n : Option (CD q Rp)) (i : Fin (Rp + 1)) (d : ℤ × ℤ) (x : Fin q) :
    q96 p c n i d = some x ↔
      ∃ c' : CD q Rp, Wn p c n d.2 = some c' ∧ ∃ i' : Fin (Rp + 1), (i' : ℤ) = i + d.1 ∧ x = q95 c' i' := by
  unfold q96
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

theorem q2 {α : Type} [LinearOrder α] (l : List α) (a : α) : l.foldl min a ≤ a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x l ih => exact le_trans (ih _) (min_le_left _ _)

theorem q3 {α : Type} [LinearOrder α] (l : List α) (a x : α) (h : x ∈ l) :
    l.foldl min a ≤ x := by
  induction l generalizing a with
  | nil => simp at h
  | cons y l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_trans (q2 _ _) (min_le_right _ _)
    · exact ih _ h

theorem q17 {α : Type} [LinearOrder α] (l : List α) (a b : α) (ha : b ≤ a)
    (h : ∀ x ∈ l, b ≤ x) : b ≤ l.foldl min a := by
  induction l generalizing a with
  | nil => exact ha
  | cons y l ih =>
    simp only [List.foldl_cons]
    exact ih _ (le_min ha (h y (List.mem_cons_self))) (fun x hx => h x (List.mem_cons_of_mem _ hx))

def q64 (nb : ℕ → ℕ → ℕ → ℕ → Prop) [∀ i j i' j', Decidable (nb i j i' j')] {r c : ℕ}
    (A : Fin r → Fin c → Fin q) : Fin r → Fin c → Fin q := fun i j =>
  ((Finset.univ : Finset (Fin r × Fin c)).filter (fun p => nb i j p.1 p.2)).inf (fun p => A p.1 p.2)

theorem q80 {n : ℕ} (s : Fin n → CD q Rp) (j : Fin n) (d : ℤ × ℤ)
    (hd : d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1) :
    Wn (q79 s ((j : ℤ) - 1)) (some (s j)) (q79 s ((j : ℤ) + 1)) d.2 = q79 s ((j : ℤ) + d.2) := by
  unfold Wn
  rcases hd with h | h | h
  · rw [if_pos h, h]; rfl
  · rw [if_neg (by omega), if_pos h, h]
    simp only [add_zero, q79]
    rw [dif_pos ⟨by omega, by have := j.2; omega⟩]
    congr 2
  · rw [if_neg (by omega), if_neg (by omega), if_pos h, h]

theorem q38 (q93 : List (ℤ × ℤ)) (nb : ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ i j i' j', Decidable (nb i j i' j')]
    (hnb : ∀ i j i' j' : ℕ, nb i j i' j' ↔
      ((i' = i ∧ j' = j) ∨ ∃ d ∈ q93, (i' : ℤ) = i + d.1 ∧ (j' : ℤ) = j + d.2))
    (q78 : ∀ d ∈ q93, d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1) {n : ℕ}
    (B : Fin (Rp + 1) → Fin n → Fin q) (i : Fin (Rp + 1)) (j : Fin n) :
    q64 nb B i j = q69 q93 (q79 (E B) ((j : ℤ) - 1)) (E B j) (q79 (E B) ((j : ℤ) + 1)) i := by
  unfold q64 q69
  rw [q77]
  apply le_antisymm
  · apply q17
    · have hm : (i, j) ∈ (Finset.univ : Finset (Fin (Rp + 1) × Fin n)).filter
          (fun p => nb (i : ℕ) (j : ℕ) p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (hnb _ _ _ _).2 (Or.inl ⟨rfl, rfl⟩)⟩
      exact Finset.inf_le (f := fun p : Fin (Rp + 1) × Fin n => B p.1 p.2) hm
    · intro x hx
      obtain ⟨d, hd, hx⟩ := List.mem_filterMap.1 hx
      obtain ⟨c', hc', i', hi', rfl⟩ := (q40 _ _ _ _ _ _).1 hx
      rw [q80 _ _ _ (q78 d hd)] at hc'
      obtain ⟨j', hj', rfl⟩ := (q12 _ _ _).1 hc'
      rw [q77]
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
      exact q2 _ _
    · apply q3
      apply List.mem_filterMap.2
      refine ⟨d, hd, (q40 _ _ _ _ _ _).2 ⟨E B p.2, ?_, p.1, by simpa using h1, (q77 B _ _).symm⟩⟩
      rw [q80 _ _ _ (q78 d hd)]
      exact (q12 _ _ _).2 ⟨p.2, by simpa using h2, rfl⟩

-- list-level outputs
theorem q13 (q93 : List (ℤ × ℤ)) (p : Option (CD q Rp)) (l : List (CD q Rp)) :
    (q68 q93 p l).length = l.length := by
  induction l generalizing p with
  | nil => rfl
  | cons c u ih => simp [q68, ih]

theorem q10 (q93 : List (ℤ × ℤ)) (l : List (CD q Rp)) :
    ∀ (p : Option (CD q Rp)) (j : ℕ) (hj : j < (q68 q93 p l).length),
      (q68 q93 p l)[j] = wm q93 (if j = 0 then p else l[j - 1]?)
        (l[j]'(by rwa [q13] at hj)) l[j + 1]? := by
  induction l with
  | nil => intro p j hj; simp [q68] at hj
  | cons c u ih =>
    intro p j hj
    cases j with
    | zero => cases u <;> simp [q68]
    | succ j =>
      simp only [q68, List.getElem_cons_succ]
      rw [ih (some c) j (by simpa [q68] using hj)]
      cases j with
      | zero => simp
      | succ j => simp

theorem q65 (q93 : List (ℤ × ℤ)) (p : Option (CD q Rp)) (c : CD q Rp) (n : Option (CD q Rp))
    (i : Fin (Rp + 1)) : q95 (wm q93 p c n) i = q69 q93 p c n i := by
  simp [q95, wm]

theorem q20?_colAt {n : ℕ} (s : Fin n → CD q Rp) (k : ℕ) :
    (List.ofFn s)[k]? = q79 s (k : ℤ) := by
  unfold q79
  by_cases h : k < n
  · rw [dif_pos ⟨by omega, by simpa using h⟩]
    simp [List.getElem?_ofFn, h]
  · rw [dif_neg (by simp; omega)]
    simp [h]

theorem q5 (q93 : List (ℤ × ℤ)) {n : ℕ} (s : Fin n → CD q Rp) (j : Fin n)
    (hj : (j : ℕ) < (q68 q93 none (List.ofFn s)).length) (i : Fin (Rp + 1)) :
    q95 ((q68 q93 none (List.ofFn s))[(j : ℕ)]) i =
      q69 q93 (q79 s ((j : ℤ) - 1)) (s j) (q79 s ((j : ℤ) + 1)) i := by
  rw [q10 q93 _ none j hj, q65]
  have e1 : (if (j : ℕ) = 0 then none else (List.ofFn s)[(j : ℕ) - 1]?) = q79 s ((j : ℤ) - 1) := by
    by_cases h0 : (j : ℕ) = 0
    · rw [if_pos h0]
      unfold q79
      rw [dif_neg (by omega)]
    · rw [if_neg h0, q20?_colAt]
      congr 1
      omega
  have e2 : (List.ofFn s)[(j : ℕ) + 1]? = q79 s ((j : ℤ) + 1) := by
    rw [q20?_colAt]
    congr 1
  have e3 : (List.ofFn s)[(j : ℕ)]'(by simpa using j.2) = s j := by simp
  rw [e1, e2, e3]

def q97 {n : ℕ} (m : List (CD q Rp)) : Fin (Rp + 1) → Fin n → Fin q :=
  fun i j => q95 (m.getD j 0) i

theorem q14 (q93 : List (ℤ × ℤ)) (nb : ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ i j i' j', Decidable (nb i j i' j')]
    (hnb : ∀ i j i' j' : ℕ, nb i j i' j' ↔
      ((i' = i ∧ j' = j) ∨ ∃ d ∈ q93, (i' : ℤ) = i + d.1 ∧ (j' : ℤ) = j + d.2))
    (q78 : ∀ d ∈ q93, d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1) {n : ℕ}
    (B : Fin (Rp + 1) → Fin n → Fin q) :
    q64 nb B = q97 (q68 q93 none (List.ofFn (E B))) := by
  funext i j
  have hj : (j : ℕ) < (q68 q93 none (List.ofFn (E B))).length := by
    rw [q13]; simp
  rw [q38 q93 nb hnb q78 B i j]
  unfold q97
  rw [List.getD_eq_getElem _ _ hj, q5 q93 (E B) j hj]

theorem q50 {n : ℕ} (m m' : List (CD q Rp)) (h1 : m.length = n) (h2 : m'.length = n)
    (h : (q97 m : Fin (Rp + 1) → Fin n → Fin q) = q97 m') : m = m' := by
  apply List.ext_getElem (by rw [h1, h2])
  intro j hj hj'
  have e : ∀ i : Fin (Rp + 1), q95 (m[j]) i = q95 (m'[j]) i := by
    intro i
    have := congrFun (congrFun h i) ⟨j, by omega⟩
    unfold q97 at this
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] at this
    exact this
  have : q95 (m[j]) = q95 (m'[j]) := funext e
  exact finFunctionFinEquiv.symm.injective this

theorem q52 (rd cd : Bool) (q93 : List (ℤ × ℤ)) (nb : ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ i j i' j', Decidable (nb i j i' j')]
    (hnb : ∀ i j i' j' : ℕ, nb i j i' j' ↔
      ((i' = i ∧ j' = j) ∨ ∃ d ∈ q93, (i' : ℤ) = i + d.1 ∧ (j' : ℤ) = j + d.2))
    (q78 : ∀ d ∈ q93, d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1) (n : ℕ)
    (P : (Fin (Rp + 1) → Fin n → Fin q) → Prop) [DecidablePred P]
    (hP : ∀ B, P B ↔ q53 rd cd B) :
    (((Finset.univ : Finset (Fin (Rp + 1) → Fin n → Fin q)).filter P).image (q64 nb)).card =
      Nat.card {m : List (CD q Rp) // m.length = n ∧
        ∃ l : List (CD q Rp), l.length = n ∧ q70 rd cd l ∧ q68 q93 none l = m} := by
  set S := (Finset.univ : Finset (Fin (Rp + 1) → Fin n → Fin q)).filter P with hS
  set g : (Fin (Rp + 1) → Fin n → Fin q) → List (CD q Rp) := fun B => q68 q93 none (List.ofFn (E B)) with hg
  have h1 : S.image (q64 nb) = (S.image g).image q97 := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro B _
    exact q14 q93 nb hnb q78 B
  rw [h1, Finset.card_image_of_injOn]
  · have : ∀ m : List (CD q Rp), (m.length = n ∧
        ∃ l : List (CD q Rp), l.length = n ∧ q70 rd cd l ∧ q68 q93 none l = m) ↔ m ∈ S.image g := by
      intro m
      rw [Finset.mem_image]
      constructor
      · rintro ⟨hm, l, hl, hgood, rfl⟩
        subst hl
        refine ⟨E.symm (fun j => l.get j), ?_, ?_⟩
        · rw [hS, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, (hP _).2 ?_⟩
          rw [q24]
          simpa using hgood
        · simp [hg]
      · rintro ⟨B, hB, rfl⟩
        refine ⟨by simp [hg, q13], List.ofFn (E B), by simp, ?_, rfl⟩
        have := (hP B).1 (Finset.mem_filter.1 hB).2
        rwa [q24] at this
    rw [Nat.card_congr (Equiv.subtypeEquivRight this)]
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  · intro m hm m' hm' h
    have l1 : ∀ x ∈ S.image g, x.length = n := by
      intro x hx
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.1 hx
      simp [hg, q13]
    exact q50 m m' (l1 m hm) (l1 m' hm') h

instance (cd : Bool) (c c' : CD q Rp) : Decidable (q61 cd c c') := by unfold q61; infer_instance

def q92 (rd cd : Bool) (q93 : List (ℤ × ℤ)) (t : ST q Rp) (m : List (CD q Rp)) : Prop :=
  ∃ u, q76 rd cd q93 t u m

theorem q37 (rd cd : Bool) (q93 : List (ℤ × ℤ)) (t : ST q Rp) : ¬ q92 rd cd q93 t [] := by
  rintro ⟨u, h⟩
  cases u with
  | nil => simp [q76] at h
  | cons c' u => simp [q76] at h

theorem q21 (rd cd : Bool) (q93 : List (ℤ × ℤ)) (t : ST q Rp) (g : CD q Rp) :
    q92 rd cd q93 t [g] ↔ wm q93 t.1 t.2.1 none = g := by
  constructor
  · rintro ⟨u, h⟩
    cases u with
    | nil => simp only [q76, List.cons.injEq, and_true] at h; exact h.symm
    | cons c' u =>
      simp only [q76] at h
      exact absurd ⟨u, h.2⟩ (q37 _ _ _ _)
  · intro h
    exact ⟨[], by simp [q76, h]⟩

theorem q29 (rd cd : Bool) (q93 : List (ℤ × ℤ)) (t : ST q Rp) (g h : CD q Rp) (m : List (CD q Rp)) :
    q92 rd cd q93 t (g :: h :: m) ↔ ∃ c', q61 cd t.2.1 c' ∧ q91 rd t.2.2 c' ∧
      wm q93 t.1 t.2.1 (some c') = g ∧ q92 rd cd q93 (q98 rd t c') (h :: m) := by
  constructor
  · rintro ⟨u, hu⟩
    cases u with
    | nil => simp [q76] at hu
    | cons c' u =>
      simp only [q76] at hu
      exact ⟨c', hu.1.1, hu.1.2.1, hu.1.2.2, u, hu.2⟩
  · rintro ⟨c', h1, h2, h3, u, hu⟩
    exact ⟨c' :: u, by simp only [q76]; exact ⟨⟨h1, h2, h3⟩, hu⟩⟩

def q87 (rd : Bool) (c0 : CD q Rp) : ST q Rp := (none, c0, q62 rd (2 ^ Rp - 1) c0)

theorem q28 (rd cd : Bool) (q93 : List (ℤ × ℤ)) (n : ℕ) (m : List (CD q Rp)) :
    (m.length = n + 1 ∧ ∃ l : List (CD q Rp), l.length = n + 1 ∧ q70 rd cd l ∧ q68 q93 none l = m) ↔
    (m.length = n + 1 ∧ ∃ c0, q91 rd (2 ^ Rp - 1) c0 ∧ q92 rd cd q93 (q87 rd c0) m) := by
  apply and_congr_right
  intro hm
  constructor
  · rintro ⟨l, hl, ⟨hlex, hch⟩, hout⟩
    cases l with
    | nil => simp at hl
    | cons c0 u =>
      have hlr : q48 rd (2 ^ Rp - 1) (c0 :: u) := by
        intro i _
        exact hlex i
      rw [q18] at hlr
      refine ⟨c0, hlr.1, u, ?_⟩
      rw [q32]
      exact ⟨hch, hlr.2, hout⟩
  · rintro ⟨c0, hok, u, hu⟩
    rw [q32] at hu
    obtain ⟨hch, hlr, hout⟩ := hu
    refine ⟨c0 :: u, ?_, ⟨?_, hch⟩, hout⟩
    · rw [← hout] at hm
      simpa [q13] using hm
    · have : q48 rd (2 ^ Rp - 1) (c0 :: u) := by
        rw [q18]; exact ⟨hok, hlr⟩
      intro i
      refine this i ?_
      rw [Nat.testBit_two_pow_sub_one]
      simp

def q90 (p : Option (CD q Rp)) : ℕ := p.elim (q ^ (Rp + 1)) Fin.val

def q99 (t : ST q Rp) : ℕ := t.2.2 + 2 ^ Rp * (t.2.1.val + q ^ (Rp + 1) * q90 t.1)

theorem q55 (t t' : ST q Rp) (h1 : t.2.2 < 2 ^ Rp) (h2 : t'.2.2 < 2 ^ Rp)
    (h : q99 t = q99 t') : t = t' := by
  obtain ⟨p, c, fl⟩ := t
  obtain ⟨p', c', fl'⟩ := t'
  simp only [q99] at h h1 h2
  have hF : 0 < 2 ^ Rp := by positivity
  have hM : 0 < q ^ (Rp + 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (NeZero.ne q))
  have e1 : fl = fl' := by
    have := congrArg (· % 2 ^ Rp) h
    simp only [Nat.add_mul_mod_self_left] at this
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
  subst e1
  have h3 : c.val + q ^ (Rp + 1) * q90 p = c'.val + q ^ (Rp + 1) * q90 p' := by
    have := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_left hF this
  have e2 : c = c' := by
    have := congrArg (· % q ^ (Rp + 1)) h3
    simp only [Nat.add_mul_mod_self_left] at this
    rw [Nat.mod_eq_of_lt c.2, Nat.mod_eq_of_lt c'.2] at this
    exact Fin.ext this
  subst e2
  have h4 : q90 p = q90 p' := by
    have := Nat.add_left_cancel h3
    exact Nat.eq_of_mul_eq_mul_left hM this
  have e3 : p = p' := by
    cases p with
    | none =>
      cases p' with
      | none => rfl
      | some x => simp only [q90, Option.elim] at h4; have := x.2; omega
    | some x =>
      cases p' with
      | none => simp only [q90, Option.elim] at h4; have := x.2; omega
      | some y => simp only [q90, Option.elim] at h4; exact congrArg some (Fin.ext h4)
  rw [e3]

def q74 (q Rp : ℕ) : List (ST q Rp) :=
  (none :: (List.finRange (q ^ (Rp + 1))).map some).flatMap (fun p =>
    (List.finRange (q ^ (Rp + 1))).flatMap (fun c => (List.range (2 ^ Rp)).map (fun fl => (p, c, fl))))

theorem q35 (t : ST q Rp) (h : t.2.2 < 2 ^ Rp) : t ∈ q74 q Rp := by
  obtain ⟨p, c, fl⟩ := t
  simp only [q74, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_finRange, List.mem_range,
    Prod.mk.injEq]
  refine ⟨p, ?_, c, trivial, fl, h, rfl, rfl, rfl⟩
  cases p with
  | none => exact Or.inl rfl
  | some x => exact Or.inr ⟨x, trivial, rfl⟩

theorem q43 (t : ST q Rp) (h : t ∈ q74 q Rp) : t.2.2 < 2 ^ Rp := by
  obtain ⟨p, c, fl⟩ := t
  simp only [q74, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at h
  obtain ⟨_, _, _, _, fl', hfl, _, _, rfl⟩ := h
  exact hfl

theorem q36 (rd : Bool) (fl : ℕ) (c : CD q Rp) (h : fl < 2 ^ Rp) : q62 rd fl c < 2 ^ Rp :=
  lt_of_le_of_lt Nat.and_le_left h

def q73 (q Rp : ℕ) [NeZero q] (rd cd : Bool) (q93 : List (ℤ × ℤ)) (X : ℕ) : List (ℕ × ℕ) :=
  (q74 q Rp).flatMap (fun t => if X.testBit (q99 t) then
    (List.finRange (q ^ (Rp + 1))).filterMap (fun c' =>
      if q61 cd t.2.1 c' ∧ q91 rd t.2.2 c' then
        some ((wm q93 t.1 t.2.1 (some c')).val, q99 (q98 rd t c')) else none) else [])

theorem q26 (rd cd : Bool) (q93 : List (ℤ × ℤ)) (X g k : ℕ) :
    (g, k) ∈ q73 q Rp rd cd q93 X ↔ ∃ t : ST q Rp, t.2.2 < 2 ^ Rp ∧ X.testBit (q99 t) = true ∧
      ∃ c', q61 cd t.2.1 c' ∧ q91 rd t.2.2 c' ∧ (wm q93 t.1 t.2.1 (some c')).val = g ∧
        q99 (q98 rd t c') = k := by
  unfold q73
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨t, ht, h⟩
    split_ifs at h with hb
    · rw [List.mem_filterMap] at h
      obtain ⟨c', _, h⟩ := h
      split_ifs at h with hc
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨t, q43 t ht, hb, c', hc.1, hc.2, h.1, h.2⟩
    · simp at h
  · rintro ⟨t, hfl, hb, c', h1, h2, h3, h4⟩
    refine ⟨t, q35 t hfl, ?_⟩
    rw [if_pos hb, List.mem_filterMap]
    exact ⟨c', List.mem_finRange _, by rw [if_pos ⟨h1, h2⟩, h3, h4]⟩

def q57 (ps : List (ℕ × ℕ)) (g : ℕ) : ℕ :=
  q23 (ps.filterMap (fun x => if x.1 = g then some x.2 else none))

theorem q7 (ps : List (ℕ × ℕ)) (g k : ℕ) :
    (q57 ps g).testBit k = true ↔ (g, k) ∈ ps := by
  unfold q57
  rw [q1, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    split_ifs at h with hg
    · simp only [Option.some.injEq] at h
      obtain ⟨a, b⟩ := x
      simp only at hg h
      subst hg; subst h
      exact hx
  · intro h
    exact ⟨(g, k), h, by simp⟩

def q30 (q Rp : ℕ) [NeZero q] (rd cd : Bool) (q93 : List (ℤ × ℤ)) (X : ℕ) : List ℕ :=
  let ps := q73 q Rp rd cd q93 X
  (List.range (q ^ (Rp + 1))).map (q57 ps)

theorem q9 (rd cd : Bool) (q93 : List (ℤ × ℤ)) (X : ℕ) (g : CD q Rp) :
    (q30 q Rp rd cd q93 X).getD g.val 0 = q57 (q73 q Rp rd cd q93 X) g.val := by
  unfold q30
  simp [List.getD_eq_getElem?_getD, List.getElem?_range, g.2]

theorem q39 (rd cd : Bool) (q93 : List (ℤ × ℤ)) (X Y : ℕ) (g : CD q Rp)
    (hY : (q30 q Rp rd cd q93 X).getD g.val 0 = Y) (t' : ST q Rp) (ht' : t'.2.2 < 2 ^ Rp) :
    Y.testBit (q99 t') = true ↔ ∃ t : ST q Rp, t.2.2 < 2 ^ Rp ∧ X.testBit (q99 t) = true ∧
      ∃ c', q61 cd t.2.1 c' ∧ q91 rd t.2.2 c' ∧ wm q93 t.1 t.2.1 (some c') = g ∧ t' = q98 rd t c' := by
  rw [← hY, q9, q7, q26]
  constructor
  · rintro ⟨t, h1, h2, c', h3, h4, h5, h6⟩
    refine ⟨t, h1, h2, c', h3, h4, Fin.ext h5, ?_⟩
    exact (q55 _ _ (q36 _ _ _ h1) ht' h6).symm
  · rintro ⟨t, h1, h2, c', h3, h4, h5, h6⟩
    exact ⟨t, h1, h2, c', h3, h4, by rw [h5], by rw [h6]⟩

def q22 (q Rp : ℕ) [NeZero q] (q93 : List (ℤ × ℤ)) (X : ℕ) : List ℕ :=
  ((q74 q Rp).filter (fun t => X.testBit (q99 t))).map (fun t => (wm q93 t.1 t.2.1 none).val)

theorem q6 (q93 : List (ℤ × ℤ)) (X : ℕ) (g : CD q Rp) :
    g.val ∈ q22 q Rp q93 X ↔ ∃ t : ST q Rp, t.2.2 < 2 ^ Rp ∧ X.testBit (q99 t) = true ∧
      wm q93 t.1 t.2.1 none = g := by
  unfold q22
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ⟨ht, hb⟩, h⟩
    exact ⟨t, q43 t ht, hb, Fin.ext h⟩
  · rintro ⟨t, h1, h2, h3⟩
    exact ⟨t, ⟨q35 t h1, h2⟩, by rw [h3]⟩

def q59 (q Rp : ℕ) [NeZero q] (q93 : List (ℤ × ℤ)) (X : ℕ) : ℕ :=
  (Finset.univ.filter (fun g : CD q Rp => g.val ∈ q22 q Rp q93 X)).card

def PK (q Rp : ℕ) [NeZero q] (rd cd : Bool) (q93 : List (ℤ × ℤ)) (X : ℕ) (m : List (CD q Rp)) : Prop :=
  ∃ t : ST q Rp, t.2.2 < 2 ^ Rp ∧ X.testBit (q99 t) = true ∧ q92 rd cd q93 t m

theorem q54 (rd cd : Bool) (q93 : List (ℤ × ℤ)) (X Y : ℕ) (g h : CD q Rp) (m : List (CD q Rp))
    (hY : (q30 q Rp rd cd q93 X).getD g.val 0 = Y) :
    PK q Rp rd cd q93 X (g :: h :: m) ↔ PK q Rp rd cd q93 Y (h :: m) := by
  constructor
  · rintro ⟨t, h1, h2, hl⟩
    rw [q29] at hl
    obtain ⟨c', c1, c2, c3, hl⟩ := hl
    refine ⟨q98 rd t c', q36 _ _ _ h1, ?_, hl⟩
    rw [q39 rd cd q93 X Y g hY _ (q36 _ _ _ h1)]
    exact ⟨t, h1, h2, c', c1, c2, c3, rfl⟩
  · rintro ⟨t', h1, h2, hl⟩
    rw [q39 rd cd q93 X Y g hY _ h1] at h2
    obtain ⟨t, t1, t2, c', c1, c2, c3, rfl⟩ := h2
    refine ⟨t, t1, t2, ?_⟩
    rw [q29]
    exact ⟨c', c1, c2, c3, hl⟩

theorem q27 (rd cd : Bool) (q93 : List (ℤ × ℤ)) (X : ℕ) (g : CD q Rp) :
    PK q Rp rd cd q93 X [g] ↔ g.val ∈ q22 q Rp q93 X := by
  rw [q6]
  constructor
  · rintro ⟨t, h1, h2, hl⟩
    exact ⟨t, h1, h2, (q21 _ _ _ _ _).1 hl⟩
  · rintro ⟨t, h1, h2, h3⟩
    exact ⟨t, h1, h2, (q21 _ _ _ _ _).2 h3⟩

instance q58 (C : Type) [Fintype C] (n : ℕ) (P : List C → Prop) :
    Finite {l : List C // l.length = n ∧ P l} := by
  have : Finite {l : List C // l.length = n} := inferInstanceAs (Finite (List.Vector C n))
  exact Finite.of_injective (fun x : {l : List C // l.length = n ∧ P l} =>
    (⟨x.1, x.2.1⟩ : {l : List C // l.length = n})) (fun x y h => by
    simp only [Subtype.mk.injEq] at h
    exact Subtype.ext h)

theorem q31 {C : Type} [Fintype C] (n : ℕ) (P : List C → Prop) (Q : C → List C → Prop)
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

def q75 (NX : List (List ℕ)) (v : List ℕ) : List ℕ :=
  NX.map (fun row => (row.map (fun j => v.getD j 0)).sum)

def q72 (NX : List (List ℕ)) (ac : List ℕ) : ℕ → List ℕ
  | 0 => ac
  | n + 1 => q75 NX (q72 NX ac n)

theorem q19 (f : ℕ → ℕ) (row : List ℕ) :
    (row.map f).sum = ∑ i ∈ Finset.range row.length, f (row.getD i 0) := by
  induction row with
  | nil => simp
  | cons a row ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Finset.sum_range_succ', ih]
    simp [add_comm]

theorem q25 (NX : List (List ℕ)) (ac : List ℕ) (n k : ℕ) (hk : k < NX.length) :
    (q72 NX ac (n + 1)).getD k 0 = ((NX.getD k []).map (fun j => (q72 NX ac n).getD j 0)).sum := by
  simp [q72, q75, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]

theorem q44 (rd cd : Bool) (q93 : List (ℤ × ℤ)) (Ms : List ℕ) (NX : List (List ℕ)) (ac : List ℕ)
    (hN : NX.length = Ms.length)
    (q88 : ∀ k < Ms.length, (NX.getD k []).length = q ^ (Rp + 1) ∧ ∀ j ∈ NX.getD k [], j < Ms.length)
    (q86 : ∀ k < Ms.length, q30 q Rp rd cd q93 (Ms.getD k 0) =
      (NX.getD k []).map (fun j => Ms.getD j 0))
    (q94 : ∀ k < Ms.length, ac.getD k 0 = q59 q Rp q93 (Ms.getD k 0)) :
    ∀ (n k : ℕ), k < Ms.length →
      Nat.card {m : List (CD q Rp) // m.length = n + 1 ∧ PK q Rp rd cd q93 (Ms.getD k 0) m} =
        (q72 NX ac n).getD k 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    simp only [q72]
    rw [q94 k hk]
    have e : {m : List (CD q Rp) // m.length = 0 + 1 ∧ PK q Rp rd cd q93 (Ms.getD k 0) m} ≃
        {g : CD q Rp // g.val ∈ q22 q Rp q93 (Ms.getD k 0)} :=
      { toFun := fun x => match x with
          | ⟨[], hl, _⟩ => absurd hl (by simp)
          | ⟨[g], _, hp⟩ => ⟨g, (q27 _ _ _ _ _).1 hp⟩
          | ⟨_ :: _ :: _, hl, _⟩ => absurd hl (by simp)
        invFun := fun g => ⟨[g.1], by simp, (q27 _ _ _ _ _).2 g.2⟩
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
    obtain ⟨hlen, hlt⟩ := q88 k hk
    rw [q31 n (PK q Rp rd cd q93 (Ms.getD k 0))
      (fun g m' => PK q Rp rd cd q93 (Ms.getD ((NX.getD k []).getD g.val 0) 0) m')]
    · rw [q25 NX ac n k hk', q19, hlen]
      rw [← Fin.sum_univ_eq_sum_range (fun i => (q72 NX ac n).getD ((NX.getD k []).getD i 0) 0)]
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
        apply q54 rd cd q93 _ _ g h m
        have hg : g.val < (NX.getD k []).length := by rw [hlen]; exact g.2
        rw [q86 k hk, List.getD_eq_getElem _ _ (by simpa using hg), List.getElem_map,
          List.getD_eq_getElem _ _ hg]

def q46 (q Rp : ℕ) [NeZero q] (rd : Bool) : ℕ :=
  q23 (((List.finRange (q ^ (Rp + 1))).filter (fun c0 => decide (q91 rd (2 ^ Rp - 1) c0))).map
    (fun c0 => q99 (q87 rd c0)))

theorem q49 (rd cd : Bool) (q93 : List (ℤ × ℤ)) (m : List (CD q Rp)) :
    PK q Rp rd cd q93 (q46 q Rp rd) m ↔ ∃ c0, q91 rd (2 ^ Rp - 1) c0 ∧ q92 rd cd q93 (q87 rd c0) m := by
  constructor
  · rintro ⟨t, h1, h2, hl⟩
    unfold q46 at h2
    rw [q1, List.mem_map] at h2
    obtain ⟨c0, hc0, he⟩ := h2
    rw [List.mem_filter] at hc0
    have := q55 _ _ (q36 _ _ _ (by
      have : 2 ^ Rp - 1 < 2 ^ Rp := Nat.sub_lt (by positivity) one_pos
      exact this)) h1 he
    subst this
    exact ⟨c0, by simpa using hc0.2, hl⟩
  · rintro ⟨c0, hok, hl⟩
    have hlt : 2 ^ Rp - 1 < 2 ^ Rp := Nat.sub_lt (by positivity) one_pos
    refine ⟨q87 rd c0, q36 _ _ _ hlt, ?_, hl⟩
    unfold q46
    rw [q1, List.mem_map]
    exact ⟨c0, List.mem_filter.2 ⟨List.mem_finRange _, by simpa using hok⟩, rfl⟩

theorem q89 (rd cd : Bool) (q93 : List (ℤ × ℤ)) (nb : ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ i j i' j', Decidable (nb i j i' j')]
    (hnb : ∀ i j i' j' : ℕ, nb i j i' j' ↔
      ((i' = i ∧ j' = j) ∨ ∃ d ∈ q93, (i' : ℤ) = i + d.1 ∧ (j' : ℤ) = j + d.2))
    (q78 : ∀ d ∈ q93, d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1) (n : ℕ)
    (P : (Fin (Rp + 1) → Fin (n + 1) → Fin q) → Prop) [DecidablePred P]
    (hP : ∀ B, P B ↔ q53 rd cd B)
    (Ms : List ℕ) (NX : List (List ℕ)) (ac : List ℕ)
    (hN : NX.length = Ms.length)
    (q88 : ∀ k < Ms.length, (NX.getD k []).length = q ^ (Rp + 1) ∧ ∀ j ∈ NX.getD k [], j < Ms.length)
    (q86 : ∀ k < Ms.length, q30 q Rp rd cd q93 (Ms.getD k 0) =
      (NX.getD k []).map (fun j => Ms.getD j 0))
    (q94 : ∀ k < Ms.length, ac.getD k 0 = q59 q Rp q93 (Ms.getD k 0))
    (k0 : ℕ) (hk0 : k0 < Ms.length) (q81 : Ms.getD k0 0 = q46 q Rp rd) :
    (((Finset.univ : Finset (Fin (Rp + 1) → Fin (n + 1) → Fin q)).filter P).image (q64 nb)).card =
      (q72 NX ac n).getD k0 0 := by
  rw [q52 rd cd q93 nb hnb q78 (n + 1) P hP, ← q44 rd cd q93 Ms NX ac hN q88 q86 q94 n k0 hk0]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro m
  rw [q28, q81, q49]

theorem q33 (Ms : List ℕ) (NX : List (List ℕ)) (ac : List ℕ) (M : ℕ)
    (hN : NX.length = Ms.length)
    (q88 : ∀ k < Ms.length, (NX.getD k []).length = M ∧ ∀ j ∈ NX.getD k [], j < Ms.length)
    (m n0 : ℕ) (c : ℕ → ℤ)
    (h0 : ∀ k < Ms.length, ∑ j ∈ Finset.range (m + 1), c j * ((q72 NX ac (n0 + j)).getD k 0 : ℤ) = 0) :
    ∀ n, ∀ k < Ms.length, ∑ j ∈ Finset.range (m + 1), c j * ((q72 NX ac (n0 + n + j)).getD k 0 : ℤ) = 0 := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    intro k hk
    have hk' : k < NX.length := by rw [hN]; exact hk
    have e : ∀ j, ((q72 NX ac (n0 + (n + 1) + j)).getD k 0 : ℤ) =
        ∑ i ∈ Finset.range (NX.getD k []).length,
          ((q72 NX ac (n0 + n + j)).getD ((NX.getD k []).getD i 0) 0 : ℤ) := by
      intro j
      rw [show n0 + (n + 1) + j = (n0 + n + j) + 1 by omega, q25 NX ac _ k hk', q19]
      push_cast
      rfl
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : i < (NX.getD k []).length := Finset.mem_range.1 hi
    have hj : (NX.getD k []).getD i 0 < Ms.length := by
      apply (q88 k hk).2
      rw [List.getD_eq_getElem _ _ hi']
      exact List.getElem_mem _
    exact ih _ hj
end K54

open K54

def q93 : List (ℤ × ℤ) := [(0, -1), (0, 1), (-1, -1), (1, 1), (-1, 1), (1, -1)]
def Ms : List ℕ := [33549450369470278067177577782146660189537401544348339897078650225433581930907009282539034059054291107418587512763945700048398660605052955057000085171426799661350912, 52579642062699926027566816002836141555915710460568430235983044230332678616210495459890568415167542470864636220442823387768089588559457701606000148086786, 210321739947329741235336218301713766381738190534681205274429937957243521518960670547205924779409556106267890432945531086446899259365932317534972687679488, 844534777033076032500319446533735055895146514231016982936158290728298668200648943746848072709446557392660048025123051221064138605487525621138147405463552, 6703903964971298549787012499102923063739682910296196688861780721860882015036773488400937149083451713845015929093243025426876941405973284973216824503042048, 663648344983927980922728782918079788611489912559030143161718620348168006612344852082499664047734271944304170647197891690499, 1242794632029770270178803712, 2850348614671808364896997352472311564770830909909688490430250183191347613846602974402105150598018116224595177427364822397349076664320, 11401391074080673253515162776082869131262224910824048236368002938097014460885310410008480160504399676508727185088435511531115401707520, 12242165711633911430122086826648089124285854189517572023610879492857970425755685416076705622372844324042163902857602644637577168876301325434880, 48971578923497519695333231193709603171335256494202907007849185964782360165976050192342976470449404635089495930740875342892786755293489443897344, 195871430036916504752214474623252866351908506994211295563706706170523477031242510534860519497266183509313516692557266577594475090872658894520320, 52579642050457760313082555957378598019386696002887535743632289262539732450658700537342516896959425905164676599147162963494259208846009382296698497269760, 210321739898358162300437307532299861934513424587263090585218429953629909180321443031240109818838416128501404780750671203105898610527327686084665179897856, 844534776837204602463402941781520581271893647879110715686689172968802519472406035159883683820083272544928764504910498320378052188838431407758760118059008, 663648344983927980922728782918079788611489912559030143161718620348168006612344852082499664047735514738936200417468070494211, 14251739688752481618412160128555180696033055820733736726798253121287833422515355878091548588302414744514267103846173022330307758522368, 663648344983927980922728782918079788611489912559030143161718620348168006612344852082499664047733961245258709238892445302786, 2850348614671808364896997352472311564770830909909688490430250183191241888440037906204478614058870621635108015224063991676311705747456, 11401391074080673253515162776082869131262224910824048236368002938096591534075317973379263145958396002365121302825433993722703179153408, 12242165711633911430122086826648089124285854144661844269271767762562514596195091009419910652883136155154290138590988403244125618394097499766784, 48971578923497519695333231193709603171335245557949283092789564102271224577869223426495822004387222506236463880975879346013170637727604328628224, 195871430036916504752214474623252866351906267249469117759496148728242908586964388889363284847731283520212552900686086416649094213379387287404544, 14251739689416129963396088109477909478951135609345226639357283264449552042863523884703893440384914408562002618585109222747775829016579, 2850348615335456709880925333395040347688910698521178402989280326352960508788205912821207971053362994437453030967471622314361949782017, 11401391074080673253515162776082869131262224910824048236368002938096591534075317971882685469331551414124548034123960181595028255145984, 663648344983927980922728782918079788611489912559030143161718620348168006612344852082499664047733961245258709238892445302787, 663648344983927980922728782918079788611489912559030143161718620348168006612344852082499664047733961245258781579082446405635, 2850348614671808364896997352472311564770830909909688490430250183191241888440037906211786122245525136226126439387645406774591368462336, 11401391074080673253515162776082869131262224910824048236368002938096591534075317974875840822585240590605694571526907805850378103160832, 663648344983927980922728782918079788611489912559030143161718620348168006612344852082499664047733961245258781579082446405633, 2850348614671808364896997352472311564770830909909688490430250183191241888440037906208863118970863330389719069722212840735279503376384, 0]
def NX : List (List ℕ) := [[1, 32, 32, 32, 32, 2, 32, 32, 32, 32, 3, 32, 32, 32, 32, 4], [5, 6, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [7, 32, 32, 32, 32, 8, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [9, 32, 32, 32, 32, 10, 32, 32, 32, 32, 11, 32, 32, 32, 32, 32], [12, 32, 32, 32, 32, 13, 32, 32, 32, 32, 14, 32, 32, 32, 32, 4], [15, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [16, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [5, 6, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [7, 32, 32, 32, 32, 8, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [5, 6, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [7, 32, 32, 32, 32, 8, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [9, 32, 32, 32, 32, 10, 32, 32, 32, 32, 11, 32, 32, 32, 32, 32], [17, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [18, 32, 32, 32, 32, 19, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [20, 32, 32, 32, 32, 21, 32, 32, 32, 32, 22, 32, 32, 32, 32, 32], [23, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [24, 32, 32, 32, 32, 25, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [26, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [27, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [28, 32, 32, 32, 32, 29, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [5, 6, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [7, 32, 32, 32, 32, 8, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [9, 32, 32, 32, 32, 10, 32, 32, 32, 32, 11, 32, 32, 32, 32, 32], [23, 32, 32, 32, 32, 25, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [30, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [31, 32, 32, 32, 32, 25, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [26, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [27, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [27, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [28, 32, 32, 32, 32, 29, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [30, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [30, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32]]
def ac : List ℕ := [10, 6, 4, 2, 1, 1, 1, 3, 1, 5, 3, 1, 4, 3, 2, 1, 4, 1, 3, 1, 5, 3, 1, 4, 3, 1, 1, 1, 3, 1, 1, 3, 0]

theorem hN : NX.length = Ms.length := by decide +kernel
theorem q88 : ∀ k < Ms.length, (NX.getD k []).length = 4 ^ (1 + 1) ∧ ∀ j ∈ NX.getD k [], j < Ms.length := by decide +kernel
theorem q86 : ∀ k < Ms.length, q30 4 1 true false q93 (Ms.getD k 0) = (NX.getD k []).map (fun j => Ms.getD j 0) := by decide +kernel
theorem q94 : ∀ k < Ms.length, ac.getD k 0 = q59 4 1 q93 (Ms.getD k 0) := by decide +kernel
theorem q81 : Ms.getD 0 0 = q46 4 1 true := by decide +kernel

def cc : ℕ → ℤ := fun j => ([1, -6, 15, -20, 15, -6, 1] : List ℤ).getD j 0
def cr : ℕ → ℤ := fun j => cc (6 - j)
def pp : ℕ → ℚ := fun j => ([0, 10, -47, 97, -105, 55, -3, -6, -4, 6, -2] : List ℚ).getD j 0
theorem q83 : ∀ k < Ms.length, ∑ j ∈ Finset.range (6 + 1), cr j * ((q72 NX ac (4 + j)).getD k 0 : ℤ) = 0 := by decide +kernel
theorem q66 : ∀ b < 0, ∑ j ∈ Finset.range (6 + 1), cr j * ((q72 NX ac (4 + b + j)).getD 0 0 : ℤ) = 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem q67 : ∀ i j i' j' : ℕ, nb i j i' j' ↔ ((i' = i ∧ j' = j) ∨ ∃ d ∈ q93, (i' : ℤ) = i + d.1 ∧ (j' : ℤ) = j + d.2) := by
  intro i j i' j'; unfold nb; simp only [q93, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  constructor <;> intro h <;> omega
theorem q78 : ∀ d ∈ q93, d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1 := by
  decide
theorem ha (n : ℕ) : a (n + 1) = (q72 NX ac n).getD 0 0 := by
  unfold a
  exact q89 (q := 4) (Rp := 1) true false q93 nb q67 q78 n (fun A => IsSorted A) (fun A => Iff.rfl) Ms NX ac hN q88 q86 q94 0 (by decide) q81
theorem q85 : ∀ b, 4 ≤ b → ∑ j ∈ Finset.range (6 + 1), cr j * ((q72 NX ac (b + j)).getD 0 0 : ℤ) = 0 := by
  intro b hb
  by_cases h : 4 ≤ b
  · obtain ⟨n, rfl⟩ : ∃ n, b = 4 + n := ⟨b - 4, by omega⟩
    exact q33 Ms NX ac (4 ^ (1 + 1)) hN q88 6 4 cr q83 n 0 (by decide)
  · have := q66 (b - 4) (by omega)
    rwa [show 4 + (b - 4) = b by omega] at this
theorem q84 (m : ℕ) (hm : 4 ≤ m) : ∑ j ∈ Finset.range (6 + 1), cr j * (a (m + j + 1) : ℤ) = 0 := by
  have h := q85 m hm
  have e : ∀ j, (q72 NX ac (m + j)).getD 0 0 = a (m + j + 1) := fun j => (ha (m + j)).symm
  simpa only [e] using h
theorem q82 (n : ℕ) (hn : 10 < n) : ∑ j ∈ Finset.range (6 + 1), cc j * (a (n - j) : ℤ) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 + 1 := ⟨n - 6 - 1, by omega⟩
  have h := q84 m (by omega)
  rw [← h, ← Finset.sum_range_reflect (fun j => cc j * (a (m + 6 + 1 - j) : ℤ)) (6 + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.1 hj
  have e1 : m + 6 + 1 - (6 + 1 - 1 - j) = m + j + 1 := by omega
  have e2 : cc (6 + 1 - 1 - j) = cr j := by simp [cr]
  rw [e1, e2]
theorem v1 : a 1 = 10 := (ha 0).trans (by decide +kernel)
theorem v2 : a 2 = 13 := (ha 1).trans (by decide +kernel)
theorem v3 : a 3 = 25 := (ha 2).trans (by decide +kernel)
theorem v4 : a 4 = 50 := (ha 3).trans (by decide +kernel)
theorem v5 : a 5 = 90 := (ha 4).trans (by decide +kernel)
theorem v6 : a 6 = 152 := (ha 5).trans (by decide +kernel)
theorem v7 : a 7 = 249 := (ha 6).trans (by decide +kernel)
theorem v8 : a 8 = 397 := (ha 7).trans (by decide +kernel)
theorem v9 : a 9 = 618 := (ha 8).trans (by decide +kernel)
theorem q100 : a 10 = 941 := (ha 9).trans (by decide +kernel)
noncomputable def bq (n : ℕ) : ℚ := if n = 0 then 0 else (a n : ℚ)
theorem q63 : ∀ n, ∑ j ∈ Finset.range (6 + 1), (cc j : ℚ) * (if j ≤ n then bq (n - j) else 0) = if n ≤ 10 then pp n else 0 := by
  intro n
  by_cases hn : n ≤ 10
  · interval_cases n <;> simp [Finset.sum_range_succ, bq, cc, pp, v1, v2, v3, v4, v5, v6, v7, v8, v9, q100] <;> norm_num
  · rw [if_neg hn]
    have h := congrArg (Int.cast : ℤ → ℚ) (q82 n (by omega))
    push_cast at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [if_pos (by omega)]
    unfold bq
    rw [if_neg (by omega)]
open PowerSeries in
theorem q60 (b : ℕ → ℚ) (m q : ℕ) (d p : ℕ → ℚ) (D N : PowerSeries ℚ)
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

open PowerSeries Finset in
theorem main_aux : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 6 =
      X * (10 - 47 * X + 97 * X ^ 2 - 105 * X ^ 3 + 55 * X ^ 4 - 3 * X ^ 5 - 6 * X ^ 6 - 4 * X ^ 7 + 6 * X ^ 8 - 2 * X ^ 9) ∧
    ∀ n : ℕ, 10 < n → (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4) + 6 * a (n - 5) - a (n - 6) := by
  constructor
  · have h : PowerSeries.mk bq = (X * (10 - 47 * X + 97 * X ^ 2 - 105 * X ^ 3 + 55 * X ^ 4 - 3 * X ^ 5 - 6 * X ^ 6 - 4 * X ^ 7 + 6 * X ^ 8 - 2 * X ^ 9)) * ((1 - X) ^ 6)⁻¹ := by
      apply q60 bq 6 10 (fun j => (cc j : ℚ)) pp
      · simp [Finset.sum_range_succ, cc, map_ofNat PowerSeries.C, map_neg]; ring
      · simp [Finset.sum_range_succ, pp, map_ofNat PowerSeries.C, map_neg]; ring
      · simp [cc]
      · intro n hn; unfold pp; rw [List.getD_eq_default _ _ (by simp; omega)]
      · exact q63
    rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)] at h
    exact h
  · intro n hn
    have h := q82 n hn
    simp [Finset.sum_range_succ, cc] at h
    push_cast
    linarith
end OMA.S_oeis_a220045

theorem OMA.solution : type_of% @OMA.S_oeis_a220045.main := OMA.S_oeis_a220045.main_aux